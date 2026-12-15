"""Restore only the manifest-pinned RH dependency into a new directory."""
import gzip
import hashlib
import json
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

BASE = "https://rh-cache.taucetiproject.org"
DIGEST = "af49e586c8a073ca0de4669cc68e32604a014b00bf574c931b0a47c2d0fe81f9"
TREE = "0ba0b4d44fa26b97a376ec10889be6b553237103"
COUNT = 149395


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def check(path, digest):
    require(hashlib.sha256(path.read_bytes()).hexdigest() == digest,
            f"Bad digest for {path.name}")


def fetch_missing(directory, requests):
    # Keep incomplete downloads out of the reusable cache. All filenames and URLs
    # come from constants or the digest-checked manifest.
    missing = [(url, name, digest) for url, name, digest in requests
               if not (directory / name).exists()]
    if not missing:
        return
    with TemporaryDirectory(dir=directory) as tmp:
        config = "".join(f'url = "{url}"\noutput = "{name}"\n' for url, name, _ in missing)
        subprocess.run(["curl", "-q", "--parallel", "--parallel-max", "6", "--fail-early",
                        "-fsSL", "--retry", "5", "--retry-all-errors", "--max-time", "180",
                        "--config", "-"], input=config, text=True, cwd=tmp, check=True)
        for _, name, digest in missing:
            path = Path(tmp) / name
            check(path, digest)
            path.replace(directory / name)


def fetch_archives(artifacts, batch):
    base = f"{BASE}/artifacts/leanprover-community/riemann-hypothesis"
    fetch_missing(artifacts, [(f"{base}/{Path(name).stem}.art", name, digest)
                              for _, _, name, digest in batch])


def restore(cache, out):
    cache.mkdir(parents=True, exist_ok=True)
    manifest = cache / "modules.jsonl.gz"
    fetch_missing(cache, [(f"{BASE}/ci/module-manifests/{DIGEST}.jsonl.gz", manifest.name, DIGEST)])
    check(manifest, DIGEST)
    with gzip.open(manifest) as stream:
        header = json.loads(next(stream))
        rows = [json.loads(line) for line in stream]
    require(header["source_tree"] == TREE and header["toolchain"] == "leanprover/lean4:v4.36.0"
            and header["modules"] == len(rows) == COUNT, "Wrong RH build")
    print("RH manifest SHA-256", DIGEST, "source tree", TREE, flush=True)
    out.mkdir()
    artifacts = cache / "artifacts"
    artifacts.mkdir(exist_ok=True)

    def verify(row):
        module, dep_hash, filename, digest = row
        path = artifacts / filename
        check(path, digest)
        parent = Path(*module.split(".")[:-1])
        dirs = [out / d / parent for d in ("lib/lean", "ir")]
        for d in dirs:
            d.mkdir(parents=True, exist_ok=True)
        return dict(file=str(path), hash=dep_hash, base=list(map(str, dirs)))

    with ThreadPoolExecutor(6) as pool:
        for i in range(0, COUNT, 512):
            batch = rows[i:i + 512]
            fetch_archives(artifacts, batch)
            jobs = list(pool.map(verify, batch))
            subprocess.run(["leantar", "--jobs", "4", "-f", "-x", "-j", "-"],
                           input=json.dumps(jobs), text=True, check=True)
            for module, *_ in batch:
                obj = (out / "lib/lean" / module.replace(".", "/")).with_suffix(".olean")
                require(obj.is_file() and obj.stat().st_size, f"Missing {module}")
            if i % 10240 == 0 or i + len(batch) == COUNT:
                print(f"Verified and restored {i + len(batch)}/{COUNT}", flush=True)
    (out / "receipt").write_text(DIGEST + "\n")


if __name__ == "__main__":
    restore(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve())
