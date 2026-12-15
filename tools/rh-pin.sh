#!/usr/bin/env bash
# Check the Git identity behind the cache without checking out 149k source files.
set -euo pipefail
cd "${1:?pass the build directory}"
rev=507a75d91d131d627b380df4e32f6e9fb21dd067
if [[ ! -d rh-source ]]; then
  git init -q rh-source
  git -C rh-source remote add origin https://github.com/leanprover-community/riemann-hypothesis.git
  git -C rh-source fetch -q --no-tags --depth=1 --filter=blob:none origin "$rev"
fi
cd rh-source
test "$(git rev-parse FETCH_HEAD)" = "$rev"
test "$(git rev-parse "$rev:src")" = 0ba0b4d44fa26b97a376ec10889be6b553237103
test "$(git show "$rev:lean-toolchain")" = leanprover/lean4:v4.36.0
test "$(git rev-parse "$rev:src/Main.lean")" = e7f23b5fd1266af2226316ad94b6d80636092f83
echo "RH commit $rev"
echo "RH src tree $(git rev-parse "$rev:src")"
echo "RH Main blob $(git rev-parse "$rev:src/Main.lean")"
git show "$rev:lake-manifest.json" | sha256sum -c <(echo 'ee003c5c7a9b2b2a82a142b6633916661c07117199dd143d94d1af63910237df  -')
git show "$rev:lakefile.toml" | sha256sum -c <(echo 'e12dd96eb155851de5107571dbfc959e5d9b230ead90331b4778b55b048590bb  -')
