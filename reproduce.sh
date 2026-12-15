#!/usr/bin/env bash
# Use a new native Linux build directory. No prebuilt Karatsuba modules are accepted.
set -euo pipefail
root=$(cd "$(dirname "$0")" && pwd)
cd "$root"
work=${1:-"$root/.build"}
mkdir -- "$work"
work=$(cd "$work" && pwd)
unset LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT LEAN_PLUGIN_PATH
export LEAN_ABORT_ON_PANIC=1
bin=$(dirname "$(elan which lean)")
export PATH="$bin:$PATH"
lean --version | grep -F '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'
export XDG_CACHE_HOME="$work/cache"
cd "$work"

checkout() {
  local name=$1 repo=$2 rev=$3
  git init -q "$name"
  git -C "$name" remote add origin "https://github.com/$repo.git"
  git -C "$name" fetch -q --no-tags --depth=1 origin "$rev"
  git -C "$name" checkout -q --detach FETCH_HEAD
  test "$(git -C "$name" rev-parse HEAD)" = "$rev"
}

checkout mathlib leanprover-community/mathlib4 fc4f59e577feb1a4956671bc04ac18aaaf8cd842
checkout analytic senamakel/conjectures-lean f34a5482921096c7f0a7c40e43aca1dc21987635
bash "$root/tools/rh-pin.sh" "$work" | tee pin.log
(cd mathlib && lake exe cache get Mathlib) 2>&1 | tee mathlib.log
python3 -B "$root/tools/analytic.py" "$work" 2>&1 | tee analytic.log
python3 -B "$root/tools/verify.py" "$work" conditional 2>&1 | tee conditional.log
python3 -B "$root/tools/restore.py" "${RH_ARCHIVES:-$work/archives}" "$work/rh" 2>&1 | tee restore.log
python3 -B "$root/tools/verify.py" "$work" closed 2>&1 | tee closed.log
