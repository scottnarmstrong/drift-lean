#!/usr/bin/env bash
# Check the comparator challenges with the `lake comparator` of the project's own toolchain, which replays
# the Solution through Lean's kernel and the toolchain's independent kernels (NanoDa and con-ron).
#
# Usage: scripts/verify-comparator.sh [A] [AEXP] [B]     (default: all three)
set -euo pipefail
cd "$(dirname "$0")/.."

for command in bwrap lake lean python3; do
  command -v "$command" >/dev/null 2>&1 || { echo "error: $command is required" >&2; exit 1; }
done
prefix=$(lean --print-prefix)
for tool in leanexport nanoda_bin con-ron; do
  [ -x "$prefix/bin/$tool" ] || { echo "error: the toolchain does not contain $tool" >&2; exit 1; }
done

[ "$#" -gt 0 ] || set -- A AEXP B
config=$(mktemp "${TMPDIR:-/tmp}/comparator.XXXXXX")
trap 'rm -f "$config"' EXIT
for key in "$@"; do
  echo "== Comparator/$key"
  python3 - "Comparator/$key/comparator.json" "$config" "$prefix" <<'PY'
import json, sys
source, target, prefix = sys.argv[1:]
data = json.load(open(source, encoding="utf-8"))
data.pop("enable_nanoda", None)
data["external_kernels"] = {"nanoda": [f"{prefix}/bin/nanoda_bin"], "con-ron": [f"{prefix}/bin/con-ron"]}
json.dump(data, open(target, "w", encoding="utf-8"), indent=2)
PY
  lake comparator --config "$config"
done
