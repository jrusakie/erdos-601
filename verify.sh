#!/usr/bin/env bash
# Verification of the distribution. See REPRODUCIBILITY.md.
#
#   bash verify.sh [--sources | --quick | --full] [options]
#
#   --sources       hashes, pins, module inventory, source screen, statement text
#   --quick         the above, a build from source and the axiom audit (default)
#   --full          the above, exports checked by two kernels, module replays, replay of
#                   the root from an empty environment, negative controls
#
#   --tier NAME     configuration tiers/NAME.json (default core)
#   --out DIR       new directory for logs, outside the Lean project
#   --jobs N        parallel Lean processes in the build and the module replays (default 1).
#                   Everything else runs one process at a time. The largest processes
#                   need about 6 GB, mapped Mathlib files included. With 16 GB use at most 2.
#   --bin-dir DIR   bin directory of the Lean 4.36.0 toolchain
#   --no-fresh      omit the replay from an empty environment; the report says so
#   --reuse-build   do not build; use existing objects (the summary says that no build was run)
#   --build-log F   with --reuse-build: check the recorded log of the build that made them
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")"

mode=quick tier=core out="" jobs=1 bin="" fresh=1 reuse=0 log=""
while (($#)); do
  case "$1" in
    --sources|--quick|--full) mode="${1#--}" ;;
    --tier) tier="$2"; shift ;;
    --out) out="$2"; shift ;;
    --jobs) jobs="$2"; shift ;;
    --bin-dir) bin="$(cd "$2" && pwd)"; shift ;;
    --no-fresh) fresh=0 ;;
    --reuse-build) reuse=1 ;;
    --build-log) log="$(cd "$(dirname "$2")" && pwd)/$(basename "$2")"; shift ;;
    -h|--help) sed -n '2,/^set /p' "${BASH_SOURCE[0]##*/}" | sed '$d'; exit 0 ;;
    *) echo "unknown option: $1" >&2; exit 2 ;;
  esac
  shift
done

config="tiers/$tier.json"
[[ -f "$config" ]] || { echo "unknown tier: $tier" >&2; exit 2; }
value() { python3 -I -B -c 'import json,sys; v=json.load(open(sys.argv[1])).get(sys.argv[2],""); print(v if isinstance(v,str) else int(bool(v)))' "$config" "$1"; }
project="$(value project)"
[[ "$(value fresh)" == 1 ]] || fresh=0
[[ -n "$out" ]] || out="$(mktemp -d)/verification"
[[ ! -e "$out" ]] || { echo "output directory exists: $out" >&2; exit 2; }
mkdir -p "$out"; out="$(cd "$out" && pwd)"
if [[ -z "$bin" ]]; then
  bin="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin"
  [[ -x "$bin/lean" || "$mode" == sources ]] || bin="$(cd "$project" && lean --print-prefix)/bin"
fi
export PATH="$bin:$PATH"

step() {
  local args=(--tier "$tier" --out "$out" --jobs "$jobs")
  [[ ! -d "$bin" ]] || args+=(--bin-dir "$bin")
  python3 -I -B checks/certify.py "${args[@]}" "$@"
}

echo "== $tier: sources"
step sources statement

if [[ "$mode" != sources ]]; then
  if ((!reuse)); then
    [[ ! -e "$project/.lake/build" ]] || { echo "$project/.lake/build exists: start from a clean tree" >&2; exit 1; }
    if [[ ! -d "$project/.lake/packages/mathlib/.lake/build/lib/lean" ]]; then
      echo "== $tier: official Mathlib cache"
      (cd "$project" && LEAN_NUM_THREADS="$jobs" lake exe cache get)
    fi
    echo "== $tier: build"
    step build
  elif [[ -n "$log" ]]; then
    step --log "$log" buildlog
  fi
  echo "== $tier: axioms and statement bridge"
  step declarations bridge
fi

if [[ "$mode" == full ]]; then
  options=(--lean-dir "$project" --plan "tiers/$tier.plan.json" --out "$out/audit" --jobs "$jobs" --bin-dir "$bin")
  ((fresh)) || options+=(--skip-fresh)
  proof="$out/audit/proof.ndjson"
  echo "== $tier: altered logs and altered copies of the distribution"
  step tamper
  echo "== $tier: headline export, two kernels"
  python3 -I -B checks/audit.py "${options[@]}" --pause-after changed-nanoda
  echo "== $tier: negative controls"
  step --proof "$proof" controls
  echo "== $tier: complete export, replays"
  python3 -I -B checks/audit.py "${options[@]}" --resume
  if [[ "$(value extra_kernels)" == 1 ]]; then
    echo "== $tier: further checkers"
    step --proof "$proof" kernels
  fi
fi

step summary
echo "VERIFICATION OK tier=$tier mode=$mode fresh=$([[ "$mode" == full ]] && echo "$fresh" || echo 0) logs=$out"
