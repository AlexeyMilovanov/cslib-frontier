#!/usr/bin/env bash
# Check the manuals, then run the locally reproducible steps behind CI's required `ci-checks`
# aggregator (scripts/full_check.py) or, with --quick, the affected-client checks
# (scripts/quick_check.py); report each gate.
# REF (default origin/main) is the comparison base for checks of changed files and modules.
# --no-full-fallback (with --quick) reports a change quick mode cannot plan instead of running the
# full check.
# --focused keeps ordinary clients and defers unedited whole-library test leaves to CI.
# --pre-push runs the manual preflight plus CI's advisory notice suite without downloading caches
# or triggering a full build (optionally checking a PR description via --pr-body FILE or --pr N).
# Usage: scripts/check.sh [--quick [--no-full-fallback] | --focused | --pre-push [--pr-body FILE | --pr N]] [--base REF]
# (from the repository root or any worktree)
set -u
orig_pwd=$PWD
cd "$(dirname "$0")/.." || exit 1
usage() {
  echo "Usage: scripts/check.sh [--quick [--no-full-fallback] | --focused | --pre-push [--pr-body FILE | --pr N]] [--base REF]" >&2
  exit 2
}
quick=0
pre_push=0
focused=()
no_fallback=()
pr_args=()
has_pr_body=0
has_pr_num=0
base=origin/main
while (($#)); do
  case $1 in
    --quick) quick=1 ;;
    --focused) quick=1; focused=(--focused) ;;
    --no-full-fallback) no_fallback=(--no-full-fallback) ;;
    --pre-push) pre_push=1 ;;
    --pr-body)
      (($# > 1)) || usage; shift; [[ -n $1 ]] || usage
      body=$1; [[ $body == /* ]] || body="$orig_pwd/$body"
      pr_args=(--pr-body "$body"); has_pr_body=1 ;;
    --pr-body=*)
      body=${1#--pr-body=}; [[ -n $body ]] || usage
      [[ $body == /* ]] || body="$orig_pwd/$body"
      pr_args=(--pr-body "$body"); has_pr_body=1 ;;
    --pr) (($# > 1)) || usage; shift; [[ -n $1 ]] || usage; pr_args=(--pr "$1"); has_pr_num=1 ;;
    --pr=*) pr_num=${1#--pr=}; [[ -n $pr_num ]] || usage; pr_args=(--pr "$pr_num"); has_pr_num=1 ;;
    --base) (($# > 1)) || usage; shift; base=$1 ;;
    --base=*) base=${1#--base=} ;;
    *) usage ;;
  esac
  shift
done
((!(quick && pre_push))) || usage
((quick || ${#no_fallback[@]} == 0)) || usage
((pre_push || ${#pr_args[@]} == 0)) || usage
((!(has_pr_body && has_pr_num))) || usage
log_dir=$(mktemp -d "${TMPDIR:-/tmp}/cslib-frontier-check.XXXXXX") || exit 1
status=0
gate=0
run() {
  local name=$1
  shift
  gate=$((gate + 1))
  local log="$log_dir/$gate.log"
  if "$@" >"$log" 2>&1; then
    printf 'ok    %s\n' "$name"
  else
    printf 'FAIL  %s\n' "$name"
    cat "$log"
    status=1
  fi
}
finish() {
  if ((status)); then
    printf 'Full logs: %s\n' "$log_dir"
  else
    rm "$log_dir"/*.log
    rmdir "$log_dir"
  fi
}
# Run on the full, quick, and pre-push routes. Lean-only edits can invalidate a manual excerpt,
# and these stdlib checks can report drift before a cold checkout restores any build cache.
run "operator manual links and excerpts" python3 -B scripts/check_operator_manual.py
run "operator manual tooling tests" python3 -B scripts/test_operator_manual.py
if ((!quick && !pre_push)); then
  run "Linux vm.max_map_count preflight" python3 -B scripts/check_vm_map_count.py
fi
if ((status)); then
  finish
  exit "$status"
fi
if ((pre_push)); then
  finish
  exec python3 -B scripts/full_check.py --advisory-only --base "$base" ${pr_args[@]+"${pr_args[@]}"}
fi
# A quick check may restart this script for the full check. Restore only once in that process
# chain, even if planning takes longer than the bootstrap's ordinary retry window.
if [ "${COMPLEXITYLIB_CACHE_CHECK_STARTED-}" != "1" ]; then
  scripts/cache/ensure.sh || { cache_status=$?; finish; exit "$cache_status"; }
  export COMPLEXITYLIB_CACHE_CHECK_STARTED=1
fi
finish
if ((quick)); then
  exec python3 scripts/quick_check.py --base "$base" ${no_fallback[@]+"${no_fallback[@]}"} ${focused[@]+"${focused[@]}"}
fi
exec python3 -B scripts/full_check.py --base "$base"
