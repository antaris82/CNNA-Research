#!/usr/bin/env bash
# Owner-run, Dot-independent replay of Mathlib comparison candidates (CNNA).
# Usage (repository root, clean checkout of current main):
#   bash tools/owner/replay_comparison.sh            # every entry of comparison_queue.tsv
#   bash tools/owner/replay_comparison.sh CL-86 CL-87  # selected change IDs
# Per candidate: manifest/digest check, targeted lake build of its imports in
# CONTINUUM_RESEARCH/MATHLIB_BRIDGE, isolated `lean -o` of the candidate modules in a temp
# dir, and an axiom dump of EVERY constant of the candidate modules (Lean.collectAxioms).
# Allowed axioms for comparison code: propext, Classical.choice, Quot.sound.
# Output: knowledge/owner_replays/<change>/<claim>/{replay.log,axioms.tsv,RESULT.json}
# No full build, no lake check, no export, nothing outside the temp dir and that folder.
set -uo pipefail
ROOT=$(git rev-parse --show-toplevel) || exit 2
cd "$ROOT"
QUEUE=${QUEUE:-$ROOT/tools/owner/comparison_queue.tsv}
BRIDGE=${BRIDGE_DIR:-$ROOT/CONTINUUM_RESEARCH/MATHLIB_BRIDGE}
OUTROOT=$ROOT/knowledge/owner_replays
ALLOWED="propext Classical.choice Quot.sound"
HEAD=$(git rev-parse HEAD)
if ! git diff --quiet HEAD -- . ':!knowledge/owner_replays'; then
  echo "WARNING: working tree differs from HEAD $HEAD; results are bound to HEAD plus local changes" >&2
fi
if [ -z "${BRIDGE_DIR:-}" ] && [ ! -f "$BRIDGE/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean" ]; then
  echo "Mathlib oleans not found; fetching the Mathlib cache (lake exe cache get) ..."
  (cd "$BRIDGE" && lake exe cache get) || { echo "cache get failed"; exit 3; }
fi
SUMMARY=()
dep_args() {  # column 4, comma-separated: change IDs -> "DIR DIGEST" from the same queue;
  # an entry DIR@DIGEST pins an earlier sealed dossier directly (e.g. a prior attempt of the same change)
  local ids="$1" id; [ -n "$ids" ] || return 0
  for id in ${ids//,/ }; do
    case "$id" in *@*) echo "${id%@*} ${id#*@}"; continue;; esac
    awk -F'\t' -v id="$id" '$1==id {print $2" "$3; f=1} END {if (!f) print "MISSING_DEP_"id" none"}' "$QUEUE"
  done
}
while IFS=$'\t' read -r CHANGE CDIR DIGEST DEPS; do
  case "$CHANGE" in ''|\#*) continue;; esac
  if [ $# -gt 0 ]; then keep=0; for x in "$@"; do [ "$x" = "$CHANGE" ] && keep=1; done; [ $keep = 1 ] || continue; fi
  CLAIM=$(basename "$CDIR")
  OUT=$OUTROOT/$CHANGE/$CLAIM; mkdir -p "$OUT"
  LOG=$OUT/replay.log; : > "$LOG"
  W=$(mktemp -d "${TMPDIR:-/tmp}/cnna_owner_${CHANGE}_XXXX")
  echo "== $CHANGE $CDIR digest $DIGEST" | tee -a "$LOG"
  {
    echo "host_commit $HEAD"; lean --version; echo "bridge $BRIDGE"; uname -sm
    grep -A3 '"name": "mathlib"' "$BRIDGE/lake-manifest.json" | grep '"rev"' | head -1
  } >> "$LOG" 2>&1
  [ -n "${DEPS:-}" ] && echo "dependency candidates: $DEPS" >> "$LOG"
  GRAPH=$(python3 -I "$ROOT/tools/owner/candidate_graph.py" "$CDIR" "$DIGEST" $(dep_args "${DEPS:-}")) || GRAPH="VERIFY FAIL graph"
  echo "$GRAPH" >> "$LOG"
  VERIFY=$(echo "$GRAPH" | awk '$1=="VERIFY"{v=$2; if ($2!="ok") bad=1} END{print (bad || v=="") ? "FAIL" : "ok"}')
  ORDER=$(echo "$GRAPH" | awk '$1=="ORDER"{print $2}')
  DUMPM=$(echo "$GRAPH" | awk '$1=="DUMP"{print $2}')
  PRE=$(echo "$GRAPH" | awk '$1=="PREREQ"{print $2}')
  while read -r _ m sd; do [ -n "${m:-}" ] || continue; f="${m//.//}.lean"; mkdir -p "$W/$(dirname "$f")"; cp "$sd/$f" "$W/$f"; done < <(echo "$GRAPH" | awk '$1=="ORDER"')
  PRE_EXIT=0; MOD_RESULTS=""; ALL_MOD=0; AX_EXIT=-1
  if [ "$VERIFY" = ok ]; then
    echo "\$ (cd $BRIDGE && lake build $(echo $PRE))" >> "$LOG"
    (cd "$BRIDGE" && lake build $PRE) >> "$LOG" 2>&1; PRE_EXIT=$?
    echo "prereq_exit=$PRE_EXIT" | tee -a "$LOG"
    if [ $PRE_EXIT = 0 ]; then
      for m in $ORDER; do
        (cd "$BRIDGE" && lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; lean -R "$1" -o "$1/$2.olean" "$1/$2.lean"' _ "$W" "${m//.//}") >> "$LOG" 2>&1
        e=$?; echo "module $m exit=$e" | tee -a "$LOG"; MOD_RESULTS="$MOD_RESULTS\"$m\":$e,"; [ $e = 0 ] || ALL_MOD=1
      done
      if [ $ALL_MOD = 0 ]; then
        {
          echo "import Lean"; for m in $ORDER; do echo "import $m"; done
          echo 'open Lean Elab Command in'
          echo '#eval show CommandElabM Unit from do'
          echo '  let env ← getEnv'
          printf '  let mods : Array Name := #['; first=1; for m in $DUMPM; do [ $first = 1 ] || printf ', '; printf '`%s' "$m"; first=0; done; echo ']'
          echo '  let mut out : Array String := #[]'
          echo '  for (n, _) in env.constants.map₁.toList do'
          echo '    match env.getModuleIdxFor? n with'
          echo '    | some idx =>'
          echo '      if mods.contains (env.header.moduleNames[idx.toNat]!) && !n.isInternal then'
          echo '        let axs ← Lean.collectAxioms n'
          echo '        out := out.push s!"AXIOMS\t{n}\t{axs.toList}"'
          echo '    | none => pure ()'
          echo '  for l in out.qsort (· < ·) do IO.println l'
        } > "$W/OwnerAxiomDump.lean"
        (cd "$BRIDGE" && lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; lean "$1/OwnerAxiomDump.lean"' _ "$W") > "$W/axdump.out" 2>&1
        AX_EXIT=$?
        grep '^AXIOMS' "$W/axdump.out" | cut -f2- > "$OUT/axioms.tsv"
        grep -v '^AXIOMS' "$W/axdump.out" >> "$LOG"
        echo "axiom_dump_exit=$AX_EXIT declarations=$(wc -l < "$OUT/axioms.tsv")" | tee -a "$LOG"
      fi
    fi
  else
    echo "MANIFEST CHECK FAILED - not replayed" | tee -a "$LOG"
  fi
  BAD=""
  if [ -s "$OUT/axioms.tsv" ]; then
    BAD=$(cut -f2 "$OUT/axioms.tsv" | tr -d '[]' | tr ',' '\n' | sed 's/^ *//' | grep -v '^$' | sort -u | grep -vxF -e propext -e Classical.choice -e Quot.sound | tr '\n' ' ')
    cut -f2 "$OUT/axioms.tsv" | sort | uniq -c >> "$LOG"
  fi
  VERDICT=FAIL
  if [ "$VERIFY" = ok ] && [ $PRE_EXIT = 0 ] && [ $ALL_MOD = 0 ] && [ $AX_EXIT = 0 ] && [ -s "$OUT/axioms.tsv" ] && [ -z "$BAD" ]; then VERDICT=PASS; fi
  cat > "$OUT/RESULT.json" <<JSON
{"schema": 1, "actor": "owner", "change_id": "$CHANGE", "candidate_dir": "$CDIR", "candidate_digest": "$DIGEST",
 "manifest_check": "$VERIFY", "host_commit": "$HEAD", "lean": "$(lean --version 2>/dev/null | head -1)",
 "prereq_exit": $PRE_EXIT, "modules": {${MOD_RESULTS%,}}, "axiom_dump_exit": $AX_EXIT,
 "declarations": $( [ -f "$OUT/axioms.tsv" ] && wc -l < "$OUT/axioms.tsv" || echo 0 ),
 "disallowed_axioms": "$(echo $BAD)", "allowed_axioms": "$ALLOWED", "verdict": "$VERDICT",
 "finished_utc": "$(date -u +%FT%TZ)"}
JSON
  echo "RESULT $CHANGE $VERDICT" | tee -a "$LOG"
  SUMMARY+=("$CHANGE $VERDICT")
  rm -rf "$W"
done < "$QUEUE"
echo; echo "Summary:"; printf '  %s\n' "${SUMMARY[@]}"
echo
echo "To publish the evidence:"
echo "  git add knowledge/owner_replays && git commit -m 'Owner replay of comparison candidates' && git push"
