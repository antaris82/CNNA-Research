set -eu
cd "$TREE"
dest=$PWD/.lake/build/lib/lean
mkdir -p "$dest/Phase3_0272/FTA"
export LEAN_PATH="$dest:$LIB"
export LEAN_NUM_THREADS=2
while read -r n; do
    f=$(printf %s "$n"|tr . /)
    printf 'check %s\n' "$n"
    lean -R PHASE_III -DwarningAsError=true -o "$dest/$f.olean" "PHASE_III/$f.lean"
done < ../sources.txt
leanchecker -v $(cat ../sources.txt) > ../module-replay.log 2>&1 || { tail ../module-replay.log; exit 1; }
for n in $(cat ../sources.txt);do grep -Fqx "replaying $n" ../module-replay.log;done
lean -DwarningAsError=true ../EndpointProbe.lean >../endpoint.log 2>&1 || { tail ../endpoint.log;exit 1; }
cmp ../endpoint.log "$CAND"/axioms.log
lean -DwarningAsError=true ../Execute.lean > ../test.log 2>&1 || { tail ../test.log;exit 1; }
cmp ../test.log "$CAND"/execute.log
wc -l ../module-replay.log ../endpoint.log ../test.log
date -u
