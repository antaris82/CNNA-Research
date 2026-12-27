#!/bin/bash
# Claude host run for host request 5893f197 (CL-324 R2, Phase3_0271), part 2: scoped export and DeclMeta after the canonical prerequisites
# (prereq_build.log partial + targeted_build.log closure + prereq_rest_build.log, OOM retry prereq_rest_build2.log). Own runner; nothing supplied with the request is executed.
set -euo pipefail
export PATH=/home/claude/lean/lean-4.35.0-linux/bin:$PATH LC_ALL=C
S=$1; R=/home/claude/host271/wt; W=/home/claude/host271; O=$W/out
cd $R; [ -z "$(git status --porcelain)" ]; [ "$(git rev-parse HEAD)" = "$S" ]; grep -q '^exit=0$' $O/prereq_rest_build2.log
run(){ local l=$1; shift; printf '%q ' "$@" | sed 's/ $//' >> $O/commands.txt; echo >> $O/commands.txt; local rc=0; "$@" > $O/$l 2>&1 || rc=$?; echo "exit=$rc" >> $O/$l; echo "$l $rc $(date -u +%T)" >> $O/exits.txt; [ $rc -eq 0 ]; }
echo "lake env lean -DmaxRecDepth=20000 $O/scoped/EnvironmentScoped.lean" >> $O/commands.txt
rc=0; lake env lean -DmaxRecDepth=20000 $O/scoped/EnvironmentScoped.lean > $O/environment.tsv 2> $O/export.err || rc=$?; echo "exit=$rc" > $O/export.exit; echo "environment.tsv $rc $(date -u +%T)" >> $O/exits.txt; [ $rc -eq 0 ]
run decl_meta.log lake env lean -DmaxRecDepth=20000 $O/scoped/DeclMetaScoped.lean
[ -z "$(git status --porcelain)" ]; echo "EXPORT 5893f197 OK $(date -u +%T)"
