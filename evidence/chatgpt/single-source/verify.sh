set -eu
lean -DwarningAsError=true -o Source.olean Source.lean
lean -DwarningAsError=true AuditSource.lean >profiles
sed 's/.*depends on axioms: //;s/.*does not depend on any axioms/free/' profiles|sort|uniq -c
lean -DwarningAsError=true --run ReplaySource.lean
