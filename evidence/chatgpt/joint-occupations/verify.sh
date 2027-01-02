set -eu
lean -DwarningAsError=true -o Joint.olean Joint.lean
lean -DwarningAsError=true AuditJoint.lean >profiles
sed 's/.*depends on axioms: //;s/.*does not depend on any axioms/free/' profiles|sort|uniq -c
lean -DwarningAsError=true --run ReplayJoint.lean
