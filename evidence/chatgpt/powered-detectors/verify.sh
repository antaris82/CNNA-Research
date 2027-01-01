set -eu
lean -DwarningAsError=true -o Powered.olean Powered.lean
lean -DwarningAsError=true AuditPowered.lean >profiles
cut -d: -f2- profiles|sort|uniq -c
lean -DwarningAsError=true --run ReplayPowered.lean
python3 checks.py
