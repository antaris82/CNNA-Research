# Verification of the contact calculation

Base da1d08d372a6842fae515b0583f6f18ebd867ca6. The native source archive was e9080bd84ee231aef081dfff137f18ff6aa1e62b. Lab, AutoPhase and Geometry were rebuilt with Lean 4.35.0 using cached dependencies and targeted recompilation. No cold build is claimed. With those modules on LEAN_PATH, run in this directory

```sh
set -eu
export LEAN_PATH="$PWD:$LEAN_PATH"
lean -DwarningAsError=true -o Contact.olean Contact.lean
lean AuditContact.lean
lean --run ReplayContact.lean
```

Contact.lean SHA-256 f4e58c5a5deadb096710abc52b2df9ad2195eb4debea1e163a05126241ad3c0b. The target compiled with 28 theorems. All 95 new declarations replayed over Geometry. Of 40 named axiom profiles, 35 use propext and Quot.sound, four use Quot.sound and one uses neither. No Mathlib import, noncomputable section, sorry, admit, native_decide or additional axiom.

- angle, constants, hit, across, reverseHit, orderMatters and notScalar concern the response product before transport. The mode calculations reuse the projection identities underlying GenesisMixedRecord.lean in Phase3_0178 and the binary and ternary coefficients in GenesisDRPStationaryPort.lean. arrival includes transport and uses TreeN.
- isolated and untouched distinguish the separate input channel from the port mode. noSwitch replaces only the operation on the unread input in Geometry.process. Its explicit conclusion is the second observed record after three steps, with at least three prepared pairs. The Nat counter comes from the earlier laboratory interface.
- Metric requires symmetry, linearity in one argument and invariance only for pairs in the contact plane. rigid and determinantEnergy prove the obstruction without dividing by the entry of an unknown metric. noLorentz excludes negative determinant.
- signedInvariant, signature, orientation, cone and ray concern a chosen extension. They apply to the contact product, not the subsequent shift or the protected detector round. No inference from this example to a unique physical time direction is warranted.
