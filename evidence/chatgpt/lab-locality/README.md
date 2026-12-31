# Verification

Base d322880d0d0816a13b61eaa3156e5efca12f7cd5, issue 112. With the native dependencies and the compiled AutoPhase and Lab modules on LEAN_PATH, include the current directory and run

```sh
export LEAN_PATH="$PWD:$LEAN_PATH"
lean -DwarningAsError=true -o Geometry.olean Geometry.lean
lean AuditGeometry.lean
lean --run ReplayGeometry.lean
```

Lean 4.35.0 rebuilt AutoPhase, Lab, the independent LabCheck and Geometry using cached native dependencies with targeted recompilation. Geometry imports Lab alone. The 10 theorems and three definitions use only propext and Quot.sound. All 57 new declarations replayed. Geometry.lean SHA-256 cd11e8f77e9a4fc103291390a5c6d36f90792bbd2c69d63aa00654df4c825133.

The independent LabCheck at fc2d4a85f80348c83967e3a70e6516af1043ce9f compiled. The supplementary replay recovered 90 of 92 declarations, excluding the generated runPlain and alternating runtime helpers. Its sameReadings compares different laws and initial states. Its swapIsometry concerns the swap alone.

Theorems localTick and inputTick give one-step identities for arbitrary prepared frames with an available packet. localResult and inputResult compare the first two records with at least three prepared pairs. outputExcluded rejects the support condition for the previous output reflection. sameRegionalEnergy concerns the isolated reflected vector. The Nat counter comes from the earlier Lab interface. No claim of production integration, cold build or full dynamics on unrestricted inputs.
