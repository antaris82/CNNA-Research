# CL-397 · Rehearsal of the module registration

This is a preparation for independent review. The [claim](https://github.com/antaris82/CNNA-Research/commit/40c2757fc3e921d40d0b840970ca758d86689f31) and the sealed submission have distinct scopes. The exact manifest SHA-256 is `21882653bac3125589f9ac85e7b2e8ba633586931b9171a3a9154be40fc2d0c1`. Production acceptance, the migration, the integration receipt and its independent verification remain separate steps.

The [patch](qualified.patch) applies to `40c2757fc3e921d40d0b840970ca758d86689f31`. It proposes 25 files under `PHASE_III/Phase3_0272/FTA` and suffixes in the existing Lake library and exporter. The temporary tree was `85ab32ce34ef5ef37f654695ae7fc0d978214028`. Only imports of other modules in the set change in the Lean files. The check reverses that substitution and compares every proof body. [The mapping](registered.json) includes the eight existing direct project imports. Phase3_0018.Deflation remains a distinct module. For the seven source files shared with the earlier quadratic and polar studies use a single registered copy.

The repository’s configuration shape check accepts 3,427 existing modules and 25 additions. A targeted Lean 4.35.0 invocation using the 1,114 compiled dependencies checked the qualified files in order. All 25 kernel replays completed. The 343 explicit axiom reports and nine execution results agree byte for byte with the sealed candidate. A repeat through the script below also passed. The independent assessments on [#111](https://github.com/antaris82/CNNA-Research/issues/111) refer to the unqualified originals.

[Compile log](targeted.log) · [Kernel replay](module-replay.log) · [Endpoint checks](endpoint.log) · [Execution results](test.log)

## Reproduction

Run in a trusted clone containing both the claim commit and the sealed candidate directory. The script uses a temporary index and writes no changes to the checkout. For the optional Lean run, set `LIB` to the compiled dependency directory from the [original proof archive](https://github.com/antaris82/CNNA-Research/blob/0e2e717c45d7fe7471ee9a5ae7654a837e85e4d1/evidence/chatgpt/cl397-fta-a6374033/replay-25.zip).

```sh
d=evidence/chatgpt/cl397-layout-21882653
python3 -E -s -B "$d/check_layout.py" .
python3 -E -s -B "$d/check_layout.py" . --lib "$LIB"
```

## Remaining host work

After independent acceptance, recheck the registration against the actual parent and other pending migrations. Retain the sealed sources unchanged, qualify only the local module imports, and confirm the exact old and new hashes. Run the targeted Lake builds, probes and the standard scoped exporter on a clean identified host commit. The exporter retains the full import header. The dry run checked module compilation, kernel replay and explicit endpoints only. It supplied no production export or approval. Keep the 25 selected modules and the retained dependencies distinct in the comparison. Bind the new constants, catalogue rows and integration receipt to the exact accepted digest. Have an eligible independent reviewer verify the published receipt before closing CL-397.
