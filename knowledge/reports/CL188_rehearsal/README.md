# CL-188 technical rehearsal after CL-241

The previous technical blocker in event c8184cefbbb9416e865bd3edf5da1dd9 is resolved on this host and exact source tree. The missing FoilO6CutoffPhase object was present. The scoped environment export and scoped declaration metadata export both ran successfully with the entire canonical import context. This author-side rehearsal leaves **integration_blocked** unchanged. Independent reacceptance of the exact digest is still required. No integration, catalogue delta, approval, status change, full build or full environment export was performed.

## Exact scope

The parent was c0f096c83d44b7a7821b72ef75c55df314046769. All nine manifest files, the three pinned sources and the historical baseline matched. The sealed source from manifest d84ea4dc71074c7891c44120584a1143e98a253084cfab1ace924ef5912216e1 was copied byte for byte to PHASE_III/Phase3_0221/CL188WordPartition.lean in a detached disposable checkout. Only the existing Lake glob and the canonical exporter import and module array received suffixes. HOST_COMMIT.txt preserves the raw local technical commit for reproducible object reconstruction. It has no publication or review effect. The exact tree and source hashes are in comparison.json.

All 2,907 predecessor source paths were compared with the source files named by the warm cache traces. The old objects were copied to a private cache and matched by SHA-256. The targeted Lake build compiled the new module. The 497 jobs include reused dependencies. The new module passed leanchecker and all 18 public theorem probes. All 29 owned constants including private and generated declarations used only Quot.sound. This is a targeted replay on a matched cache.

The unchanged prepare_scoped.py retained 1,512 import lines including Lean and a 2,908-module project mask. The output covered exactly three modules. The 41 CriticalShellMoment and 28 G690HaarSpectralCounting rows matched all fields of the historical export plus predecessor overlays. All 29 CL188WordPartition rows were fresh. None collided with the 94,238 prior names or occurred in any prior dependency list. The metadata includes 23 explicit source ranges for the new module. The result remains conditional on the supplied geometric profile.

## Reproduction

Use Lean 4.35.0, Python 3.11 or later and a local repository with the parent commit. From this report directory run the following against a source-matched predecessor Lake build cache containing lib/lean and ir. The output directory must be fresh and outside the checkout.

    bash replay.sh.txt "$REPO" "$CACHE" "$FRESH_DIRECTORY"

The script reconstructs the exact local source commit from the sealed candidate, copies the warm cache, runs the checks and compares raw rows. PREPARATION.json records the generator state before execution. The raw environment.tsv ends with the actual scoped PASS. The generated declaration helper embeds an output path, so its digest in a new preparation can vary. The canonical environment exporter is regenerated and checked against the exact template. The compact package excludes duplicate source, cache and generated Lean trees. Probe files are inert text. A future host or changed predecessor requires fresh compatibility checks. A formal integration still needs the applicable review, source registration, overlays, migration evidence and receipt.

The supplied replay script was run in a second fresh checkout with the same predecessor cache. It reproduced the exact host commit and byte-identical environment.tsv, decl_meta.tsv and comparison.json. See repeat.log. This is a repeatability check by the same author.
