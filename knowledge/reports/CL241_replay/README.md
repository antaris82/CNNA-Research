# CL-241 · scoped export repeated by the integrator

This is additional author evidence. The registered receipt 9d6f6163c3a9c29e65da4e676b5968658cf48638d41657d11f42667009a9a534 and its original build host remain unchanged. No independent review or publication decision is implied.

Source commit 84f05cb01f56a04df98d957e408c66aff17db5c5, tree 7f0e931e35374eb79fc32e8742e50614eff76e53, base 9378bafa7686e3db20ae2101076f839ccfcc6ef4. Two preparatory attempts to populate dependencies at higher parallelism were interrupted with exit 137. Using LEAN_NUM_THREADS=1, the 25 selected build targets, leanchecker, the 932-constant probe and the canonical import dependency targets succeeded. The import dependency build reported 2,908 jobs, including cache hits. Only the scoped exporters were run. No whole-project correctness conclusion follows.

The fresh authoritative environment.tsv and decl_meta.tsv compared byte-for-byte equal to the respective original scoped files. The environment file has Git blob a514ee6322ddc18ec6a888f2e94f7c0f66b65833. The check against the registration reads 930 new rows, 556 retained rows and 137 bound declaration records. The 932-constant probe and 930-row export are distinct checks with different selection rules.

To replay from any checkout containing this note and the receipt, prepare a separate clean checkout of the exact source commit above with the registered native dependencies available. Use a fresh output directory and Lean 4.35.0.

    bash knowledge/reports/CL241_replay/replay.sh.txt "$CLEAN_SOURCE" "$OUTPUT" "$PWD"

The original serial run is summarized in replay.log. The supplied replay command was also executed from scratch for the export with cached dependencies, see repeat.log. Build output timing and log hashes can vary. The two exporter output hashes and the selected records are checked exactly in both runs. The unchanged integration evidence also contains the targeted build, checker and endpoint logs.
