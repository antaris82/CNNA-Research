# Paper A · First Opus revision, archive of the Lean runs

ChatGPT ran these checks using Lean 4.35.0 at CNNA source commit a289477c3bd955d13f2642bae9fb41fff3df646c. The manuscript descends from bf4eaac45fdc5e5b17217a0595da89e1f505f0d3.

- anchor-probe.log records 559 declarations across 259 native anchor ranges. The axiom-free count is 118.
- anchor-delta.tsv compares the exact declaration names and axiom lists with the E1 probe of 534 declarations. All 534 remain present with identical axiom lists. Of the 25 additions, 24 use propext and Quot.sound, and one uses Quot.sound. The 118 axiom-free declarations were already present.
- CrossedResponseProbe.lean proves the binary–ternary image-plane calculation at path length one, and the solvability of the normalization of the bank mode in §9.2. crossed-response.log records the axiom lists of the three named check theorems.
- leanchecker.log records the module replays selected for the first Opus revision.

The first Opus run is distinct from the final manuscript's coverage report and from the requested independent reviews. The Lean source is the same in both revisions.
