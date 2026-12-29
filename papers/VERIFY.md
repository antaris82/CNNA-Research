# Review and reproduction

The active set is the fourteen rows marked `review` in [SERIES.tsv](SERIES.tsv). Every submitted source stays under its own name. The earlier typeset proofs are separate rows. A dash denotes an unavailable field. A pending field records a check or an artefact still due.

## Typesetting

Check each source SHA-256 from the register. Use pdfLaTeX for E.1, E.2 and Z.1. Use XeLaTeX for the other papers. Run in a fresh directory, with shell escape disabled and with the repository sources unchanged. Repeat until references converge. Record the engine version, final log, page count, font warnings and PDF digest. Inspect the pages, titles, link targets and table widths. Return new PDFs through evidence with the same base name as the TeX source. Do not overwrite the registered PDF if a rerender has a different hash.

The review links point at the series branch. The optional SeriesRelease switch is reserved for a separately reviewed release proof. Changing link targets changes PDF bytes. Approval, the shared release tag and publication are separate decisions of the editor.

## Measurement

Read the declarations and imports at the commit in [the anchor manifest](E.1/anchors.tsv). Use an isolated native Lean 4.35.0 worktree at that exact commit for [the probe](E.1/Probe.lean). Compare every name, line, source blob, signature and axiom set. Build the nine listed imports, run the kernel checker and retain the actual target list, logs and exit codes. A cached import closure and a fresh full build are different evidence.

[Paper Z.1](Z.1/) adds the actual two-age packet proof. The paired source packets and the stored register packets have separate definitions.

## Review trail

- [Correction sources](https://github.com/antaris82/CNNA-Research/commit/9a084dc71e26cc7fdb2a9dae8c6b70aff7393109)
- [Corrected manuscripts with their old names](https://github.com/antaris82/CNNA-Research/commit/ddf2fa18f84d1336435385a41ddc712d2c260b10)
- [Numbering only](https://github.com/antaris82/CNNA-Research/commit/b9c85f3e7fdb6dd37f49c5f36e7189b3754309ab)
- [Measurement split](https://github.com/antaris82/CNNA-Research/commit/5bab0fec1624fb9bca91f5e55283e7343186407f)
- [First PDF proofs](https://github.com/antaris82/CNNA-Research/commit/49652371eb7bce44eaccd392b083531adc9c8e7d)
- [Native window, cost and bank](https://github.com/antaris82/CNNA-Research/commit/cb51a29fa45e2179ae489062a766f2e50ec9734d)
- [Native relative cost](https://github.com/antaris82/CNNA-Research/commit/bf9fcae878b7879f26d2d67002fe7b39c39dbce6)
- [Independent cost inequalities](https://github.com/antaris82/CNNA-Research/commit/481d8a87b0ac68d31c03a2a5944088b90b156c41)
- [Targeted replay of the native studies](https://github.com/antaris82/CNNA-Research/commit/39590b5c0af8113537ed370506f8e2b6c930dd15)
- [First typesetting and independent reports](https://github.com/antaris82/CNNA-Research/commit/c7d5601516086b465f9a312b5fdd038c4164b9a2)
- [Reading route and notation](https://github.com/antaris82/CNNA-Research/commit/89beaf9c9bf6eff4b7011bd52bd430e42e963bf3)
- [Second typesetting, source hashes and review](https://github.com/antaris82/CNNA-Research/tree/6be5a1ae40a183707e57567360b80fee29515abd/evidence/claude/series-s1-review-89beaf9c)
- [Directed turn and squared-chord comparison](https://github.com/antaris82/CNNA-Research/tree/b69c17d7289443555e1a6a9a65aaa4abba714824/evidence/dot/d2-angle-optimization-20261229)
- [Corrected typesetting and extended bank argument](https://github.com/antaris82/CNNA-Research/commit/574a69769f9df4a52494bcf1f7f1f3b44ab49804)
- [Final correction proofs and native steering replay](https://github.com/antaris82/CNNA-Research/tree/f40d887e4acf39fcf80bf7df514211292022d834/evidence/claude/series-s1-review-6226740b)
