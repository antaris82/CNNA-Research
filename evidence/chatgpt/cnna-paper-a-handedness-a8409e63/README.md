# CNNA Paper A · Why?!

[Manuscript (PDF)](CNNA_Paper_A_EN.pdf) · [TeX](CNNA_Paper_A_EN.tex) · [Verification archive](CNNA_Paper_A_EN_Pruefnachweis.zip) · [Checksums](SHA256SUMS)

This review copy for [issue #76](https://github.com/antaris82/CNNA-Research/issues/76) contains one English paper. The [German–English concordance](Satzabgleich_DE_EN.tsv) records the correspondence for editorial review. The [equation index](Formelregister.tsv) and [anchor table](Anker_DE_EN.tsv) locate the mathematical claims.

## Where to start

- [Theorem 7](proof/PaperA_Transport.lean#L17-L41) fixes the Lorentz map for a future null direction before choosing a screen state. Check the order of the quantifiers and the readout in slot n after n + 1 steps.
- [Theorem 6 to Theorem 8](proof/PaperA_Handedness.lean#L156-L203) links the sector rotation to the signed contrast once the phase coupling and preparation are specified.
- [Two real taps](proof/PaperA_Handedness.lean#L222-L243) give the determinant factor. The operator identity holds on the commutator image. The [return identity](proof/PaperA_Handedness.lean#L249-L270) concerns the path line.

## Reproduce the checks

The [verification record](Pruefnachweis.md) gives the scope of the author checks, including the [kernel log](audit/kernel.log) and [axiom profiles](audit/profiles.log). Independent reviews apply only to the revisions that the reviewers name.

The parent of this review branch is [a8409e63](https://github.com/antaris82/CNNA-Research/commit/a8409e63af74b618658a1effc0418df6ffa9a18f). The Lean source snapshot for replay is [a289477c](https://github.com/antaris82/CNNA-Research/tree/a289477c3bd955d13f2642bae9fb41fff3df646c). The archive includes the required source files, all nine [supplementary modules](proof/), the scripts and the individual replay logs. Use the extracted archive for a fresh run with Lean 4.35.0. Keep the PDF and TeX beside the ZIP for the last command, which uses PyMuPDF.

```bash
unzip CNNA_Paper_A_EN_Pruefnachweis.zip
cd CNNA_Paper_A_EN_Pruefnachweis
sha256sum -c SHA256SUMS
python3 verify.py
bash replay.sh
bash history.sh
python3 check_paper.py ..
```
