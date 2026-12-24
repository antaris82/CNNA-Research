# A two-channel measurement prototype

PE-20261224-R2 · Jan Seeck, editor · 24 December 2026

[Read the paper here](Manuscript.md) · [Typeset PDF](https://github.com/antaris82/CNNA-Research/blob/4cdf6e3f827d80365bea7019fc6ecbe928d6efa5/knowledge/reports/PAPER_E/two_channel_prototype/Paper_E_Prototype_R2.pdf) · [Source package](https://github.com/antaris82/CNNA-Research/blob/4cdf6e3f827d80365bea7019fc6ecbe928d6efa5/knowledge/reports/PAPER_E/two_channel_prototype/Paper_E_Prototype_R2_Sources.zip) · [Checksums](https://github.com/antaris82/CNNA-Research/blob/4cdf6e3f827d80365bea7019fc6ecbe928d6efa5/knowledge/reports/PAPER_E/two_channel_prototype/SHA256SUMS) · [Evidence by result](EVIDENCE.md)

The paper starts with one source and two receivers. It asks when a pair of local counters produces one mark per packet, and which specified dynamics can reproduce that property. A coherent receiver instead predicts a contrast loss. An independent charge supplies a norm debit in a separate study. Neither of the latter two calculations supplies a sequence of single physical clicks.

The 41-page edition retains a 15-page main argument. Section 4.3 gives the relative echo test. Section 6 starts with the adjacent-update test. Appendix I identifies the assumptions and the formal scope of the 20 numbered results. The [historical log](https://github.com/antaris82/CNNA-Research/blob/4cdf6e3f827d80365bea7019fc6ecbe928d6efa5/knowledge/reports/PAPER_E/two_channel_prototype/archive/Research-log-e43c4db4.pdf) remains unchanged.

## Proposition D.3

The [native proof map](native/README.md) records the local bound and the hypotheses of the asymptotic reductions. Two residual proof obligations are proposed for the catalogue. CL-324 concerns the actual phase arcs and limiting frequencies. CL-325 concerns near returns, separation and the complete common schedule. These studies are unsealed. They make no change to the production proof library or paper scope.

* [Targeted build](verification/D3/build.log) and [kernel replay](verification/D3/kernel.log) cover 227 studies, including seven new modules. The 1,179 pinned production sources were checked against the manifest. Production objects were reused.
* [Axiom inspection](verification/D3/axioms.log) covers 188 constants in the seven modules, including generated declarations. Only propext and Quot.sound occur.
* [Waiting controls](verification/waiting.txt) distinguish time to the permission condition from H13 time including the last held tick. See the [reproduction guide](https://github.com/antaris82/CNNA-Research/blob/4cdf6e3f827d80365bea7019fc6ecbe928d6efa5/knowledge/reports/PAPER_E/two_channel_prototype/README.md) for all scripts and the exact code inputs.
* Dot and Claude reviewed the preceding edition. The new arguments and modules await independent review. This is a research manuscript, with no external peer review or catalogue acceptance implied.

## Immutable edition

The full-lane transport includes the Markdown paper, studies and evidence. The linked companion commit 4cdf6e3f827d80365bea7019fc6ecbe928d6efa5 holds the exact PDF, LaTeX, programs and source archives. Use the PDF for the original figures and pagination.

| File | SHA-256 |
|---|---|
| Paper_E_Prototype_R2.pdf | e39dc3e532726aa929439ee45f35ce3f835b3e24e593b0c5412743348d5d7b62 |
| Paper_E_Prototype_R2_Sources.zip | c0af830e425bf8dffc4d0e6ed49e162955b3f9ff8a4a2655a8a6a77d3b0e0206 |
