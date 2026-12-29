# Targeted native replay

The sources in this revision reproduce the corrected source hashes in [the host record](https://github.com/antaris82/CNNA-Research/tree/7e32e7992244e957db937fb3ce4dfde4fe6b53f6/evidence/dot/d2-native-host-a1a146a6). The uncorrected revision is a1a146a6f22f99304edc8101055ea0f825b75c52. See the original diagnostics and the corresponding three patches there. The additional six angle imports are pinned to 24195baaf8aee118a19088ed82b00890af313f87. Source base 7ccf5859b9118ec7fc5062f8edfaf0f2dbb3069b, Lean 4.35.0.

D2ArcCost qualifies three uses of CNNA.SeriesD2Relative.back. D2Power reduces the two lambda applications before rewriting. D2Mesh qualifies CNNA.SeriesD2Arc.energy. The statements and hypotheses are unchanged. The two line and hash tables have been regenerated. D2Final is unchanged and depends on the corrected imports.

Dot reports compilation and kernel replay of 14 modules and 303 axiom queries on these exact file contents. All 303 declaration identities and profile entries were checked against this set of sources. The dependence on published project modules is a validated cache reuse. This is a paper replay, without a catalogue action or author self-approval.
