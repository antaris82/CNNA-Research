# Review 8 · Timing, late choice and several outputs

**Subsequent supplement:** [Review 8.1 · Variable spacing](REVIEW8_VARIABLE.md). The following is the parent proof map; its counts refer to Review 8.

Unsealed study for independent review. Parent [c856900a](https://github.com/antaris82/CNNA-Research/commit/c856900ad84498fb1ef6b435f0dbd17160a8aa39). The 201 earlier proof modules are unchanged. The review of that parent does not establish any of the additions here.

[Manuscript](CNNA_Two_Channel_Measurement_Prototype.pdf) · [TeX](CNNA_Two_Channel_Measurement_Prototype.tex) · [Evidence](evidence/README.md) · [Proof conventions](PROOF_NOTES.md) · [Separate analysis](numerics/Spacing.md)

## Read this as a test of the instrument

* **H6** converts cumulative weight to a count by a chosen rule. The tests in §§10.3–10.5 allow specified initial credits.
* **H11** transfers energy into fresh elements and shifts earlier records. A counterexample at low intensity concerns its full-release criterion. The separate positive control is essential for testing homogeneity.
* **H12** also acts on earlier, partially excited elements. At the original cadence, one arm can initiate a second record before a previous record has finished.
* **H13** admits the next sample after a local wait. The new source in §8.18 spaces all packets in advance and uses H12 directly. No detector checks a floor or queries a release clock in that run.

## Claims and tests

| Manuscript | Check | Scope |
|---|---|---|
| §7.1 | [Angle](angle/Angle.md), [lag coding](coding/LagCoding.lean), [limit](formal/LagLimits.lean) | The paper uses ordinary rotations and an explicit arc overlap calculation. The earlier Lean results are unchanged. |
| §8.17 | [Dot modules and controller](dot8/PROOF.md) | The cost assumes the H13 final transfer. Continuous arrivals, one slot per sample and serial service are needed for the buffer conclusion. The four-input obstruction needs independent input and control data in an orthogonal sum. |
| §8.18 | [One run](pad8/PadRun.lean), [proof map](pad8/PROOF.md) | One common gap for each finite train. The state contains one supply for the entire run. The two arms are read after their respective flight delays. |
| §§8.18 and 8.20 | [Proof and external lemma](numerics/Spacing.md), [margin computation](numerics/finite_margin.py) | The explicit size, perturbation estimate, limiting frequencies and logarithmic order are analytical or numerical results outside Lean. |
| §10.2 | [Independent seven-step enclosure](numerics/ray_independent.py) | Stationary incident orientation and a specified coherence operator. It tests full releases on the same intensity ray at fixed gain. |
| §10.4 | [Optics](dot8/DotDelayedChoice.lean), [fixed imports](dot8support/PROVENANCE.md) | The final switch does not enter the earlier dynamics. Full collection includes the source remainder. No random switch, herald or spacelike timing test is implemented. |
| §§10.4–10.5 | [Exact counters](many8/PROOF.md), [independent rational controls](many8/check.py) | Empty initial credits, complementary credits, arbitrary settings and restricted settings have different quantifiers. Three-channel density uses an extra analytical hypothesis. |

## Three points for the independent reader

1. **Check the strongest timing claim.** In [PadRun](pad8/PadRun.lean) follow the same initial state through the two readings of every block. Check that the bound on ready pairs is chosen before the block, arm and contact. The trajectory uses the original recording operation and the H12 machine. The prepared field is specified from the writer outputs, with zeros inserted before propagation. The writer is not evolved together with the field. The model still reads a whole local cumulative weight and supplies state-dependent active dynamics. Physical equilibration and back-action remain unresolved.
2. **Try to break the timing inference.** First unit output and permission to advance differ when the input saturates a fresh element immediately. The [clock test](dot8/clock_check.py) starts both counters at zero, accepts the first sample at 1 and omits propagation delays. Its first equal index is 89, with source labels 18 and 19 in one-based output, or 17 and 18 in the manuscript. Among 6,000 blocks there are 290 equal first-output pairs and 285 equal advance pairs. Every offset tested from −4 to 4 still pairs different source blocks. No raw laboratory coincidence is inferred.
3. **Vary the initial credits.** A first strictly split input into empty H6 counters gives zero marks even if fully routed blocks preceded it. There are also prepared families with one mark for *any number* of outputs. Check [rotating_exclusive](many8/ChannelIdentity.lean). Neither observation solves the problem of assigning an entire group of detector events to exactly one physical scattering channel.

## Source and attribution

* Jan Seeck edits Paper E. Formalization is credited to OpenAI (Sol 6.x, Astra 6.3 and Dot). Anthropic (Claude Opus 5.5 and Fable 5.2) is credited for prior review. Claude proposed D5 and D6, including a test with delayed choice. The parent tracking proof and optional recontact proposal remain credited to Claude.
* Five unchanged Dot files supply service and optical results. Ten imported files supply additional mirror dependencies. OpenAI added the four-input controller test, the eight padding proofs and the seven channel proofs in this revision. The comparison with Review 7, interval controls and additional analytical arguments are author work. No new proof has been independently accepted.
* Stör's [post 18](https://www.astronews.com/community/threads/a-qft-based-quantum-universe-without-many-worlds.12619/post-157189) explicitly names Wigner while describing a late switch after a two-path split. The manuscript identifies the arrangement by the experiment of [Jacques et al.](https://arxiv.org/abs/quant-ph/0610241) and avoids attributing the name Wheeler to the post. The post also asks about localized initial ionization, several outgoing particles, separated groups, nonstationary input and limits on possible models. It gives no rate prediction for H6.
* The [Entropy paper](https://doi.org/10.3390/e28111265), §§4.1–4.4, identifies the classical outside-description issue (MCH), localized events (MD), persistence (MP), the Born rule (MB) and state update (MC). The distinction between MI1 and MI2 and the attribution of the detector response theorem remain in §§10–11. The product discussion was checked in [Universal quantum physics](https://arnold-neumaier.at/ms/univQP.pdf), §9.1, printed p. 30. Compression of joint effects has to be justified separately.

## Reproduction

Run from the study directory with Python 3.10 or later.

~~~sh
sha256sum --quiet -c SHA256SUMS
python3 -B check_review8.py
~~~

For the Lean toolchain and upstream build, use the [root instructions](README.md). The numerical commands are independent of Lean and of the external lemma used for the spacing estimate. Report the full commit, the digest of SHA256SUMS, build order and the exact theorem or time convention under test.
