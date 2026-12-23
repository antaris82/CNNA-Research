# Paper E · From mode weights to detector records

[English manuscript](CNNA_Two_Channel_Measurement_Prototype.tex) · [Compiled PDF, 10 pages](CNNA_Two_Channel_Measurement_Prototype.pdf) · [Lean study](../register_complexity/temporal/limits/prototype) · [Earlier register apparatus](../register_apparatus/README.md)

This is a manuscript for independent review. It carries no catalogue decision or release approval. The draft cites [the original Lean snapshot](https://github.com/antaris82/CNNA-Research/tree/d915ff621c67be4693fbad523ad2876c52a366e2/knowledge/reports/PAPER_E/register_complexity/temporal/limits/prototype). The prototype directory in this checkout has the same Git tree ID `7589088392200e5bef2d725573a701530adfef8b`. Use the source and build instructions in [the prototype handoff](../register_complexity/temporal/limits/prototype/HANDOFF.md) and [the local readout handoff](../register_complexity/temporal/limits/prototype/local/HANDOFF.md).

## Checking the claims

| Section | Starting points | What to check |
|---|---|---|
| 2 | [Preparation limits](../register_complexity/temporal/limits/prototype/ProbeWindow.lean), [residuals](../register_complexity/temporal/limits/prototype/ProbeCut.lean), [two contacts](../register_complexity/temporal/limits/prototype/local/ContactDynamics.lean) | Separate the supplied operator identities from the chosen reference, normalization and effective complex-mode representation. |
| 3 | [Orientation](../register_complexity/temporal/limits/prototype/Orientation.lean), [timing](../register_complexity/temporal/limits/prototype/SyncOmega.lean), [one-arm reconstruction](../register_complexity/temporal/limits/prototype/local/SingleArm.lean), [error bounds](../register_complexity/temporal/limits/prototype/local/Noise.lean), [potential](../register_complexity/temporal/limits/prototype/Primitive.lean) | Check what can be reconstructed from weights alone and what needs the initial reference. |
| 4–5 | [Counter](../register_complexity/temporal/limits/prototype/IntrinsicCounter.lean), [instrument](../register_complexity/temporal/limits/prototype/Instrument.lean), [combined statements](../register_complexity/temporal/limits/prototype/local/LocalApparatus.lean), [rigidity](../register_complexity/temporal/limits/prototype/local/Rigidity.lean) | Compare the hypotheses of maximal output, finite-horizon stability and eventual unit total increments. The paper gives a classical proof of threshold rigidity. |
| 6 | [Contact alternatives](../register_complexity/temporal/limits/prototype/local/ContactDynamics.lean), [gain test](../register_complexity/temporal/limits/prototype/local/GainTest.lean), [restart](../register_complexity/temporal/limits/prototype/local/RestartTest.lean), [trigger bound](../../../../PHASE_III/Phase3_0185/GenesisDRPMetastability.lean) | Check the weaker intermediate balance, extra response conditions and the scope of the amplification bound. |
| 7 | [Finite run and delay tests](../register_complexity/temporal/limits/prototype/Latency.lean), [lag bound](../register_complexity/temporal/limits/prototype/LagFloor.lean) | Check Theorem 8 independently. The exact limiting densities are additional analytic results. The finite counts for 2,047 pairs are 0, 474 and 939. |
| 8–10 | [Experimental comparison](../register_complexity/temporal/limits/prototype/Vergleich.md), [Guerreiro et al.](https://arxiv.org/pdf/1204.1712), [Neumaier and Stör](https://doi.org/10.3390/e28111265), [Neumaier](https://arnold-neumaier.at/ms/univQP.pdf) | Check conditioning, timing, the compression example and the pure-meter argument separately. No physical identification of a mark with a click is claimed. |

## Reproducing the PDF

Run the following command twice in this directory with a standard TeX Live installation.

```sh
pdflatex -halt-on-error -interaction=nonstopmode CNNA_Two_Channel_Measurement_Prototype.tex
```

The following SHA-256 digests identify the uploaded draft files. A local PDF rebuild may differ in metadata.

```text
4d04dc1e249b3b5d9739ad44762b1c7699341a92e48df00f9e8799397dfec2ad  CNNA_Two_Channel_Measurement_Prototype.tex
5bb1bcfc8291281ecb897cfa87924a670be41ee75aeaedafa4dcd0f2790bdb7c  CNNA_Two_Channel_Measurement_Prototype.pdf
```
