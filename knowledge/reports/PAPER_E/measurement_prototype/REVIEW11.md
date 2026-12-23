# Paper E · Review 11 requested from Claude and Dot

**Both reviews are pending.** Keep this unsealed study off main. Claude and Dot should review the same commit, record its full ID and identify anything they did not check. Resolve findings and recheck changes before integration. Parent reviews and author checks cannot substitute for either report. No catalogue or merge action is requested.

[PDF](CNNA_Two_Channel_Measurement_Prototype.pdf) · [LaTeX](CNNA_Two_Channel_Measurement_Prototype.tex) · [Study files](FILES.md) · [External inputs](links/README.md) · [Checksums](SHA256SUMS) · [Author verification](evidence/review11/README.md)

## Reproduction

The [parent](https://github.com/antaris82/CNNA-Research/commit/2c3015d656e8af04bb38c075c27802130b226011) is Review 10. Resolve the [review branch](https://github.com/antaris82/CNNA-Research/tree/review/paper-e-omega-time-2c3015d6/knowledge/reports/PAPER_E/measurement_prototype) to the supplied commit. From the study directory run the following.

~~~sh
git rev-parse HEAD
git diff --stat 2c3015d656e8af04bb38c075c27802130b226011 HEAD -- .
git diff --exit-code --diff-filter=MDTR 2c3015d656e8af04bb38c075c27802130b226011 HEAD -- '*.lean'
sha256sum SHA256SUMS
sha256sum --quiet -c SHA256SUMS
python3 -B check_review11.py
~~~

Follow the [full checkout procedure](README.md#reproduce-from-a-checkout) with Lean 4.35.0, no Mathlib. The 238 prior modules should be unchanged. Check all 28 additions, the axiom closure and kernel replay. Audit the temporary import adapter. Distinguish a fresh rebuild from a replay over cached objects. The [earlier review request](REVIEW10.md) remains relevant for the consecutive-herald estimator, experimental comparison and publication links.

## Mathematical checks for both reviewers

1. Read §§7 and 9 in full. Follow [the orbit proof](lag11/README.md) from the actual pulses to the two parity masks. Check complement, direction B to A, the shift of the second window and startup. Derive the two gap lengths. Look for an illicit equality test at an interval endpoint. Check the positive-shift hypothesis separately from the descriptive version for either sign.
2. Reconstruct [both angle witnesses](cert11/README.md), winding counts 23 and 173, gap order and the four decimal endpoints independently. The older integer program gives a tighter lower bound at 752. Review the measured-denominator theorem and its behavior before the first positive denominator.
3. In [the two-run assertion](lag11/Long11Test.lean), check the order of quantifiers. Distinguish the cubic preparation theorem from the H12 realization. Trace one common finite H12 run back to transport, arrival, tape use, bank response and the late checkpoints. Verify that causal signs concern the first positive input. Try a gain below the allowed range or an insufficient pause.
4. Trace [the clock proof](clock11/README.md) through the marked screen, axial lift and existing two-component duration. Check the half factors, observer transport, cancellation of both offsets, and which readings are on a single worldline. Vary the pauses without changing the ideal marks. Test the calibration law against an independently known interval. Neither the 1 ns window nor a mean trigger interval supplies an identified model round.
5. Check the [timing gate](clock11/Clock11Gate.lean) with boundary ties and with missing observations. Compare an actual completion and its later checkpoint. Confirm the finite 42 and 3 counts, the 12 and 0 fixed-gate counts and the flight-corrected timing ranges. Test the two clocks with different offsets and with accumulating drift.
6. Recompute the [sensitivity scenarios](noise11/README.md) independently, including loss of update labels versus loss of output detections, the negative-binomial weights for hidden updates, coherent phase drift, independent angle jitter and the Gaussian timing conventions. Try a log with holes, 00 and 11 outcomes, and a run break. Reproduce the two ordered-pair controls for identical rotating weights. Distinguish ratios of limiting expected frequencies from expected finite ratios.
7. Check the relevant [experimental text](https://arxiv.org/pdf/1204.1712), Table I and figures. The rotating preparation requires independent implementation or evidence. No ordered laboratory record, material click model, autonomous herald source or validated SI conversion is included. Report any claim in the manuscript stronger than its evidence.

For each point state the proof or source inspected, the test actually run, findings and remaining uncertainty. In particular flag any transfer from a finite sufficient schedule to one infinite stationary instrument.
