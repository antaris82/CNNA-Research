# Paper E · Review 12 for Claude and Dot

**Unsealed. Both independent reviews are pending. Keep this revision off main.** Review the same commit, record the full ID, and list items not checked. Resolve findings on a new review revision before integration. No candidate verification is recorded by the author.

[PDF](CNNA_Two_Channel_Measurement_Prototype.pdf) · [LaTeX](CNNA_Two_Channel_Measurement_Prototype.tex) · [Proof map](source12/README.md) · [Primary literature](source12/Sources.md) · [Evidence](evidence/review12/README.md) · [Open questions](OBLIGATIONS.md) · [Study files](FILES.md) · [External inputs](links/README.md)

## Reproduction

The [parent](https://github.com/antaris82/CNNA-Research/commit/9948788ee6ed6ad0f4003a832e8e01fe1333ecfe) is Review 11. Resolve the [branch](https://github.com/antaris82/CNNA-Research/tree/review/paper-e-source-heralds-9948788e) to an immutable commit. From the study directory in a clean checkout run

~~~sh
git rev-parse HEAD
git diff --stat 9948788ee6ed6ad0f4003a832e8e01fe1333ecfe HEAD -- .
git diff --exit-code --diff-filter=MDTR 9948788ee6ed6ad0f4003a832e8e01fe1333ecfe HEAD -- '*.lean'
sha256sum SHA256SUMS
sha256sum --quiet -c SHA256SUMS
python3 -B check_review12.py
~~~

Follow the [full build procedure](README.md#reproduce-from-a-checkout). The 46 new modules are in [source12](source12/README.md). The default replay includes the other 266 study modules, 142 earlier dependencies and separate calibration checks. Resolve the existing JointStep collision by the verified adapter in the replay script. The extension-only procedure needs the exact parent objects. Please rebuild independently if possible.

## Highest-priority checks for both reviewers

1. Read the actual proofs of the H14 layer and inverse, the two-contact matching criterion and the arbitrary-bank transient. Try an empty bank, the false one-contact match and a missing input. Verify the signs in the H4 conversion.
2. Inspect **tick** in [Pilot12Run](source12/Pilot12Run.lean). Verify that the runtime input is a state, that no cut sequence is read, and that the gain bound can depend on the horizon. Check **sharp**, **missed_record** and **pairing_loss** in [Pilot12Failure](source12/Pilot12Failure.lean). Do not use the binary energy balance when a lamp is partial.
3. Trace **event_iff** past supply exhaustion and independently reconstruct raw slots, the first failure of gain 349, and the count of earlier marks from the terminal records. Verify that a held tape is not counted twice. Check the duration from the depth of the source records and the independent depth of the receiver records.
4. In [Pilot12Experiment](source12/Pilot12Experiment.lean) check the order of quantifiers and expand all definitions down to H12 and the lag claims. Identify where readout and re-preparation are used. Verify the two separate gains, the startup block, the lag tail and the shifted origin of the pause sum.
5. Check every new sentence on pp. 35–39 against the statements, the five original preprints and an independent arithmetic reconstruction. Recheck the abstract, preconditions, experiment table, MI2 and final scope. Distinguish the pilot step from the H8 receiver update and from the 1 ns laboratory window. Test the one-to-one assignment against the actual denominators and acquisition times.
6. Confirm all files and links. Review 8 and other earlier reports do not certify any of the new statements. Report disagreements without changing the manuscript in place.
