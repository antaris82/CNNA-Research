# Guide to the unsealed extension of d9039299

The editor is Jan Seeck. OpenAI (Sol 6.x, Astra 6.3, Dot) is the formalization team. Anthropic (Claude Opus 5.5 and Fable 5.2) is the review team. The previous technical reviews cover the parent within their stated scopes. This revision awaits independent review.

| Check | Source and status | Try to falsify |
|---|---|---|
| Uniform recurrence | [RobustGap](sweep/RobustGap.lean), [proof](sweep/PROOF.md). Native, arbitrary real gain $g≥1$ on the ideal train | Inspect both quantifier orders and every raw tick. No equality oracle or terminal marking assumption. Verify that doubling the gain is restricted to the covering estimate. |
| Exact classifications | [H11Marks](algorithm/H11Marks.lean), [H11Uniform](algorithm/H11Uniform.lean). Native on the quadratic field | Check the prearrival, early, late and tail values against the captured bank. Try a threshold tie. The computed state is separate from the proof of its existence. |
| Gain onset | [Band](numerics/Band.md), external integer enclosures | Check endpoint rounding in the 184 rectangles and the finite startup. No monotonicity of the event sequence in gain. The very late witness is not asserted to be the first. |
| Settling | [H12Remainder](completion/H12Remainder.lean), [proof](completion/PROOF.md). Native lower bounds | Check that indices are distinct old slots, the supply lasts through all updates and per-arm residues are positive. Source labels and timing are separate. |
| Excess starts | [Settled](numerics/Settled.md). Paper proof and reproducible enclosures | Challenge either parity, the timing of the mass readout, the pre-update lamp deficit or the bounded silence assumption. Positive density concerns stopping lengths for each arm individually. |
| Unitary extension | [H12Auxiliary](completion/H12Auxiliary.lean). Native for additive squared separation | No fixed common auxiliary for this pair of cell outputs, even with arbitrary auxiliary outputs. Test alternative physical embeddings. The tensor-product comparison is a separate argument in the manuscript. |
| Post 17 | [DimResponse](sweep/DimResponse.lean), manuscript pp. 26–28 | Which current or event is actually observed? Is the admitted source stationary? Does the same instrument produce the joint process? |

## Review order and reproducibility

Use the [replay instructions](README.md#reproduce-from-a-checkout) and [audit scope](evidence/README.md). Then run the three standard-library scripts below from the package root. Compare [onset.log](evidence/onset.log). The oriented-chord check raises large exact integers.

~~~sh
python3 numerics/band.py
python3 numerics/settled.py
python3 numerics/chord_integer.py
~~~

Review 5's DotWindowCounting and DotRenewBackAction were received as files and retained byte for byte. The other new modules connect those arguments to a finite train, supply an independent stronger gap theorem, and quantify response and storage. No candidate, verification or publication event is requested. Report the Git commit and the SHA-256 of SHA256SUMS.
