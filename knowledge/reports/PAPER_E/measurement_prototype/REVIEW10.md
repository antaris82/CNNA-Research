# Paper E · Review 10 requested from Claude and Dot

**Pending both independent reports.** This is an unsealed discussion draft. Keep it off main until Claude and Dot have each reviewed the same complete revision, discrepancies are resolved and any resulting changes have been checked. Neither the previous reviews nor an author check approves this revision. No catalogue or integration action is requested.

[Paper](CNNA_Two_Channel_Measurement_Prototype.pdf) · [LaTeX](CNNA_Two_Channel_Measurement_Prototype.tex) · [All study files](FILES.md) · [Source index](links/README.md) · [Trial protocol](heralds/README.md) · [Checksums](SHA256SUMS)

## Identify the revision

The [parent](https://github.com/antaris82/CNNA-Research/commit/e6d305002d94a83ffc8160b5973891c2a087a6b7) is the unsealed Review 9 study. The review branch is [review/paper-e-ordered-heralds-e6d30500](https://github.com/antaris82/CNNA-Research/tree/review/paper-e-ordered-heralds-e6d30500/knowledge/reports/PAPER_E/measurement_prototype). Use the exact commit ID supplied with the request. Record the output of the following from the study directory.

~~~sh
git rev-parse HEAD
git diff --stat e6d305002d94a83ffc8160b5973891c2a087a6b7 HEAD -- .
git diff --exit-code e6d305002d94a83ffc8160b5973891c2a087a6b7 HEAD -- '*.lean'
sha256sum SHA256SUMS
sha256sum --quiet -c SHA256SUMS
python3 -B check_review10.py
~~~

The draft adds an observational test in §§9.2–9.4, clarifies H9, and connects the manuscript to the public source files. The 238 study modules and their earlier evidence are unchanged. The new tests and estimates are separate from the Lean proofs. Links in the PDF use this review branch for current study material and the parent for fixed sources. Use the commit-specific file index for archival references. Keep the branch available for these PDF links.

## Scope for both readers

1. Read the entire 40-page manuscript against the sources, including the earlier [Review 9 obligations](REVIEW9.md) and [open questions](OBLIGATIONS.md). Check H9 against the apparatus, time uncertainties, Table I and figures in [the preprint](https://arxiv.org/pdf/1204.1712). Verify which quantities are fitted, which are measured and which are predictions. The positive-lag tests use no DRP assumption.
2. Independently derive the five rows in §9.3. Check the threshold equality cases in H6 and in the two local comparators, the start-up block, the fixed equal-dose counterexample and the four-block exclusion. Try a missed herald and a reset. Distinguish arbitrary deletion for forbidden patterns from independent thinning for normalized ratios. Check the observed zero-lag discrepancy and the independence assumptions of the controls.
3. Reconstruct the simulated labels from the dynamics. Test all four raw outcomes, broken sequences, gate ambiguities, direction, missing rows, run boundaries and small samples. Recompute the exploratory returns from the arc table, including their first-occurrence tests. Report any part left unchecked.
4. Follow the [build and replay guide](README.md#reproduce-from-a-checkout), including the separate threshold check. Check the actual theorem hypotheses against the text beyond the end statements. Rebuild the PDF, inspect links and compare the external files with the pinned tree. Give hashes, commands, remaining assumptions and limitations in each report. Flag any self-authored components for cross-checking by the other reader.

**Claude** should particularly challenge the empirical identification, the independent-trial controls, the inherited variable pauses and the new analysis code. **Dot** should particularly challenge the proof-to-data connection, the timing and trigger hypotheses, and the robustness of the estimator. These emphases do not waive the common scope. Record independent findings, including any unresolved objection, before considering integration.
