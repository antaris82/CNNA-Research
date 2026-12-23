# Testing the counting law with ordered heralds

[Paper, §§7 and 9](../CNNA_Two_Channel_Measurement_Prototype.pdf) · [Data analysis](ordered_heralds.py) · [Tests](test_ordered_heralds.py) · [All files](../FILES.md)

The simplest test uses a heralded source, a fixed balanced beam splitter and two output detectors. The question is whether one arm can register on two consecutive heralds. It tests a **particular assignment** of optical trials to the two counters in H6. A balanced beam splitter alone does not imply this assignment. No detector response principle enters the prediction.

## Decide which input is being tested

* **Constant equal doses.** Assign exactly half the common threshold to each arm at every trial. With no hidden updates or resets, each counter fires on one fixed parity, whatever its initial balance. After arbitrary deletion of output marks, neither AA nor BB can occur at lag one. One genuine such pair refutes these joint assumptions. For independent identical trials the pair probability in arm i is its single probability squared. Background, missed heralds and afterpulses matter. A dead time can also manufacture a zero.
* **Rotating doses.** Start with the specified direction and empty balances of Eq. (8). For example, a calibrated polarization sequence and a polarizing splitter could supply the required weights. Verify the input sequence separately. One same-arm pair is now allowed. Four successive hits on the same arm are forbidden by Proposition 7, even after output losses. Section 7 also gives quantitative limits. The prepared finite H12 runs reproduce block labels under their own hypotheses. Counting by physical arrival time requires an additional timing model.
* **Independent controls.** Use either a fixed source or the same sequence of weights as the rotating test, with one exclusive draw per trial. These are comparison laws with explicit independence assumptions. Quantum mechanics alone does not require independent trials for every source.

The normalized B-to-A predictions in the manuscript use independent detection losses with fixed positive retention in each arm, independent of the preparation and history. For the static case the initial balances must keep the indicated parity relation throughout the run.

| Trial law | Same herald | Next herald | Two heralds later |
|---|---:|---:|---:|
| Equal doses, H6, aligned parities | 2 | 0 | 2 |
| Equal doses, H6, opposite parities | 0 | 2 | 0 |
| Fixed independent single excitations | 0 | 1 | 1 |
| Rotating independent single excitations | 0 | 15/16 | 95/64 |
| Rotating H6 | 0 | 0.928238 | 1.832404 |

The first row already conflicts with the very small same-herald ratios derived from [Guerreiro et al., Table I](https://arxiv.org/pdf/1204.1712), if the separately measured rates are comparable and the loss assumptions hold. The published totals and delay histograms do not retain the order for the positive-lag tests. An archived sequence of synchronized time tags could suffice if it also supports the proposed trial assignment. Otherwise repeat the acquisition. Testing the rotating preparation requires that preparation or a separately justified identification with it.

## Acquisition and analysis

1. Before looking at ordered outcomes, fix the preparation, run boundaries, accepted herald criteria, arm delays, gates, primary statistic and comparison law. Record synchronized H, A and B time tags, settings, live times and excluded intervals. Preserve empty and double outcomes. Specify how to handle multiple output hits and overlapping gates. Keep both geometries separate.
2. Check whether each herald indexes exactly one active update. A missing herald with an unobserved update can turn lag two into observed lag one. Bound those errors separately from loss of output marks. Measure background, afterpulsing, dead time, multipair contamination, timing drift and assignment errors. If these cannot be controlled, testing the ideal zeros is inconclusive.
3. Use a separate run ID after a gap or a reset. Do not select trials by output. Never compress a list of detections into a list of trials. The one-nanosecond window in the experiment, the illustrative tick in H9 and the **number of intervening trial steps** are distinct.
4. For B at k and A at k + lag, use only pairs inside each uninterrupted run. Let n count eligible pairs, b the first B marks, a the second A marks and m the joint occurrences. The raw fraction is m/n. The normalized estimate is nm/(ba), undefined for a zero margin. The finite estimate need not equal its limit. Pool only comparable runs. Check reverse order separately.
5. Predefine the uncertainty analysis using independent acquisitions or a specified dependence model. Adjacent pairs overlap. A nonzero observed count requires a comparison with spurious pairs and their uncertainty. Failure to see a forbidden pair is meaningful only with adequate sensitivity. The counter below performs no gate selection, noise subtraction or significance test.

## Run the analysis

From this directory, with standard Python 3.9 or later, use a CSV with the header **run,trial,A,B**. Trial IDs are consecutive integers within each run. A and B are bits after gating. Each accepted herald has exactly one row. The following illustrates the file format only.

~~~csv
run,trial,A,B
first,1,0,1
first,2,0,0
first,3,1,0
first,4,1,1
~~~

~~~sh
python3 -B ordered_heralds.py synthetic.csv
python3 -B test_ordered_heralds.py
python3 -B ordered_heralds.py --exploratory synthetic.csv
python3 -B long_lags.py
~~~

[Example CSV](synthetic.csv) · [Expected output with exploratory lags](synthetic.log) · [Derivation of the exploratory lags](LongLags.md) · [Return calculation](long_lags.py) · [Return bounds](long_lags.log)

The example is synthetic. It maps the arm labels of [the 6,000-block model calculation](../evidence/completions_9.csv) to the 5,999 active indices 1 through 5,999. Block 0 is a specified start-up block in this simulation only. No output data determine the selection. In a laboratory run keep all accepted heralds, including every 00 and 11. The example uses simulated block identities and does not infer a match from completion times.

The script finds 1,391 B-to-A pairs among 5,998 eligible lag-one pairs and 2,749 among 5,997 lag-two pairs. For the first 2,047 anchors the counts are 474 and 939. Lags 100 and 752 are optional model-selected checks. They count herald steps, not nanoseconds. The [two H6 limits](../lag11/README.md) and [bounds](../cert11/README.md) are now proved in Lean. The lag selection search and finite examples are numerical checks. If original update indices are known but some rows are missing, use the [indexed analyzer](../noise11/README.md#pairing-with-gaps-in-a-real-index).
