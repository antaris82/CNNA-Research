# Fixed-gain checks

For the new certificates run `python3 band.py`, `python3 settled.py` and `python3 chord_integer.py`. See [Band.md](Band.md), [Settled.md](Settled.md) and the [explicit robust bound](../sweep/PROOF.md). Results are in [onset.log](../evidence/onset.log). The following commands reproduce the earlier 22 rows.

Run `python3 check.py` from this directory using the Python standard library. The individual commands below expose each comparison.

```sh
python3 fixed_intervals.py > run.csv
cmp fixed_intervals.csv run.csv
python3 fixed_intervals.py --extra > extra.csv
cut -d, -f1-4,6- run.csv > a.csv
cut -d, -f1-4,6- extra.csv > b.csv
cmp a.csv b.csv
python3 net_bound.py
python3 recontact_burst.py
```

All 22 rows reproduced at both precision schedules, including the displayed bounds. These are finite interval calculations outside the Lean kernel. [Recurrence.md](Recurrence.md) gives a separate, uniform mathematical argument for H11. [Recontact.md](Recontact.md) constructs simultaneous completions under self-recontact for general bounded-step doses.

## What is counted

Rows use the rotating input \(q_*\), \(P=3033/1024\), and normalized gain \(g=KP\). The observer corrects the propagation delay in each arm. The two leading silent ticks and the two contacts of every block are all advanced. Each arm has enough supply through its last corrected contact. The observation stops there.

The fresh element reads the mass before older elements update, as in `FiniteBench.step` and `ActiveTape.push`. With normalized cumulative dose \(W=Y/P\), mass \(M\) and \(z=\operatorname{clamp}_{[0,1]}(g(W-M-1))\), its lamp weight is \(z(2-z)\). The column `kappa=0` means the protected roll of H11. Older weights then remain fixed. Positive values of \(\kappa\) simulate a different feedback law. Each older weight \(l\) simultaneously becomes
\[
1-(1-l)\max(0,1-\kappa l)^2 .
\]
A completion occurs once, on first reaching lamp weight one. Multiple ages can contribute to one saturated element. This count has no automatic interpretation as an individual material click.

A row contains blocks \(0,\ldots,N-1\). Defects count all blocks from 1 through \(N-1\) with completion count different from one. The columns `post_*` exclude the first partially lit block and all earlier ones. Column `at` gives the arm and zero-based tick within the first partial block, with 2 early and 3 late. The gap bounds enclose \(W-M\) over both arms after each tick. The last two columns enclose the sum of the two final masses. Pending regenerative cells and their maximum completion ages in ticks refer only to positive \(\kappa\).

## Arithmetic

The signed weight is \(w_A(k)=1/2-t_k\sqrt7/4^{k+1}\), where \(t_0=0,t_1=3,t_{k+2}=t_{k+1}-16t_k\), from the twice-angle recurrence. Arm B receives \(1-w_A\). Only integers enter this recurrence. The initial radical enclosure comes from the integer square root of \(7\cdot 2^{2b}\). Every increment uses the outward-rounded shares \(0,0,81/337,256/337\). Both response polynomials increase on their unsaturated intervals, so evaluating endpoints with directed rounding encloses the updates. For regenerative cells the stored endpoint sums are removed exactly from the two integer ledgers, leaving the same integer completed mass on each side.

A gate classification is accepted only when the entire control interval is nonpositive, strictly inside the unsaturated range, or at least one. Old-cell saturation similarly uses the whole interval. Ambiguity restarts the entire run at higher precision. A persistent ambiguity fails the program. No floating-point tolerance classifies an event.

## Consequences for Review 4

- At \(K=1994\), block 345 is empty. The remaining 1,703 blocks through 2,048 have one completion each.
- At \(K=280\), the figure 286 out of 1,724 describes only blocks 325 through 2,048. With all three gains evaluated over blocks 1 through 5,999, defects number 1,300, 724 and 223 at \(K=280,1995,20000\), respectively.
- Integer \(K=1995\) gives \(g=5909.0185546875\). Rounding the gain to 5909 changes 724 defects to 723. Both runs with recontact at \(\kappa=2\) have six defects.
- At \(g=50,200\) the H11 defect counts are 1,621 and 1,291. The earlier 60-digit decimal values 1,507 and 1,687 are unstable. Unsaturated feedback can multiply mass errors by up to \(2g-1\) in one tick.
- At \(K=280,\kappa=2\) block 5,052 contains three completions, one in A and two in B. Counting only empty and double blocks would miss this case. The gap can become negative because the extra feedback releases additional reservoir energy. Neither the H11 gap proof nor its uniform defect theorem transfers directly.
- At \(g=1\), after 5,000 blocks the total mass belongs to \([4998.377465,4998.377466]\), with zero completions.
