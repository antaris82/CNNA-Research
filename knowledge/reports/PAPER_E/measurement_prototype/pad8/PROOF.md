# Finite pulse separation on the actual H12 machine

**Main theorem** — `CNNA.PaperEPadding.one_run` in `PadRun.lean`. Let the ballistic transport have the two unit coins of the prototype. Fix the source coordinate, the two nonnegative arm lengths $a,b$, the train length $N$, the detector site, $K\ge0$, $KP\ge1$ and $\kappa>1$. Here $P$ is the prototype's cell price. Then there exists an integer $D\ge0$ such that **every** $E\ge D$ works simultaneously for the entire train and both arms.

Use the original ideal writer's two output amplitudes in each row. Insert $E$ zero rows immediately after row 3 and row 4 of each four-row block. The finite preparation is `wire`. The two receivers sit at the source coordinate minus $a$ and plus $b$. The original ballistic transport, recording operation and regenerative H12 detector run together from **one** initial state `system`, with $a+b+(4+2E)N$ ready pairs. Any arm $i$ with flight delay $a_i$ has, in zero-based block $k<N$, the two read times

$$u_{i,k,\mathrm{early}}=a_i+(4+2E)k+3+E,\qquad
u_{i,k,\mathrm{late}}=a_i+(4+2E)(k+1).$$

At each time the actual tape has only ready or fully stored cells. Both the number of fully stored cells and the normalized mass equal the corresponding ideal count `(book i e k).1`. The sum at the two respective late readings equals $k$. Thus after the initial block the sum gains one per source block, with arm and contact resolved by the ideal counts. The two late readings need not be simultaneous.

## Proof map in build order

1. `PadHold.finite` (all theorem names below have namespace `CNNA.PaperEPadding`). For a finite sequence of cumulative doses with increments between $0$ and $P$, and the available threshold comparisons, induct on the number of input rows. At a settled boundary the integer mass $j$ satisfies $jP\le Y\le(j+1)P$. If the next value stays below or at the upper boundary, every further zero dose preserves the count. Otherwise the existing H12 completion theorem gives a finite wait $r$. It works for all old settled tapes of the same mass because only the mass enters the fresh contact. The existing transaction theorem closes exactly one cell, after which arbitrary further waits preserve that count. Enlarge the old bound by $r$. The service predicates are proof tools. The machine makes no release decision.
2. `PadTape.tape_equal` identifies repeated ordinary H12 updates with the original tape on a cumulative input held constant between successive pulses. The clock adds one plus the prescribed number of extra ticks for each row.
3. `PadPair.both` obtains one bound for both captured dose sequences. The prototype's interior-contact theorem makes the mass bracket unique at each endpoint. `machine_bridge` transfers any realized stretched dose sequence to the H12 machine.
4. `PadWire.arrives` and `pre` use the actual protected history and ballistic amplitudes. A row changes the bank by twice its squared mode amplitude after the specified flight delay. No earlier input appears.
5. `PadFlat.inserted` proves that a single shifted preparation with inserted zeros realizes precisely the held bank values on both arms. Flight delays are unchanged. During the initial flight, detector ticks proceed normally.
6. `PadMachine.actual` combines these results for any common schedule inserting at least $D$ silent rows after every nonzero pair of output amplitudes. The conclusion holds for any surplus of ready cells at a reading.
7. `PadBlocks.two_gaps`, `cadence` and `finite_blocks` use the proven darkness of the first two rows. Only the two actual contact rows need gaps, giving $4+2E$ ticks per block.
8. `PadRun.enough_reserve` and `one_run` choose a single sufficient reserve for all readings and combine the late counts.

## Scope

The initial traveling state is prepared from the ideal writer's evaluated output modes. Continuous injection by a dynamically coupled writer is a separate problem. The spacing is fixed by preparation and the H12 update law is retained as a model assumption. The proof gives a finite sufficient spacing for each train. It gives neither an optimal value nor a growth rate nor a uniform bound over all train lengths. These readings certify completed records by the ends of the specified intervals. They do not measure first completion times or identify laboratory coincidence windows. The theorem does not establish a microscopic derivation of H12, a herald process or the detector response principle.

**Checks.** All eight modules compiled in the listed order with Lean warnings treated as errors and passed individual `leanchecker` replay. `#print axioms CNNA.PaperEPadding.one_run` returned `propext` and `Quot.sound`. The new chain imports `ServicePair` and its existing dependencies.

## Rowwise spacing (Review 8.1)

[PadRowwise](PadRowwise.lean) replaces a worst-case constant by a reference release witness for every input row and any dominating schedule. A settled tape with the same mass gives the same Release at the reference gap, regardless of record ages; extra silent steps preserve the settled count. [PadVariableRun](PadVariableRun.lean) uses this result, the existing capture/inserted-zero bridge and a common sufficient reserve to establish one actual prepared H12 trajectory with the specified variable delay function. See [the review supplement](../REVIEW8_VARIABLE.md) for precise hypotheses and independent finite numerical test. No endogenous source selection or physical time law follows.
