# Static control for Paper E, Section 8

This unsealed study tests the role of preparation. Each block starts a fresh register run from the same port direction $(a,-a)$ with $a^2>0$. The apparatus input is $(a,a)$. Repetition replaces the rotation in H2. It is an experimental control in the model, with the original protected register dynamics inside each block. It says nothing about the identity being an orbit of the free rotor.

## Proof dependencies

All declarations below are in `CNNA.PaperEStatic`. The construction uses Lean 4.35.0, native `TreeN` indices and `TreeR QStar` weights. No Mathlib module or bridge is used.

* [StaticRegister](StaticRegister.lean) sums `ffDRPRecordE` from the calibrated Ω source at an arbitrary storage horizon in each block. The two arms may use different horizons. Each contributes $w=Ga^2$ per block. The chosen price $P=2w$ is $(2G)T$ in the paper's notation, by `normalization`. The first contribution is computed from `fresh` using `write_split`, strictly between zero and $w$. The theorem `history_symmetry` specializes CL-300's `no_intensity_split` to an arbitrary common test of the sequence of full squared histories. Signed amplitudes need not agree.
* [StaticControl](StaticControl.lean) uses the prototype's `LocalGate.Spec`. An integer count $m$ and a remainder $r$ must obey $mP+r=W$ and $0\le r<P$. The proof constructs and uniquely identifies both count sequences for empty balances. Theorems `boundary_iff` and `early_iff` give $\lfloor n/2\rfloor$ at the start and early contact of block $n$. Thus odd blocks mark at the late contact, including exact threshold equality. The theorem `static_control` counts exactly $\lfloor n/2\rfloor$ double marks in $[0,n)$. Its joint count uses both increment tests.
* [StaticPreload](StaticPreload.lean) classifies all maximal boundary counts for prescribed initial balances $x,y\in[0,P)$. The theorem `preload_classification` gives $\lfloor n/2\rfloor$ below $P/2$ and $\lfloor(n+1)/2\rfloor$ at or above $P/2$. For every block, `preload_exclusive` gives exactly one increment iff $x<P/2\le y$ or $y<P/2\le x$. The proof obtains the comparison at the cut from the integer readout at the first boundary. It assumes neither decidable order on arbitrary reals nor a general floor operation.

The price, repetition and maximal-output rule are supplied. The preload result concerns block boundaries. It does not derive unequal initial balances or a physical click mechanism. In particular, anticoincidence with a static input is possible under this rule only with suitable initial asymmetry.

## Replay

First build the original study dependencies of `Trajectory`, `IntensityHistory`, `LocalGate` and `WriteWeights`. Keep their object directory and the productive project targets on `LEAN_PATH`. From this directory run

~~~bash
set -eu
export LEAN_PATH=".:$LEAN_PATH"
for module in StaticRegister StaticControl StaticPreload; do
  lean -j2 -DwarningAsError=true -o "$module.olean" "$module.lean"
done
leanchecker -v StaticRegister StaticControl StaticPreload
lean -j2 -DwarningAsError=true --stdin < evidence/Queries.lean.txt
python3 check_static.py
~~~

The [build](evidence/build.log) and [kernel replay](evidence/kernel.log) cover the three modules. The [axiom queries](evidence/axioms.log) cover 24 public theorems and 11 public definitions. The only reported dependencies are `propext` and `Quot.sound`. The separate [finite calculation](check_static.py) iterates contact increments with rational arithmetic, testing 1,156 initial pairs over 2,050 blocks including the threshold tie. Its [output](evidence/control.log) is outside the proof. These are author checks.
