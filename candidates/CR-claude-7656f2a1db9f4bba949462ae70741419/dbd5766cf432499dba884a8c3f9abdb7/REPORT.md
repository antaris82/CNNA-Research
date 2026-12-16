# CL-104 dynamical-necessity follow-up: the native word is not the outlet

Target `CR-claude-7656f2a1db9f4bba949462ae70741419`, Dot claim
`dbd5766cf432499dba884a8c3f9abdb7`, source commit
`be7dfa21f8f345a4c7075dc371df2a497b4dcbcd`. Native Lean 4.35.0.

## Statement and scope

The unmodified, integrated R249 Foil two-tick leaves its actual base/dark
plane invariant, for every natural number of repetitions and all chart
inputs. Any pairing read orthogonal to those two actual axes gives zero
at every repetition. No exterior ladder or cell coupling is needed for
this actual reversible evolution.

For a unit base input, compare its actual base-cut amplitude with the
actual third-child-bank amplitude of the CL-104 outlet witness
`cl104WitnessSite` / `cl104WitnessChild`, each in its own normalized
coordinate. After one block (two ticks) they both equal $a$. After two
blocks (four ticks) they are respectively $a^2-\beta^2$ and $a^2$;
the exact difference is the strictly positive native rational
$\beta^2=16\lambda(1-\lambda)(1-2\lambda)^2$. They therefore cannot have
identical read histories. This refutes dynamical necessity for the
specified unmodified foil word and shows why the one-block match does
not entail the outgoing coupling.

## Reuse and dependencies

Import the integrated native `Phase3_0212.CL104Outlet` only. Use
`cl104_two_tick_chart` and the precise shape of `ffFoilAdjacentChart` for
the native plane, `ff_foil_base_cut_on_chart` and
`ff_foil_adjacent_read_chart` for the actual read, `cl104_cut_orbit_u`
and `cl104_gUU` for the actual outlet witness, and `cl104_beta_sq_rational`
and `cl104_beta_sq_pos` for the strict gap. The integrated
`cl104_first_step_binding` identifies the cell matrix on its two input
axes with the foil two-tick matrix; it does not identify their ambient
state vectors or assert identical global first steps. The new comparison
does not assume those stronger identities. `cl104_final_read_contrast`
already compares final versus repeated projections of the foil alone;
it is not a two-realization result for the foil and protected bank.

## Derivation and countercheck

Induct on the actual two-tick update with the native chart theorem.
Expand a chart vector into its scaled axes; the two assumed orthogonal
pairings give a zero read without a classical projection theorem.
For the scalar comparison start on the native base axis and, separately,
on the explicit unit bank mode. The native first rotation gives
coordinates $(a,\beta)$; the same native rotation feeds the dark mode
back with coefficient $-\beta$ on the second block. The outlet bank's
actual cut read is $a^n$ by its no-return construction. Subtraction is
checked as an exact positive gap, not an absolute error estimate or
assertion about the order of squared energies.

`controls.py` uses exact fractions at 511 arities $p=2,\ldots,512$.
It writes the native two-mode rotation in coordinates $(x,y)$ with the
physical dark amplitude represented by $\beta y$, so the recurrence is
$(ax-\beta^2y,x+ay)$. It checks the energy $x^2+\beta^2 y^2=1$ over
6,132 updates, first read equality and the second read gap. It is an
independent scalar control, not a proof of the ambient operator.

## Primary sources

Béla Sz.-Nagy, [*Sur les contractions de l’espace de Hilbert*](https://real.mtak.hu/212287/1/math_015_087-092.pdf),
Acta Sci. Math. (Szeged) 15, 87–92, cited as 1953. The classical dilation
theorem (p. 88, Théorème I) concerns existence of a unitary realization
of contraction powers, not the necessity of a particular coupling in a
specified dynamical system. No classical dilation theorem is imported
in this native proof.

## Implementation and build evidence

Run `bash replay.txt <scratch-candidate-directory> <source-checkout>`.
The script pins the source commit and runs the registered
`lake build +Phase3_0212.CL104Outlet` (1,104 jobs), isolated elaboration
of `Necessity.lean` and complete endpoint axiom checks via `Check.lean`.
`build.log`, `dependencies.log` and `axioms.log` record results. No
full production build or independent review is claimed.

## Result and remaining obligations

Resolved as a scoped obstruction: the actual repeated foil word neither
creates the outlet behavior nor forces a reservoir orthogonal to its
plane. This does not exclude other primitive words realizing the outlet
under additional geometry. The already registered primitive-generability
follow-up `CR-claude-19b74b6385ad4abd9a8eab8a10bd40df` is separate;
no duplicate is opened. Neither an autonomous event selector nor a
physical time or dissipation law is obtained.

## Integration and paper placement

Pending independent review, place downstream of CL-104's integrated
native modules. Paper E can contrast the equal first regional read with
the different subsequent return as a boundary on identifying a
dilation with its generating dynamics. No production source changed.
