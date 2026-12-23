# A finite interval protects radiation against an infinite future input

Theorems are in `CNNA.Radiative`. Build the seven modules in order with the same
Lean path as `LiveLedger`, `SingleWorld` and `Res17Neighbourhood`. All results concern the proposed
nonlinear `Radiative.step` on the completed Ω space. All input modes belong to
the initial state. No control signal is supplied during the evolution.

1. `Res17Prefix`. Equal initial reservoir amplitude, bank, return record, pilot
   and input samples 0 through h−1 imply equal core and equal energy in the h
   new output modes at h. Other coordinates may differ.
2. `Res17Shield`. Let J(y,m) sum the squared amplitudes in the m newest output
   modes and xₙ denote the actual state. For a reference pulse y and matching
   prefix, the exact identity is J(xₕ₊ⱼ,h+j) = J(xₕ₊ⱼ,j) + J(yₕ,h).
   If a pulse of amplitude t reaches a charged reservoir r with pilot u, write
   (a,b) = turn(ut)(r,0). For every dyadic ε there exists a finite h, chosen
   **before** the continuation, such that J(yₕ,h) ≥ b²+t²−ε. This follows
   from the proved isolated-pulse limit and positive summands. At ut=1, b=r.
   No truncated time series is substituted for the actual state.
3. `Res17Tail`. The construction adds the actual inlet projection Pₗz of an
   arbitrary completed state z to the delayed pulse. From index l on, all
   those inlet amplitudes reach the slot, in order, at steps j+1.
4. `Res17Clock`. This addition costs exactly E(Pₗz) above r²+u²+t² for
   l>d, where d is the pulse's inlet index. Each initial inlet occupation
   equals the squared live slot amplitude at j+1. A finite change of the
   prefix preserves divergence of the first index-weighted moment.
5. `Res17Infinite.infinite_discharge` (module and short theorem name).
   One z from `InfiniteBlocks.synthesis` works for every radiation tolerance.
   After choosing h, an arbitrarily small tail-energy budget can be met by
   choosing l sufficiently large. The same run has the permanent output
   bound, exact total-energy balance and unbounded inlet level sum. The
   weight in this moment is the native mode index. Divergence of the moment
   does not imply infinite ordinary energy or a calibration in seconds.
6. `Res17Sensitivity`. The two-output rotation gives an exact identity
   (Δbank′)²+(Δfresh′)² = (Δdrive after contact)²+(Δslot)² for any two
   states. In the extended run compared with the pulse alone, the left
   side at j+2 is at least |⟨Wⱼ,z⟩|² for every j≥l. Either coordinate
   may carry the difference. This is a lower bound on squared separation,
   not on the single fresh output intensity.

The loaded amplitude and pilot are prepared independently of the later
tail. Full transfer still uses the calibration ut=1. The proof protects a
past output band. It leaves open the unitary implementation of the
state-dependent contact. Any recharging is limited by the bound below.
It supplies no stochastic trigger law or binary click interpretation.

7. `Res17Retention` also imports `Res17Neighbourhood`. Write e=E(Pₗz).
   For the extended input x and every n, the stored charge, bank and
   return record (collectively S) satisfy
   S(xₙ)+J(xₙ,n) ≤ r²+t²+e. To prove this, remove the stationary loaded
   component when estimating the feed. Its contribution vanishes. The
   remaining input has zero initial slot, so the exact inlet budget charges
   it only once. The pilot u² is excluded. Combining the inequality with
   the protected output band yields S(xₕ₊ⱼ)+J(xₕ₊ⱼ,j) ≤ e+ε for **all** j.
   The same witness as in `infinite_discharge` gives this bound with
   e arbitrarily small in `infinite_retention`. Recharging from the later
   input remains possible within this budget.
