module

public import LocalStar.WiredClosedForm
public import LocalStar.WiredRays

@[expose] public section

/-!
# Scope: what infinite objects are (and are not) constructed

**Constructed.**

* the infinite vertex carrier `Word (Child b)` (Foundation), rays and their prefixes;
* for each depth `n` the finite wired network, its unit experiment, the measured resistance
  `R_n`, the reduced fixed two-port matrix `Λ_n` (`n ≥ 1`);
* for `b ≥ 2`: the real numbers `lim R_n = ofQ (1/(b−1))`, `lim g_{n+1} = ofQ (b−1)` and the
  entrywise limit `Λ_∞^wired = (b−1)[[1,−1],[−1,1]]` **on the fixed two-port carrier `Port`**,
  each with explicit modulus `k ↦ k+1` and unique in the Foundation sense;
* (optional item) the pointwise infinite Kirchhoff operator `infLap` below, on the function space
  of *all* potentials `Word (Child b) → QStar`, defined from the finitely many neighbours of each
  addressed vertex.  Only its local formula and agreement with the finite networks are proved.

**Not constructed / not claimed.**  No DtN operator on the vertices of the infinite tree or on
its ray boundary; no `ℓ²` space, boundedness, self-adjointness, strong or norm convergence of
operators; no boundary measure; no metric on vertices and no metric completion (OPEN); no
identification of rays with completion points.  The fixed-port limit `Λ_∞^wired` is a 2×2 matrix,
not an operator on the infinite tree.

**Wired versus unshorted.**  `wiredR_le_one`: for `b ≥ 2` every wired resistance is `≤ 1`, while
the unshorted ray-prefix series resistance is `n` and unbounded (`path_resistance_unbounded`):
the two boundary conditions give genuinely different responses (`wired_ne_unshorted`).
-/

open CSR CRing TField TOField FinSum
open TreeN (PathLT PathLE succ)
open Word (depth)

namespace LocalStar.Wired

variable {b : TreeN}

/-! ## Wired versus unshorted -/

/-- For `b ≥ 2` all wired resistances are bounded by `R_∞ ≤ 1`. -/
theorem wiredR_le_one (hb : PathLT TreeN.one b) (n : TreeN) : wiredR b n ≤ 𝟙 :=
  le_trans (le_of_lt (wiredR_lt_Rinf hb n)) (Rinf_le_one hb)

/-- The wired and the unshorted experiments give different responses: for `b ≥ 2` there is a depth
at which the unshorted series resistance of every ray prefix exceeds every wired resistance. -/
theorem wired_ne_unshorted (hb : PathLT TreeN.one b) (r : RayFinite b) :
    ∃ n : TreeN, ∀ U : Word (Child b) → QStar, IsPathExperiment r n 𝟙 U →
      ∀ m : TreeN, wiredR b m < U Word.root := by
  obtain ⟨n, hn⟩ := ray_series_unbounded r 𝟙
  exact ⟨n, fun U hU m => lt_of_le_of_lt (wiredR_le_one hb m) (hn U hU)⟩

end LocalStar.Wired
end
