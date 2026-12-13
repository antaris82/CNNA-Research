module

public import TreeAnalysis.LiftingPrinciples
public import LocalStar.CompCompleteness
public import LocalStar.EnergySpace

@[expose] public section

/-!
# Task 07 — §4. The selection obstruction contains the Foundation's scalar obstruction

The Foundation proves (`TreeR.complete_iff_cauchyApprox`) that unrestricted sequential completeness
of the scalar completion `TreeRStar = TreeR QStar` (`TreeR.UnrestrictedCompleteness QStar`) is
equivalent to the approximation principle `TreeR.CauchyApprox QStar`, and leaves both **unproved**.

This module shows that the present problem is at least as strong:

* `lineC v : TreeRStar → Comp Q` — the continuous scalar line `t ↦ t·v` through a finitely
  supported `v` (well defined on classes, explicit modulus `k ↦ mod (archBound Q(v) + k)`);
* `evalC_lineC` — if `v(x₀) = 1`, point evaluation at `x₀` inverts the line;
* `evalC_close` — explicit continuity of point evaluation for the completed squared distance;
* `scalarApprox_of_compApprox` — **for every form `Q` that controls point values (`EvalBound`) and
  every `v` with `v(x₀) = 1`, `CompCauchyApprox Q` implies `TreeR.CauchyApprox QStar`;**
* `scalarComplete_of_compComplete` — hence `CompComplete Q → TreeR.UnrestrictedCompleteness QStar`.

So an unconditional proof of `CompComplete Q` for any such `Q` (in particular the `ℓ²` form, the
form norm, and the energy for `b ≥ 2`, see `FormClosedness`) would also prove the scalar
completeness the Foundation leaves open.  This is a formal reduction, not an independence proof.
-/

open CSR CRing TField TOField FinSum ListOps TreeR
open TreeN (PathLT PathLE succ maxN)

namespace LocalStar

namespace Energy

variable {b : TreeN}

/-! ## Rational estimates -/

theorem sq_le_sq_of_abs_le {t e : QStar} (h : abs t ≤ e) : t * t ≤ e * e := by
  have e1 : t * t = abs t * abs t := by
    rw [← abs_mul, abs_of_nonneg (nonneg_of_zero_le (mul_self_nonneg t))]
  rw [e1]
  exact mul_le_mul (abs_nonneg t) h (abs_nonneg t) h

/-- `2^r · 2^{−(r+k)} · 2^{−(r+k)} ≤ 2^{−k} · 2^{−k}`. -/
theorem twoPow_epsq_le (r k : TreeN) :
    natCast (K := QStar) (twoPow r) * (eps (r + k) * eps (r + k)) ≤ eps k * eps k := by
  have e : natCast (K := QStar) (twoPow r) * (eps (r + k) * eps (r + k)) =
      (natCast (twoPow r) * eps r) * (eps k * eps (r + k)) := by
    rw [eps_add r k, mul_assoc (natCast (twoPow r)) (eps r), mul_assoc (eps r) (eps k)]
  rw [e, natCast_twoPow_mul_eps, one_mul]
  exact mul_le_mul_of_nonneg_left (eps_nonneg k) (eps_le_eps (TreeN.le_add_left k r))

theorem two_close_abs {x y e : QStar} (h1 : x ≤ y + e + e) (h2 : y ≤ x + e + e) :
    abs (x + -y) ≤ e + e := by
  apply abs_le_of
  · have h3 : y ≤ (e + e) + x := by rw [add_comm (e + e), ← add_assoc]; exact h2
    have h := neg_le_neg (sub_le_of_le_add h3)
    rw [neg_sub'] at h
    exact h
  · have h3 : x ≤ (e + e) + y := by rw [add_comm (e + e), ← add_assoc]; exact h1
    exact sub_le_of_le_add h3

/-! ## The scalar line through a finitely supported potential -/

section Line

variable {Q : PosForm b} (v : FinPot b)

/-- Dyadic exponent bounding `Q(v)`. -/
def lineExp (Q : PosForm b) (v : FinPot b) : TreeN := archBound (Q.sq v)

theorem smul_sub_eqv (a a' : QStar) :
    FinPot.Eqv ((v.smul a).sub (v.smul a')) (v.smul (a + -a')) := fun x => by
  show a * v.fn x + -(a' * v.fn x) = (a + -a') * v.fn x
  rw [right_distrib, neg_mul]

theorem line_small {a a' : QStar} {k : TreeN} (h : abs (a + -a') ≤ eps (lineExp Q v + k)) :
    Q.sq ((v.smul a).sub (v.smul a')) ≤ eps k * eps k := by
  rw [Q.sq_congr (smul_sub_eqv v a a'), Q.sq_smul, ← mul_assoc]
  have hv : Q.sq v ≤ natCast (twoPow (lineExp Q v)) :=
    le_trans (le_archBound _) (natCast_le (TreeN.le_of_lt (lt_twoPow _)))
  refine le_trans (mul_le_mul_of_nonneg_right (Q.sq_nonneg v) (sq_le_sq_of_abs_le h)) ?_
  refine le_trans (mul_le_mul_of_nonneg_left (mul_self_nonneg _) hv) ?_
  rw [mul_comm]
  exact twoPow_epsq_le _ _

/-- Modulated Cauchy data of the line `n ↦ c_n · v`. -/
def lineMC (Q : PosForm b) (v : FinPot b) (c : CSeq QStar) : MC Q :=
  ⟨fun n => v.smul (c.seq n), fun k => c.mod (lineExp Q v + k),
    fun k i j hi hj => line_small (k := k) v (c.isMod _ i j hi hj)⟩

theorem lineMC_resp {c d : CSeq QStar} (h : SeqEquiv c.seq d.seq) :
    MRel Q (lineMC Q v c) (lineMC Q v d) := fun k => by
  obtain ⟨N, hN⟩ := h (lineExp Q v + k)
  exact ⟨N, fun n hn => line_small v (hN n hn)⟩

/-- **The scalar line** `TreeRStar → Comp Q`, `t ↦ t·v`. -/
def lineC (Q : PosForm b) (v : FinPot b) : TreeRStar → Comp Q :=
  Quot.lift (fun c => cls (lineMC Q v c)) (fun _ _ h => Quotient.sound (lineMC_resp v h))

theorem lineC_mkR (c : CSeq QStar) : lineC Q v (mkR c) = cls (lineMC Q v c) := rfl

/-- **The line is Lipschitz**: real closeness `2^{−(p+k+1)}` gives squared distance `≤ 2^{−2k}`. -/
theorem lineC_close {z w : TreeRStar} {k : TreeN} (h : RClose z w (eps (succ (lineExp Q v + k)))) :
    cdist2 (lineC Q v z) (lineC Q v w) ≤ ofQ (eps k * eps k) := by
  revert h
  induction z using ind_mkR with | h c => ?_
  induction w using ind_mkR with | h d => ?_
  intro h
  obtain ⟨N1, hN1⟩ := close_of_le h.1 (succ (lineExp Q v + k))
  obtain ⟨N2, hN2⟩ := close_of_le h.2 (succ (lineExp Q v + k))
  refine mkR_le_ofQ (maxN N1 N2) fun n hn => ?_
  show Q.sq ((v.smul (c.seq n)).sub (v.smul (d.seq n))) ≤ _
  refine line_small v ?_
  have h3 := two_close_abs (hN1 n (TreeN.le_of_maxN_le_left hn)) (hN2 n (TreeN.le_of_maxN_le_right hn))
  rw [eps_succ_add] at h3
  exact h3

/-- Real Cauchy sequences with modulus are mapped to quotient-class Cauchy sequences. -/
theorem lineC_cauchy {f : TreeN → TreeRStar} {ν : TreeN → TreeN} (hc : RCauchyMod f ν) :
    CompCauchyMod Q (fun i => lineC Q v (f i)) (fun k => ν (succ (lineExp Q v + k))) :=
  fun _ _ _ hi hj => lineC_close v (rcauchyMod_close hc hi hj)

end Line

/-! ## Continuity of point evaluation -/

section Eval

variable {Q : PosForm b} {r : TreeN}

theorem epsq_succ_double (m : TreeN) :
    eps (K := QStar) (succ m) * eps (succ m) + eps (succ m) * eps (succ m) ≤ eps m * eps m := by
  have h := two_epsq_le m
  unfold epsq at h
  rw [two_mul'] at h
  refine le_trans ?_ h
  have h0 : (𝟘 : QStar) ≤ eps (succ m) * eps (succ m) + eps (succ m) * eps (succ m) :=
    le_trans (le_of_eq (add_zero 𝟘).symm) (add_le_add (mul_self_nonneg _) (mul_self_nonneg _))
  have h1 := add_le_add_left (eps (K := QStar) (succ m) * eps (succ m) + eps (succ m) * eps (succ m)) h0
  rw [add_zero] at h1
  exact h1

theorem evalC_le (hE : Q.EvalBound r) {z w : Comp Q} {k : TreeN}
    (h : cdist2 z w ≤ ofQ (eps (succ (r + k)) * eps (succ (r + k)))) (x : Word (Child b)) :
    evalC hE z x ≤ evalC hE w x + ofQ (eps k) := by
  revert h
  induction z using Quotient.ind
  induction w using Quotient.ind
  rename_i Z W
  intro h
  obtain ⟨N, hN⟩ := eventually_le_of_mkR_le h (succ (r + k) + succ (r + k))
  show RNonneg (mkR (evalCSeq hE W x) + ofQ (eps k) + -mkR (evalCSeq hE Z x))
  refine rnonneg_mk (c := addSeq (addSeq (evalCSeq hE W x) (constSeq (eps k))) (negSeq (evalCSeq hE Z x)))
    (seqNonneg_of_eventually_nonneg N fun n hn => ?_)
  show 𝟘 ≤ (W.seq n).fn x + eps k + -(Z.seq n).fn x
  apply sub_nonneg_of_le
  rw [add_comm ((W.seq n).fn x)]
  refine lower_of_abs (eval_small (u := (Z.seq n).sub (W.seq n)) hE ?_ x)
  have h2 : Q.sq ((Z.seq n).sub (W.seq n)) ≤ _ := hN n hn
  rw [eps_add] at h2
  exact le_trans h2 (epsq_succ_double _)

/-- **Explicit continuity of point evaluation**: squared distance `≤ 2^{−2(r+k+1)}` gives
closeness `2^{−k}` of the evaluations. -/
theorem evalC_close (hE : Q.EvalBound r) {z w : Comp Q} {k : TreeN}
    (h : cdist2 z w ≤ ofQ (eps (succ (r + k)) * eps (succ (r + k)))) (x : Word (Child b)) :
    RClose (evalC hE z x) (evalC hE w x) (eps k) := by
  refine ⟨evalC_le hE h x, evalC_le hE ?_ x⟩
  rw [cdist2_comm]
  exact h

/-- Evaluation at `x₀` inverts the line through `v` when `v(x₀) = 1`. -/
theorem evalC_lineC (hE : Q.EvalBound r) (v : FinPot b) {x0 : Word (Child b)} (hv : v.fn x0 = 𝟙)
    (z : TreeRStar) : evalC hE (lineC Q v z) x0 = z := by
  induction z using ind_mkR with | h c => ?_
  refine mkR_sound (seqEquiv_of_eq fun n => ?_)
  show c.seq n * v.fn x0 = c.seq n
  rw [hv, mul_one]

end Eval

/-! ## The reduction -/

section Reduction

variable {Q : PosForm b} {r : TreeN}

/-- **Sequence-level approximation in `Comp Q` yields the Foundation's scalar approximation
principle**, whenever `Q` controls point values and some `v` has `v(x₀) = 1`. -/
theorem scalarApprox_of_compApprox (hE : Q.EvalBound r) (v : FinPot b) {x0 : Word (Child b)}
    (hv : v.fn x0 = 𝟙) (h : CompCauchyApprox Q) : TreeR.CauchyApprox QStar := by
  intro f ν hc
  obtain ⟨u, M, hu⟩ := h _ _ (lineC_cauchy (Q := Q) v hc)
  refine ⟨fun i => (u i).fn x0, fun k => M (succ (r + k)), fun k i hi => ?_⟩
  have h1 := evalC_close hE (hu _ i hi) x0
  rw [evalC_lineC hE v hv, evalC_embed] at h1
  exact h1

/-- **Unrestricted completeness of `Comp Q` implies unrestricted completeness of the scalar field
`TreeRStar`** (the statement left open in the Foundation). -/
theorem scalarComplete_of_compComplete (hE : Q.EvalBound r) (v : FinPot b) {x0 : Word (Child b)}
    (hv : v.fn x0 = 𝟙) (h : CompComplete Q) : TreeR.UnrestrictedCompleteness QStar :=
  TreeR.complete_of_cauchyApprox (scalarApprox_of_compApprox hE v hv (approx_of_complete h))

end Reduction

end Energy

end LocalStar
end
