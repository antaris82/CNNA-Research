import GroupOutlet
import Phase3_0190.GenesisFoilSelectionNoGo
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless LocalStar.SComplex
namespace CNNA.ClaudeCheck
open CNNA.GroupOutlet
local notation "R" => TreeR QStar
local notation "N" => OmegaNode TreeN.zero

theorem reads (s : Station) (a d : R) :
    read s a d false = a*a*(𝟙+𝟙) ∧ read s a d true = d*d*(𝟙+𝟙) :=
  ff_drp_forever_fixed_energy s.pin s.site s.binary s.drive a d s.age

theorem twoNe : (𝟙+𝟙 : R) ≠ 𝟘 := fun h =>
  TreeR.lt_irrefl _ (h ▸ doublePos (TreeR.zero_lt_one (K := QStar)))

theorem root {d : R} (h : d*d*(𝟙+𝟙) = 𝟘) : d = 𝟘 := by
  apply TreeR.eq_of_not_apart
  intro ha
  have hd := TreeR.ne_of_apart ha
  exact TreeR.mul_ne_zero' (TreeR.mul_ne_zero' hd hd) twoNe h

theorem halfPos {x : R} (h0 : 𝟘 ≤ x) (h : 𝟘 < (x+x)*(x+x)*(𝟙+𝟙)) : 𝟘 < x := by
  have a1 : TreeR.RApart (x+x) 𝟘 :=
    TreeR.apart_of_apart_mul_left (TreeR.apart_of_apart_mul_left (Or.inr h))
  have h2 : 𝟘 ≤ x+x := by
    have t := TreeR.add_le_add h0 h0
    rwa [zero_add] at t
  have hp : 𝟘 < x+x := by
    cases a1 with
    | inl l => exact False.elim (TreeR.not_lt_of_le h2 l)
    | inr r => exact r
  cases TreeR.lt_cotrans x hp with
  | inl r => exact r
  | inr l =>
    have t := TreeR.add_lt_add_right (-x) l
    rwa [add_neg_cancel,add_assoc,add_neg_cancel,add_zero] at t

theorem highOnly (s : Station) {z : R} (h : Only (signal s z) false) : 𝟘 < z := by
  have e := reads s (absR z + z) (absR z + -z)
  have hp : 𝟘 < read s (absR z + z) (absR z + -z) false := h.1
  have hz : read s (absR z + z) (absR z + -z) true = 𝟘 := h.2
  rw [e.1] at hp
  rw [e.2] at hz
  have hd := root hz
  have ha : absR z = z := by
    have t := congrArg (fun q => q + z) hd
    change (absR z + -z) + z = 𝟘 + z at t
    rwa [add_assoc,neg_add_cancel,add_zero,zero_add] at t
  have hn : 𝟘 ≤ z := by
    have t := absR_nonneg z
    rwa [ha] at t
  rw [ha] at hp
  exact halfPos hn hp

theorem lowOnly (s : Station) {z : R} (h : Only (signal s z) true) : 𝟘 < -z := by
  have e := reads s (absR z + z) (absR z + -z)
  have hp : 𝟘 < read s (absR z + z) (absR z + -z) true := h.1
  have hz : read s (absR z + z) (absR z + -z) false = 𝟘 := h.2
  rw [e.2] at hp
  rw [e.1] at hz
  have hd := root hz
  have ha : absR z = -z := by
    have t := congrArg (fun q => q + -z) hd
    change (absR z + z) + -z = 𝟘 + -z at t
    rwa [add_assoc,add_neg_cancel,add_zero,zero_add] at t
  have hn : 𝟘 ≤ -z := by
    have t := absR_nonneg z
    rwa [ha] at t
  rw [ha] at hp
  exact halfPos hn hp

theorem unDiff {x y : R} (h : 𝟘 < x + -y) : y < x := by
  have t := TreeR.add_lt_add_right y h
  rwa [zero_add,add_assoc,neg_add_cancel,add_zero] at t

/-- Group exclusivity says exactly that the one shared number lies strictly on one side of every reference. -/
theorem exclusiveIff {I : Type} (j : I) (s : I → Station) (q : R) :
    Exclusive s q ↔ (∀ k, (s k).refLevel < q) ∨ (∀ k, q < (s k).refLevel) := by
  constructor
  · rintro ⟨i,h,_⟩
    cases i with
    | false => exact Or.inl (fun k => unDiff (highOnly (s k) (h k)))
    | true =>
      refine Or.inr (fun k => ?_)
      have t := lowOnly (s k) (h k)
      rw [neg_add,neg_neg,add_comm] at t
      exact unDiff t
  · intro h
    cases h with
    | inl h => exact uniqueGroup j (i := false) (fun k => above (s k) (h k))
    | inr h => exact uniqueGroup j (i := true) (fun k => below (s k) (h k))

/-- Unequal local signals at equal zero references already give a mixed group. -/
theorem localSignalsMixed {I : Type} (s : I → Station) (q : I → R) (j k : I)
    (hj : (s j).refLevel = 𝟘) (hk : (s k).refLevel = 𝟘) (a : 𝟘 < q j) (b : q k < 𝟘) :
    ¬ ∃ i, ∀ m, Only (response (s m) (q m)) i := by
  rintro ⟨i,h⟩
  have u := above (s j) (q := q j) (by rw [hj]; exact a)
  have v := below (s k) (q := q k) (by rw [hk]; exact b)
  cases i with
  | false => exact incompatible (h k) v
  | true => exact incompatible u (h j)

/-- A constant family is allowed: the group may be one register counted repeatedly. -/
theorem copies {I : Type} (j : I) (s : Station) (q : R) (h : s.refLevel < q) :
    Exclusive (fun _ : I => s) q := (exclusiveIff j _ q).2 (Or.inl (fun _ => h))

theorem allSteps (p : N) (b n : TreeN) : 𝟘 < flux p b (TreeN.succ n) := by
  have h0 : 𝟘 ≤ flux p b n := by
    unfold flux
    dsimp only
    rw [omegaHaarCompletion_pair_self]
    exact omegaHaarCompletion_energy_nonneg p _
  have hb : 𝟘 < cl104Beta b * cl104Beta b := by
    rw [cl104_beta_sq_rational, ← ofQ_zero]
    exact TreeR.ofQ_lt_ofQ (cl104_beta_sq_pos b)
  have ha : 𝟘 ≤ cl104A b * cl104A b := by
    rw [cl104_a_rational, ← ofQ_mul, ← ofQ_zero]
    exact TreeR.ofQ_le_ofQ (mul_self_nonneg _)
  have e : flux p b (TreeN.succ n) =
      cl104Beta b * cl104Beta b + (cl104A b * cl104A b) * flux p b n := by
    rw [ledger,ledger,cl104_pow_succ,cl104_alg_solve (cl104A b * cl104A b) (cl104Beta b * cl104Beta b)
      ((add_comm _ _).trans (cl104_beta_sq b))]
    have hc : LocalStar.PolyId.polyCheck
        (LocalStar.PolyId.PE.one + -((.var TreeN.zero * .var (TreeN.succ TreeN.zero))*(.var TreeN.zero * .var (TreeN.succ TreeN.zero))))
        ((LocalStar.PolyId.PE.one + -(.var TreeN.zero * .var TreeN.zero)) +
          (.var TreeN.zero * .var TreeN.zero)*(LocalStar.PolyId.PE.one + -(.var (TreeN.succ TreeN.zero) * .var (TreeN.succ TreeN.zero)))) = true := by decide +kernel
    exact LocalStar.PolyId.polyCheck_sound (ρ := LocalStar.PolyId.lookup [cl104A b, cl104Pow (cl104A b) n]) hc
  have m := TreeR.add_le_add (TreeR.le_refl (cl104Beta b * cl104Beta b))
    ((TreeR.nonneg_iff _).2 (TreeR.rnonneg_mul ((TreeR.nonneg_iff _).1 ha) ((TreeR.nonneg_iff _).1 h0)))
  rw [add_zero] at m
  rw [e]
  exact TreeR.lt_of_lt_of_le hb m

/-- The driven statement holds after every positive number of outlet steps. -/
theorem drivenAll {I : Type} (j : I) (s : I → Station) (p : N) (b n : TreeN) (x y : R)
    (balanced : ∀ k, (s k).refLevel = 𝟘) (apart : y*y < x*x ∨ x*x < y*y) :
    Exclusive s (differenceRead p b (TreeN.succ n) x y) := by
  rw [exclusiveIff j]
  cases apart with
  | inl h =>
    refine Or.inl (fun k => ?_)
    rw [balanced k,contrast]
    exact TreeR.mul_pos (diffPos h) (allSteps p b n)
  | inr h =>
    refine Or.inr (fun k => ?_)
    rw [balanced k]
    apply unDiff
    rw [zero_add,contrast, ← neg_mul,neg_add,neg_neg,add_comm (-(x*x))]
    exact TreeR.mul_pos (diffPos h) (allSteps p b n)

/-- At zero steps nothing has been emitted and every balanced station is dark. -/
theorem noStep (p : N) (b : TreeN) (x y : R) : differenceRead p b TreeN.zero x y = 𝟘 := by
  rw [contrast,ledger,cl104_pow_zero,mul_one,add_neg_cancel,mul_zero]

/-- A decision between an exclusive group and equality for every signal is already strong enough to give LPO. -/
theorem tableNeedsLPO (s : Station) (hs : s.refLevel = 𝟘)
    (h : ∀ q : R, Exclusive (fun _ : Bool => s) q ∨ q = 𝟘) : TreeR.LPO := by
  apply TreeR.lpo_of_zeroOrApart (K := QStar)
  intro q
  cases h q with
  | inr z => exact Or.inl z
  | inl e =>
    apply Or.inr
    cases (exclusiveIff true _ q).1 e with
    | inl a => exact Or.inr (hs ▸ a true)
    | inr a => exact Or.inl (hs ▸ a true)

/-- Copying the full signal is not needed: positive station-specific shares keep one common label. -/
theorem sharesSuffice {I : Type} (s : I → Station) (c : I → R) (q : R)
    (balanced : ∀ k, (s k).refLevel = 𝟘) (hc : ∀ k, 𝟘 < c k) (h : 𝟘 < q ∨ 𝟘 < -q) :
    ∃ i, ∀ k, Only (response (s k) (c k * q)) i := by
  cases h with
  | inl h => exact ⟨false,fun k => above (s k) (by rw [balanced k]; exact TreeR.mul_pos (hc k) h)⟩
  | inr h =>
    refine ⟨true,fun k => below (s k) ?_⟩
    rw [balanced k]
    apply unDiff
    rw [zero_add, ← mul_neg]
    exact TreeR.mul_pos (hc k) h

end CNNA.ClaudeCheck
