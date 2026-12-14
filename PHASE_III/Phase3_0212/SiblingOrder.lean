import Phase3_0212.SiblingDarkGram
-- CL-93 (claim 5f645412c86b41028a9129cc0377ecfb): accepted candidate SiblingOrder.lean, body verbatim (intra-candidate import renamed to the integrated module name).

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless
open PolyId

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
local notation "Z" => omegaHaarCompletion_zero
local notation "V" => ffMCSibV
local notation "C" => ffEWSiblingCompression
local notation "A" => ffMCSibCut
local notation "q" => r249Base
local notation "L" => ffGapAdjacent
local notation "g" k => ofQ (-inv (r249M k))

theorem ff_ew_sibling_gen_projected (p : N) (k : TreeN)
    (i : Child (r248Arity k)) (x : H p) :
    P p (q p k) (ffEWSiblingGen p k i x) =
      D p (Z p) (S p (B p (ffEWSiblingDark p k i) x) (V p k i)) := by
  rw [ff_ew_sibling_gen_rank_two, omegaHaarCompletion_reminimize_difference,
    omegaHaarCompletion_reminimize_scale, omegaHaarCompletion_reminimize_scale,
    ff_ew_sibling_generator_dark, r249_eval_fixed p k [] i, omegaHaarCompletion_scale_zeroVector]

theorem ff_ew_sibling_compression_product (p : N) (k : TreeN)
    (i j : Child (r248Arity k)) (h : i ≠ j) (x : H p) :
    C p k i (C p k j x) =
      S p ((ofQ (L k) * ofQ (L k) * (g k)) * B p (V p k j) x) (V p k i) := by
  let y := P p (A p k j) (P p (q p k) x)
  have hy : P p (q p k) y = C p k j x := rfl
  have he : P p (A p k i) y = Z p :=
    omegaHaarCompletion_reminimize_disjoint_zero p _ _ _ (ff_ew_sibling_actual_disjoint p k i j h)
  have hq := ff_ew_sibling_gen_projected p k i y
  have hl : P p (q p k) (ffEWSiblingGen p k i y) = D p (Z p) (C p k i (C p k j x)) := by
    unfold ffEWSiblingGen omegaHaarCompletion_commutator
    rw [omegaHaarCompletion_reminimize_difference, omegaHaarCompletion_reminimize_idem, he,
      omegaHaarCompletion_reminimize_zero, hy]
    change D p (Z p) (P p (q p k) (P p (A p k i) (C p k j x))) =
      D p (Z p) (C p k i (C p k j x))
    have hr : C p k i (C p k j x) = P p (q p k) (P p (A p k i) (C p k j x)) := by
      change P p (q p k) (P p (A p k i) (P p (q p k) (C p k j x))) = _
      rw [ff_ew_sibling_ancestral_compressed_fixed]
    rw [hr]
  have hc : B p (V p k i) y = B p (C p k j (V p k i)) x := by
    calc
      _ = B p (P p (q p k) (V p k i)) y :=
        congrArg (fun v => B p v y) (r249_eval_fixed p k [] i).symm
      _ = B p (V p k i) (C p k j x) :=
        omegaHaarCompletion_reminimize_selfAdjoint p _ _ _
      _ = _ := (omegaHaarAngle_selfAdjoint p _ _ _ _).symm
  have hs : B p (ffEWSiblingDark p k i) y =
      (ofQ (L k) * ofQ (L k) * (g k)) * B p (V p k j) x := by
    have hz : B p (P p (A p k i) (V p k i)) y = 𝟘 :=
      omegaHaarCompletion_reminimize_disjoint_pair_zero p _ _ _ _
        (ff_ew_sibling_actual_disjoint p k i j h)
    rw [ff_ew_sibling_dark_split, omegaHaarCompletion_pair_difference_left, hz, neg_zero, add_zero,
      ff_ew_sibling_compression_self, omegaHaarCompletion_pair_scale_left, hc,
      ff_ew_sibling_compression_cross p k j i (Ne.symm h), omegaHaarCompletion_pair_scale_left,
      ← ff_ew_sibling_cross_coefficient, ofQ_mul]
    rw [← mul_assoc, ← mul_assoc]
  rw [hl, hs] at hq
  apply omegaHaarCompletion_pair_ext p
  intro t
  have hp := congrArg (B p t) hq
  simp only [omegaHaarCompletion_pair_difference_right, omegaHaarCompletion_pair_zero_right, zero_add] at hp
  have hh := congrArg Neg.neg hp
  rwa [neg_neg, neg_neg] at hh

theorem ff_ew_sibling_order_read_difference (p : N) (k : TreeN)
    (i j : Child (r248Arity k)) (h : i ≠ j) :
    B p (V p k i) (D p (C p k i (C p k j (V p k j))) (C p k j (C p k i (V p k j)))) =
      (ofQ (L k) * ofQ (L k) * (g k)) * (𝟙 + -((g k) * (g k))) := by
  rw [omegaHaarCompletion_pair_difference_right, (ff_ew_sibling_order_reads p k i j h).1,
    (ff_ew_sibling_order_reads p k i j h).2, ← ff_ew_sibling_cross_coefficient, ofQ_mul]
  let a := PE.var TreeN.zero
  let b := PE.var TreeN.one
  have hcert : polyCheck (a*(a*b) + -(((a*b)*(a*b))*b))
    (((a*a)*b)*(PE.one + -(b*b))) = true := by decide +kernel
  exact polyCheck_sound (ρ := lookup [ofQ (L k), g k]) hcert

theorem ff_ew_sibling_order_scalar_ne_zero (k : TreeN) (hk : TreeN.PathLT TreeN.zero k) :
    (ofQ (L k) * ofQ (L k) * (g k)) * (𝟙 + -((g k) * (g k))) ≠ 𝟘 := by
  have hM : (𝟙 : QStar) < r249M k := by
    rw [← natCast_one]
    exact natCast_lt (TreeN.PathLT.succ_lt UnitChild.only UnitChild.only hk)
  have hMp : (𝟘 : QStar) < r249M k := lt_trans zero_lt_one hM
  have hPp : (𝟘 : QStar) < r249P k := natCast_pos (TreeN.zero_lt_succ _)
  have hlpos : (𝟘 : QStar) < L k := by
    rw [ff_foil_adjacent_native_lambda]
    exact mul_pos (mul_pos (inv_pos hPp) (inv_pos hPp)) (mul_pos hMp (inv_pos hPp))
  have hr : (𝟘 : QStar) < inv (r249M k) := inv_pos hMp
  have hr1 : inv (r249M k) < (𝟙 : QStar) := by
    have hh := mul_lt_mul_of_pos_left hr hM
    rw [mul_one, inv_mul_cancel' (LocalStar.ne_zero_of_pos hMp)] at hh
    exact hh
  have hsq : inv (r249M k) * inv (r249M k) < (𝟙 : QStar) := by
    have hh := mul_lt_mul_of_pos_left hr hr1
    rw [mul_one] at hh
    exact lt_trans hh hr1
  have hgsq : -inv (r249M k) * -inv (r249M k) < (𝟙 : QStar) := by
    rwa [neg_mul, mul_neg, neg_neg]
  have hc : (𝟘 : QStar) < 𝟙 + -(-inv (r249M k) * -inv (r249M k)) := by
    have hh := add_lt_add_right (-(-inv (r249M k) * -inv (r249M k))) hgsq
    rwa [add_neg_cancel] at hh
  have he : (ofQ (L k) * ofQ (L k) * (g k)) * (𝟙 + -((g k) * (g k))) =
      ofQ ((L k * L k * -inv (r249M k)) *
        (𝟙 + -(-inv (r249M k) * -inv (r249M k)))) := by
    simp only [ofQ_mul, ofQ_add, ofQ_one, ofQ_neg]
  rw [he]
  intro hz
  have hn := LocalStar.ne_zero_of_pos (mul_pos (mul_pos (mul_pos hlpos hlpos) hr) hc)
  apply hn
  have hq := ofQ_injective (hz.trans ofQ_zero.symm)
  rw [mul_neg, neg_mul] at hq
  have hh := congrArg Neg.neg hq
  rwa [neg_neg, neg_zero] at hh

theorem ff_ew_sibling_compression_not_commute (p : N) (k : TreeN) (hk : TreeN.PathLT TreeN.zero k)
    (i j : Child (r248Arity k)) (h : i ≠ j) :
    C p k i (C p k j (V p k j)) ≠ C p k j (C p k i (V p k j)) := by
  intro he
  have hh := ff_ew_sibling_order_read_difference p k i j h
  have hz : D p (C p k i (C p k j (V p k j))) (C p k j (C p k i (V p k j))) = Z p :=
    (omegaHaarCompletion_difference_zero_iff p _ _).mpr he
  rw [hz, omegaHaarCompletion_pair_zero_right] at hh
  exact ff_ew_sibling_order_scalar_ne_zero k hk hh.symm

theorem ff_ew_sibling_binary_visible_neg (p : N)
    (i j : Child (r248Arity TreeN.zero)) (h : i ≠ j) :
    V p TreeN.zero j = S p (-(𝟙 : F)) (V p TreeN.zero i) := by
  let e := V p TreeN.zero i
  let f := V p TreeN.zero j
  let v := S p (-(𝟙 : F)) e
  have he : B p e e = 𝟙 := r249_eval_unit p _ [] _
  have hf : B p f f = 𝟙 := r249_eval_unit p _ [] _
  have hg : B p e f = -(𝟙 : F) := by
    change B p (V p TreeN.zero i) (V p TreeN.zero j) = _
    rw [ff_ew_sibling_visible_gram p _ i j h,
      show r249M TreeN.zero = (𝟙 : QStar) from natCast_one, inv_one, ofQ_neg, ofQ_one]
  have hv : B p v v = 𝟙 := by
    change B p (S p (-(𝟙 : F)) e) (S p (-(𝟙 : F)) e) = _
    rw [omegaHaarCompletion_pair_scale_left, omegaHaarCompletion_pair_scale_right,
      he, mul_one, neg_mul, mul_neg, mul_one, neg_neg]
  have hvf : B p v f = 𝟙 := by
    change B p (S p (-(𝟙 : F)) e) f = _
    rw [omegaHaarCompletion_pair_scale_left, hg, neg_mul, mul_neg, mul_one, neg_neg]
  have hfv : B p f v = 𝟙 := (omegaHaarCompletion_pair_comm p _ _).trans hvf
  apply (omegaHaarCompletion_difference_zero_iff p f v).mp
  apply (omegaHaarCompletion_pair_definite p _).mp
  rw [omegaHaarCompletion_pair_difference_left, omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_difference_right, hf, hv, hvf, hfv, add_neg_cancel]

theorem ff_ew_sibling_binary_compression_commute (p : N)
    (i j : Child (r248Arity TreeN.zero)) (x : H p) :
    C p TreeN.zero i (C p TreeN.zero j x) = C p TreeN.zero j (C p TreeN.zero i x) := by
  by_cases h : i = j
  · subst j
    rfl
  · rw [ff_ew_sibling_compression_product p _ i j h,
        ff_ew_sibling_compression_product p _ j i (Ne.symm h),
        ff_ew_sibling_binary_visible_neg p i j h,
        omegaHaarCompletion_pair_scale_left, omegaHaarCompletion_scale_mul]
    rw [neg_mul (𝟙 : F), one_mul, mul_neg, mul_neg, mul_one]


end LocalStar.Rootless
