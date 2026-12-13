import Phase3_0101.AnglePersistence
import Phase3_0100.GlobalCommutant
import Rootless_Global.G598HaarHalfAnglePlane

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless
open Energy

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "S" => omegaHaarCompletion_scale
local notation "J" => omegaHaarCompletion_add
local notation "R" => omegaHaarCompletion_reflection
local notation "F" => TreeR.ofQ
local notation "q" => r249P

set_option maxRecDepth 8000
set_option maxHeartbeats 150000

def ffGapAdjacent (b : TreeN) : QStar :=
    r249Lambda b (TreeN.succ b) TreeN.one

private theorem ff_gap_q_pos (b : TreeN) : (𝟘 : QStar) < q b :=
    natCast_pos (TreeN.zero_lt_succ _)

private theorem ff_gap_q_ge_one (b : TreeN) : (𝟙 : QStar) ≤ q b := by
    change (𝟙 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b))
    rw [← natCast_one]
    exact natCast_le (TreeN.PathLE.succ_le _ _ (TreeN.zero_le _))

theorem ff_gap_adjacent_le_inv_square (b : TreeN) :
    ffGapAdjacent b ≤ inv (q b) * inv (q b) := by
    unfold ffGapAdjacent
    rw [p3cy_adjacent_lambda_exact]
    have hi := inv_pos (ff_gap_q_pos b)
    have hq : q b ≠ 𝟘 := ne_zero_of_pos (ff_gap_q_pos b)
    have hle : (natCast (TreeN.succ b) : QStar) ≤ q b :=
      natCast_le (TreeN.le_of_lt (TreeN.lt_succ_self _))
    have hmul := mul_le_mul_of_nonneg_right (le_of_lt hi) hle
    rw [mul_inv_cancel' hq] at hmul
    have hh := mul_le_mul_of_nonneg_left (le_of_lt (mul_pos hi hi)) hmul
    rwa [mul_one] at hh

theorem ff_gap_adjacent_le_inv (b : TreeN) : ffGapAdjacent b ≤ inv (q b) := by
    have hw := inv_le_inv zero_lt_one (ff_gap_q_ge_one b)
    rw [inv_one] at hw
    have h := mul_le_mul_of_nonneg_left (le_of_lt (inv_pos (ff_gap_q_pos b))) hw
    rw [mul_one] at h
    exact le_trans (ff_gap_adjacent_le_inv_square b) h

private theorem gap_inv_strict {a b : QStar} (ha : 𝟘 < a) (hab : a < b) : inv b < inv a := by
    apply lt_of_le_of_ne (inv_le_inv ha (le_of_lt hab))
    intro he
    have h := congrArg inv he
    rw [inv_inv' (ne_zero_of_pos (lt_trans ha hab)),inv_inv' (ne_zero_of_pos ha)] at h
    exact (ne_of_lt hab) h.symm

theorem ff_gap_adjacent_arbitrarily_small (δ : QStar) (hδ : 𝟘 < δ) :
    ∃ b : TreeN, 𝟘 < ffGapAdjacent b ∧ ffGapAdjacent b < δ := by
    let b := archBound (inv δ)
    have hq : inv δ < q b := by
      apply lt_of_le_of_lt (le_archBound (inv δ))
      exact natCast_lt (TreeN.lt_trans (TreeN.lt_succ_self b)
        (TreeN.lt_succ_self (TreeN.succ b)))
    have hh := gap_inv_strict (inv_pos hδ) hq
    rw [inv_inv' (ne_zero_of_pos hδ)] at hh
    let c : Child (r248Arity b) := Child.first (TreeN.zero_lt_succ _)
    exact ⟨b,(p3cy_adjacent_angle_strict b c).1,lt_of_le_of_lt (ff_gap_adjacent_le_inv b) hh⟩

theorem ff_gap_named_small_positive_mode (o : N) (δ : QStar) (hδ : 𝟘 < δ) :
    ∃ (b : TreeN) (c : Child (r248Arity b)),
      let x := r249Eta o b [c]
      let a := r249Base o b
      let d := r249Deep o b (TreeN.succ b) [c]
      B o x x = 𝟙 ∧ 𝟘 < B o x (P o a (P o d x)) ∧ B o x (P o a (P o d x)) < F δ := by
    obtain ⟨b,hpos,hsmall⟩ := ff_gap_adjacent_arbitrarily_small δ hδ
    let c : Child (r248Arity b) := Child.first (TreeN.zero_lt_succ _)
    refine ⟨b,c,?_⟩
    dsimp only
    have he := p3cy_adjacent_angle_unit o b c
    rw [← omegaHaarCompletion_pair_self] at he
    have hc := omegaHaarAngleMode_product o (r249Base o b) (r249Deep o b (TreeN.succ b) [c])
      (F (ffGapAdjacent b)) (r249Eta o b [c]) (p3cy_adjacent_angle_mode o b c)
    rw [hc,omegaHaarCompletion_pair_scale_right,he,mul_one]
    exact ⟨rfl,TreeR.ofQ_lt_ofQ hpos,TreeR.ofQ_lt_ofQ hsmall⟩

local notation "half" => F (eps (K := QStar) TreeN.one)

private theorem gap_projection_from_reflection (o : N) (a : OmegaHaarAnchorIndex) (x : H o) :
    S o half (J o (R o a x) x) = P o a x := by
    apply omegaHaarCompletion_pair_ext o
    intro w
    rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_add_right,
      omegaHaarCompletion_pair_reflection_right,add_assoc,neg_add_cancel,add_zero,
      ← mul_assoc,r165Half_two,one_mul]

theorem ff_gap_all_reflections_form_scalar (o : N) (K : H o → H o)
    (ka : ∀ x y, K (J o x y) = J o (K x) (K y))
    (ks : ∀ a x, K (S o a x) = S o a (K x))
    (hs : ∀ a x y, B o (R o a x) (K (R o a y)) = B o x (K y)) :
    ∃ c : TreeR QStar, ∀ x y, B o x (K y) = c * B o x y := by
    have hr (a : OmegaHaarAnchorIndex) (x : H o) : K (R o a x) = R o a (K x) := by
      apply omegaHaarCompletion_pair_ext o
      intro w
      have hh := hs a (R o a w) x
      rw [omegaHaarCompletion_reflection_involution,omegaHaarCompletion_reflection_selfAdjoint] at hh
      exact hh
    have hp : R181SectorCommutant o K := by
      intro a x
      calc
        _ = K (S o half (J o (R o a x) x)) :=
          congrArg K (gap_projection_from_reflection o a x).symm
        _ = S o half (J o (R o a (K x)) (K x)) := by rw [ks,ka,hr]
        _ = _ := gap_projection_from_reflection o a (K x)
    refine ⟨p3cxAnchorScalar o K ⟨o,TreeN.zero⟩,?_⟩
    intro x y
    have h := p3cx_global_real_commutant_scalar o K hp ka ks y
    rw [h,omegaHaarCompletion_pair_scale_right]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_gap_adjacent_le_inv_square
#print axioms LocalStar.Rootless.ff_gap_adjacent_le_inv
#print axioms LocalStar.Rootless.ff_gap_adjacent_arbitrarily_small
#print axioms LocalStar.Rootless.ff_gap_named_small_positive_mode
#print axioms LocalStar.Rootless.ff_gap_all_reflections_form_scalar
