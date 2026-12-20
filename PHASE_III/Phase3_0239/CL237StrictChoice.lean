import Phase3_0229.CL227ReverseRead
import Phase3_0230.CL228ContrastMemory

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.StrictChoice
open JoinedStar JoinedMean SharedTicks StarCompression StarResonance

local notation "o" => TreeN.zero
local notation "k" => TreeN.one
local notation "I" => Child (r248Arity o)
local notation "t" => omegaRealTwo
local notation "F" => TreeR QStar

variable (p : OmegaNode o) (i : I)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "B" => omegaHaarCompletion_pair p
local notation "D" => omegaHaarCompletion_difference p
local notation "A" => omegaHaarCompletion_add p
local notation "G" => omegaHaarCompletion_neg p
local notation "Z" => omegaHaarCompletion_zero p
local notation "E" => omegaHaarCompletion_energy p
local notation "L" => omegaHaarCompletion_scale p
local notation "M" => keep p i
local notation "U" => W0 p
local notation "V" => W1 p i
local notation "X" => ffMCSibV p o i
local notation "R" => Interleave.lost p i
local notation "Y" => y p i
local notation "Q" => ReverseRead.lost p i
local notation "c₀" => ReverseRead.witness p i
local notation "P" => E0 p
local notation "C" => ContrastMemory.C p i
local notation "a₀" => (-ofQ r242HalfQ)

theorem pos_of_test (u x : H) (h : 𝟘 < B u x) : 𝟘 < E x := by
  have ht := TreeR.lt_of_lt_of_le (TreeR.mul_pos h h) (r61C_haarPair_cauchySchwarz p u x)
  rw [omegaHaarCompletion_pair_self p x] at ht
  have ha := TreeR.apart_of_apart_mul_right (Or.inr ht)
  exact ha.elim (fun h' => (TreeR.not_lt_of_le (omegaHaarCompletion_energy_nonneg p x) h').elim) id

theorem upper_pos : 𝟘 < E (M (U R)) := by
  apply pos_of_test p (G (D1 p i X))
  have hs : B (D1 p i X) (M (U R)) = Interleave.out := by
    unfold D1
    rw [omegaHaarCompletion_reminimize_selfAdjoint]
    exact Interleave.recovered p i
  rw [omegaHaarCompletion_pair_neg_left,hs,Interleave.out,neg_neg]
  have ht := TreeR.ofQ_lt_ofQ r241C_two_pos
  rw [ofQ_zero,ofQ_add,ofQ_one] at ht
  have he := TreeR.ofQ_lt_ofQ (r249C_energy_pos o k (TreeN.zero_lt_succ _))
  have hu := TreeR.ofQ_lt_ofQ (TOField.lt_trans Interleave.signal_positive
    (TOField.lt_add_of_pos_right (x := Interleave.signal) Interleave.signal_positive))
  rw [ofQ_zero] at he hu
  exact TreeR.mul_pos ht (TreeR.mul_pos he hu)

theorem base_pos : 𝟘 < B Q c₀ := by
  have hp := shared_fixed p i _ (ReverseRead.picked p i)
  have hc : B X c₀ = ofQ (r248CEnergy o k) := by
    rw [← ff_ew_sibling_eta_eval]
    exact StarOverlap.cross_old p o k (TreeN.zero_le _) i old (TreeN.zero_lt_succ _)
  have hs : B (D1 p i X) c₀ = B X (D1 p i c₀) :=
    omegaHaarCompletion_reminimize_selfAdjoint p _ _ _
  have hx : B (P X) c₀ = B X (P c₀) := star_pair p o k _ _
  unfold ReverseRead.lost
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_scale_left,
    hs,ReverseRead.picked,hx,hp,omegaRealTwo_mul_eq_add,add_assoc,add_neg_cancel,add_zero,hc]
  have hi := TreeR.ofQ_lt_ofQ (r249C_energy_pos o k (TreeN.zero_lt_succ _))
  rw [ofQ_zero] at hi
  exact hi

theorem quarter_lt : ofQ r242QuarterQ < (𝟙 : F) := by
  have hh : r242HalfQ < (𝟙 : QStar) := by
    have h := TOField.lt_add_of_pos_right (x := r242HalfQ) (eps_pos (K := QStar) k)
    change r242HalfQ < r242HalfQ + r242HalfQ at h
    rw [r242_half_twice] at h
    exact h
  have h := TOField.mul_lt_mul_of_pos_left (eps_pos (K := QStar) k) hh
  change r242HalfQ*r242HalfQ < r242HalfQ*𝟙 at h
  rw [r242_half_sq,mul_one] at h
  rw [← ofQ_one]
  exact TreeR.ofQ_lt_ofQ (TOField.lt_trans h hh)

theorem upper_pair (x z : H) : B (U x) (U z) = B x z := StarPeriod.turn_pair p o k x z

theorem lower_pair (x z : H) : B (V x) (V z) = B x z := by
  unfold W1
  rw [r252_rebase_pair,StarPeriod.turn_pair,r252_rebase_pair]

theorem off_test : 𝟘 < B (D (V c₀) (P (V c₀))) (V Q) := by
  rw [omegaHaarCompletion_pair_comm,omegaHaarCompletion_pair_difference_right,lower_pair,
    ReverseRead.column,omegaHaarCompletion_pair_scale_right,ReverseRead.reverse,← mul_assoc,
    SimplexAngle.quarter_scalar]
  have hh := TreeR.mul_lt_mul_of_pos_left (base_pos p i) quarter_lt
  rw [mul_one,mul_comm] at hh
  have ht := TreeR.add_lt_add_right (-(ofQ r242QuarterQ * B Q c₀)) hh
  rw [add_neg_cancel] at ht
  exact ht

theorem outside_fixed (x : H) : first p (D x (P x)) = D x (P x) := by
  apply StarSupport.fixes_kernel p o k (TreeN.zero_lt_succ _) StarSampling.binary_triple (first_static p)
  apply omegaHaarCompletion_pair_ext p
  intro z
  unfold E0
  rw [← star_pair,omegaHaarCompletion_pair_difference_right,
    ← star_pair p o k (star p o k z) x,star_idem,add_neg_cancel,omegaHaarCompletion_pair_zero_right]

theorem lower_pos : 𝟘 < E (M (V Q)) := by
  let h := D (V c₀) (P (V c₀))
  apply pos_of_test p h
  have hs : second p i (V Q) = V Q := by
    change V (second p i Q) = _
    rw [ReverseRead.positive]
  unfold keep MeanProjection.M MeanResponse.mean MeanResponse.weighted
  rw [hs,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_scale_right,first_self,outside_fixed,← right_distrib,
    MeanResponse.half_sum,one_mul]
  exact off_test p i

theorem cost_order (x : H) (h : M (V x) = Z) (g : 𝟘 < E (M (U x))) :
    E (C (U x)) < E (C (V x)) := by
  have hu := ContrastMemory.split_energy p i (U x)
  have hv := ContrastMemory.split_energy p i (V x)
  rw [← omegaHaarCompletion_pair_self p (U x), upper_pair] at hu
  rw [← omegaHaarCompletion_pair_self p (V x),lower_pair,h,
    ← omegaHaarCompletion_pair_self p Z,omegaHaarCompletion_pair_zero_left,zero_add] at hv
  have hh := TreeR.add_lt_add_right (E (C (U x))) g
  rw [zero_add,hu,← hv] at hh
  exact hh

theorem cost_reverse (x : H) (h : M (U x) = Z) (g : 𝟘 < E (M (V x))) :
    E (C (V x)) < E (C (U x)) := by
  have hu := ContrastMemory.split_energy p i (V x)
  have hv := ContrastMemory.split_energy p i (U x)
  rw [← omegaHaarCompletion_pair_self p (V x), lower_pair] at hu
  rw [← omegaHaarCompletion_pair_self p (U x),upper_pair,h,
    ← omegaHaarCompletion_pair_self p Z,omegaHaarCompletion_pair_zero_left,zero_add] at hv
  have hh := TreeR.add_lt_add_right (E (C (V x))) g
  rw [zero_add,hu,← hv] at hh
  exact hh

theorem second_blind : M (V R) = Z := by
  rw [Interleave.flip,Interleave.erased_neg]

theorem first_blind : M (U Q) = Z := by
  have hh : U Q = G Q := by
    unfold W0
    rw [turn_on_child p o k _ (ReverseRead.on_shared p i)]
    apply omegaHaarCompletion_pair_ext p
    intro z
    have hu := ReverseRead.off_parent p i
    unfold D0 at hu
    rw [omegaHaarCompletion_pair_reflection_right,hu,omegaHaarCompletion_pair_zero_right,
      mul_zero,zero_add,omegaHaarCompletion_pair_neg_right]
  rw [hh,Interleave.keep_neg,ReverseRead.erased]
  apply omegaHaarCompletion_pair_ext p
  intro x
  rw [omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_zero_right,neg_zero]

theorem prefers_parent : E (C (U R)) < E (C (V R)) :=
  cost_order p i _ (second_blind p i) (upper_pos p i)

theorem prefers_child : E (C (V Q)) < E (C (U Q)) :=
  cost_reverse p i _ (first_blind p i) (lower_pos p i)

theorem blind_cost (x : H) (h : M x = Z) : E (C x) = E x := by
  have hh := ContrastMemory.split_energy p i x
  rw [h,← omegaHaarCompletion_pair_self p Z,omegaHaarCompletion_pair_zero_left,zero_add] at hh
  exact hh

theorem tie : E (C Y) = 𝟙 ∧ E (C (U Y)) = 𝟙 ∧ E (C (V Y)) = 𝟙 := by
  have hz : M (G Y) = Z := by
    rw [Interleave.keep_neg,JoinedMean.erased]
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_zero_right,neg_zero]
  have hv : V Y = Y := second_stays p i fresh
  rw [hv,y_flips,blind_cost p i _ (JoinedMean.erased p i),blind_cost p i _ hz,
    ← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self,
    omegaHaarCompletion_pair_neg_left,omegaHaarCompletion_pair_neg_right,neg_neg,y_unit]
  exact ⟨rfl,rfl,rfl⟩
end LocalStar.Rootless.StrictChoice
