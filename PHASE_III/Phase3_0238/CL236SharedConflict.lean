import Phase3_0230.CL228ContrastMemory
import Phase3_0229.CL227Interleave

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.SharedConflict
open JoinedStar SharedTicks JoinedMean ContrastMemory

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "I" => Child (r248Arity o)

variable (p : N) (i : I)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair p
local notation "A" => omegaHaarCompletion_add p
local notation "D" => omegaHaarCompletion_difference p
local notation "G" => omegaHaarCompletion_neg p
local notation "Z" => omegaHaarCompletion_zero p
local notation "E" => omegaHaarCompletion_energy p
local notation "T" => first p
local notation "S" => second p i
local notation "M" => keep p i
local notation "U" => E0 p
local notation "P" => D1 p i

def loss (x w : H) := E (D (U w) (U (T x))) + E (D (P w) (P (S x)))
def gap (x : H) := P (C p i x)
def optimum (x : H) := D (T x) (gap p i x)

theorem upper_self (x y : H) : B (U x) y = B x (U y) :=
  StarCompression.star_pair p o TreeN.one x y

theorem lower_self (x y : H) : B (P x) y = B x (P y) :=
  omegaHaarCompletion_reminimize_selfAdjoint p _ x y

theorem lower_gap (x : H) : P (gap p i x) = gap p i x :=
  omegaHaarCompletion_reminimize_idem p _ _

theorem upper_gap (x : H) : U (gap p i x) = gap p i x :=
  shared_fixed p i _ (lower_gap p i x)

theorem upper_read (x : H) : U (optimum p i x) = D (U (T x)) (gap p i x) := by
  apply omegaHaarCompletion_pair_ext p
  intro u
  rw [optimum,← upper_self,omegaHaarCompletion_pair_difference_right,
     upper_self,upper_self,upper_gap,omegaHaarCompletion_pair_difference_right]

theorem lower_read (x : H) : P (optimum p i x) = P (M x) := by
  apply omegaHaarCompletion_pair_ext p
  intro u
  rw [optimum,← lower_self,omegaHaarCompletion_pair_difference_right,
    ← (outputs p i x).1,omegaHaarCompletion_pair_add_right,lower_self p i u (gap p i x),
    lower_gap,gap,← lower_self p i u (C p i x),add_assoc,add_neg_cancel,add_zero,lower_self]

theorem lower_target (x : H) : P (S x) = D (P (optimum p i x)) (gap p i x) := by
  rw [lower_read,← (outputs p i x).2]
  exact omegaHaarCompletion_reminimize_difference p _ _ _

theorem upper_error (x w : H) :
    D (U w) (U (T x)) = D (D (U w) (U (optimum p i x))) (gap p i x) := by
  apply omegaHaarCompletion_pair_ext p
  intro u
  rw [upper_read,omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
    neg_add,neg_neg,← add_assoc,add_assoc,add_neg_cancel,add_zero]

theorem lower_error (x w : H) :
    D (P w) (P (S x)) = A (D (P w) (P (optimum p i x))) (gap p i x) := by
  apply omegaHaarCompletion_pair_ext p
  intro u
  rw [lower_target,omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,
    neg_add,neg_neg,add_assoc]

theorem complete_square (a b c : H) (h : B a c = B b c) :
    E (D a c) + E (A b c) = (E c + E c) + (E a + E b) := by
  have ha : E (D a c) = (E a + E c) + -(B b c + B b c) := by
    rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_difference_left,
       omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
       omegaHaarCompletion_pair_comm p c a,omegaHaarCompletion_pair_self,
       omegaHaarCompletion_pair_self,h,neg_add,neg_add,neg_neg,add_comm (-(B b c)) (E c),
       add_add_add_comm]
  have hb : E (A b c) = (E b + E c) + (B b c + B b c) := by
    rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_add_left,
       omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
       omegaHaarCompletion_pair_comm p c b,omegaHaarCompletion_pair_self,
       omegaHaarCompletion_pair_self,add_comm (B b c) (E c),add_add_add_comm]
  rw [ha,hb,add_add_add_comm,neg_add_cancel,add_zero,add_add_add_comm,add_comm]

theorem excess (x w : H) :
    loss p i x w = (E (gap p i x) + E (gap p i x)) +
      (E (D (U w) (U (optimum p i x))) + E (D (P w) (P (optimum p i x)))) := by
  rw [loss,upper_error,lower_error]
  apply complete_square
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_left,
    upper_self,upper_self,lower_self,lower_self,upper_gap,lower_gap]

theorem en_zero : E Z = 𝟘 := by
  rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_zero_right]

theorem en_zero_iff (u : H) : E u = 𝟘 ↔ u = Z := by
  rw [← omegaHaarCompletion_pair_self]
  exact omegaHaarCompletion_pair_definite p _

theorem attained (x : H) :
    loss p i x (optimum p i x) = E (gap p i x) + E (gap p i x) := by
  rw [excess,(omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl,
    (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl,en_zero,zero_add,add_zero]

theorem minimal (x w : H) :
    loss p i x (optimum p i x) ≤ loss p i x w := by
  rw [attained,excess]
  have h := TreeR.add_le_add (TreeR.le_refl (E (gap p i x) + E (gap p i x)))
    (TreeR.add_le_add (omegaHaarCompletion_energy_nonneg p (D (U w) (U (optimum p i x))))
      (omegaHaarCompletion_energy_nonneg p (D (P w) (P (optimum p i x)))))
  rw [zero_add,add_zero] at h
  exact h

theorem minimizing_iff (x w : H) :
    loss p i x w = loss p i x (optimum p i x) ↔ U w = U (optimum p i x) := by
  rw [attained,excess]
  constructor
  · intro h
    have hz : E (D (U w) (U (optimum p i x))) + E (D (P w) (P (optimum p i x))) = 𝟘 :=
      add_left_cancel (h.trans (add_zero _).symm)
    have hle := TreeR.add_le_add (TreeR.le_refl (E (D (U w) (U (optimum p i x)))))
      (omegaHaarCompletion_energy_nonneg p (D (P w) (P (optimum p i x))))
    rw [add_zero,hz] at hle
    exact (omegaHaarCompletion_difference_zero_iff p _ _).mp
      ((en_zero_iff p _).mp (TreeR.le_antisymm hle (omegaHaarCompletion_energy_nonneg p _)))
  · intro he
    have hp : P w = P (optimum p i x) := by
      rw [← shared_read p i w,he,shared_read]
    rw [he,hp,(omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl,
      (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl,en_zero,zero_add,add_zero]

theorem shared_target (x w : H) (hw : loss p i x w = loss p i x (optimum p i x)) :
    P w = P (M x) := by
  rw [← shared_read p i w,(minimizing_iff p i x w).mp hw,shared_read,lower_read]

theorem unit_gap : E (gap p i (y p i)) = 𝟙 := by
  have hp : P (y p i) = y p i := d1_mode p i fresh
  have hg (a : H) : P (G a) = G (P a) := omegaHaarCompletion_reminimize_neg p _ _
  rw [gap,contrast_y,hg,hp,← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_neg_left,
    omegaHaarCompletion_pair_neg_right,neg_neg,y_unit]

theorem strict_gap : 𝟘 < loss p i (y p i) (optimum p i (y p i)) := by
  rw [attained,unit_gap]
  have hh := TreeR.add_lt_add_right (𝟙 : F) (TreeR.zero_lt_one (K := QStar))
  rw [zero_add] at hh
  exact TreeR.lt_trans TreeR.zero_lt_one hh

theorem packet_no_gap :
    loss p i (Interleave.lost p i) (optimum p i (Interleave.lost p i)) = 𝟘 := by
  have h := (outputs p i (Interleave.lost p i)).1
  rw [Interleave.erased,omegaHaarCompletion_zero_add,Interleave.fixed_first] at h
  rw [attained,gap,h,Interleave.hidden_shared,en_zero,zero_add]

theorem upper_neg (x : H) : U (G x) = G (U x) := by
  apply omegaHaarCompletion_pair_ext p
  intro u
  rw [← upper_self,omegaHaarCompletion_pair_neg_right,upper_self,omegaHaarCompletion_pair_neg_right]

theorem suppressed (j : I) (hji : j ≠ i) :
    P (y p j) = Z ∧ P (T (y p j)) = Z ∧ P (S (y p j)) = Z := by
  have hp : P (y p j) = Z := by
    have hu : D1 p j (y p j) = y p j := d1_mode p j fresh
    rw [← hu,sibling_d1 p j i (fun he => hji he.symm)]
  have hg (a : H) : P (G a) = G (P a) := omegaHaarCompletion_reminimize_neg p _ _
  have hn : G Z = Z := by
    apply omegaHaarCompletion_pair_ext p
    intro w
    rw [omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_zero_right,neg_zero]
  have ht : T (y p j) = G (y p j) := y_first p j
  rw [second_static,ht,hg,hp,hn]
  exact ⟨rfl,rfl,rfl⟩

theorem sibling_free (j : I) (hji : j ≠ i) :
    loss p i (y p j) (T (y p j)) = 𝟘 := by
  obtain ⟨_,ht,hs⟩ := suppressed p i j hji
  rw [loss,ht,hs,(omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl,
    (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl,en_zero,zero_add]

theorem upper_mean_y (j : I) : U (M (y p j)) = Z := by
  have ht : T (y p j) = G (y p j) := y_first p j
  apply omegaHaarCompletion_pair_ext p
  intro w
  rw [← upper_self]
  unfold keep MeanProjection.M MeanResponse.mean MeanResponse.weighted
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_scale_right,← left_distrib,upper_self,upper_self,
    shared_static,ht,upper_neg,omegaHaarCompletion_pair_neg_right,
    neg_add_cancel,mul_zero,omegaHaarCompletion_pair_zero_right]

theorem sibling_cost (j : I) (hji : j ≠ i) :
    loss p i (y p j) (M (y p j)) = 𝟙 := by
  have ht : T (y p j) = G (y p j) := y_first p j
  have hu : U (y p j) = y p j := e0_mode p j fresh
  have hp : P (M (y p j)) = Z := by
    rw [← shared_read p i,upper_mean_y]
    exact omegaHaarCompletion_reminimize_zero p _
  have hg : D Z (G (y p j)) = y p j := by
    apply omegaHaarCompletion_pair_ext p
    intro w
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_neg_right,
      omegaHaarCompletion_pair_zero_right,zero_add,neg_neg]
  rw [loss,hp,(suppressed p i j hji).2.2,upper_mean_y,ht,upper_neg,hu,hg,
    (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl,en_zero,add_zero,
    ← omegaHaarCompletion_pair_self,y_unit]

theorem sibling_strict (j : I) (hji : j ≠ i) :
    loss p i (y p j) (T (y p j)) < loss p i (y p j) (M (y p j)) := by
  rw [sibling_free p i j hji,sibling_cost p i j hji]
  exact TreeR.zero_lt_one

end LocalStar.Rootless.SharedConflict
