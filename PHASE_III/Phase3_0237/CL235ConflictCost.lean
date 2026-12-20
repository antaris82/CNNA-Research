import Phase3_0230.CL228ContrastMemory

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.ConflictCost
open MeanResponse JoinedMean SharedTicks JoinedStar

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "I" => Child (r248Arity o)

variable (p : N) (i : I)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "R" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair p
local notation "A" => omegaHaarCompletion_add p
local notation "D" => omegaHaarCompletion_difference p
local notation "G" => omegaHaarCompletion_neg p
local notation "Z" => omegaHaarCompletion_zero p
local notation "E" => omegaHaarCompletion_energy p
local notation "T" => first p
local notation "S" => second p i
local notation "K" => keep p i
local notation "C" => ContrastMemory.C p i
local notation "P" => D1 p i
local notation "r" => (ofQ omegaHalfQ)

def loss (a b w : H) := r * (E (D w a) + E (D w b))

def F (x : H) := E (C x)

def shared (x : H) := E (P (C x))

theorem same_offset (a b w : H) :
    D (D w b) (D w a) = D a b := by
  apply omegaHaarCompletion_pair_ext p
  intro u
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
      omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
      neg_add,neg_neg,add_add_add_comm,add_neg_cancel,zero_add,add_comm]

theorem mean_offset (a b w : H) :
    mean p (D w b) (D w a) = D w (mean p a b) := by
  apply omegaHaarCompletion_pair_ext p
  intro u
  unfold mean weighted
  simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
      omegaHaarCompletion_pair_difference_right,left_distrib,mul_neg,neg_add]
  rw [add_add_add_comm,← right_distrib,half_sum,one_mul,add_comm (-(r * B u b))]

theorem gap (a b w : H) :
    loss p a b w = E (D w (mean p a b)) + E (contrast p a b) := by
  have hh := symmetric_budget p (D w b) (D w a)
  rw [mean_offset,contrast,same_offset,add_comm (E (D w b))] at hh
  exact hh.symm

theorem attained (a b : H) : loss p a b (mean p a b) = E (contrast p a b) := by
  rw [gap,(omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl,
      ← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_zero_left,zero_add]

theorem lower (a b w : H) : E (contrast p a b) ≤ loss p a b w := by
  have h := TreeR.add_le_add (omegaHaarCompletion_energy_nonneg p (D w (mean p a b)))
    (TreeR.le_refl (E (contrast p a b)))
  rw [zero_add] at h
  rw [gap]
  exact h

theorem equality (a b w : H) : loss p a b w = E (contrast p a b) ↔ w = mean p a b := by
  constructor
  · intro h
    rw [gap] at h
    have hh : E (D w (mean p a b)) = 𝟘 := add_right_cancel (h.trans (zero_add _).symm)
    rw [← omegaHaarCompletion_pair_self] at hh
    exact (omegaHaarCompletion_difference_zero_iff p _ _).mp
      ((omegaHaarCompletion_pair_definite p _).mp hh)
  · rintro rfl
    exact attained p a b

theorem full_gap (x w : H) : loss p (T x) (S x) w = E (D w (K x)) + F p i x :=
  gap p (T x) (S x) w

theorem full_minimum (x w : H) : F p i x ≤ loss p (T x) (S x) w ∧
    (loss p (T x) (S x) w = F p i x ↔ w = K x) :=
  ⟨lower p _ _ w, equality p _ _ w⟩

theorem zero_iff (x : H) : F p i x = 𝟘 ↔ T x = S x := by
  rw [F,← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_definite,
      ContrastMemory.C_kernel,agrees]

theorem stable_unit : E (z p i) = 𝟙 ∧ F p i (z p i) = 𝟘 := by
  rw [← omegaHaarCompletion_pair_self,z_unit,zero_iff,agrees]
  exact ⟨rfl,z_first p i,z_second p i⟩

theorem frustrated_unit : E (y p i) = 𝟙 ∧ F p i (y p i) = 𝟙 := by
  have hh := ContrastMemory.split_energy p i (y p i)
  rw [erased,← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_zero_left,zero_add,
      ← omegaHaarCompletion_pair_self p (y p i),y_unit] at hh
  exact ⟨(omegaHaarCompletion_pair_self p _).symm.trans (y_unit p i),hh⟩

theorem mean_read (x : H) : P (K x) = mean p (P (T x)) (P x) := by
  change P (mean p (T x) (S x)) = _
  unfold mean weighted D1
  rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
      omegaHaarCompletion_reminimize_scale]
  rw [show omegaHaarCompletion_reminimize p (r249Base (v p i) TreeN.one) (S x) = P x
      from second_static p i x]
  rfl

theorem contrast_read (x : H) : P (C x) = contrast p (P (T x)) (P x) := by
  unfold ContrastMemory.C contrast D1
  rw [omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_reminimize_difference]
  rw [show omegaHaarCompletion_reminimize p (r249Base (v p i) TreeN.one) (S x) = P x
      from second_static p i x]
  rfl

theorem shared_gap (x w : H) :
    loss p (P (T x)) (P x) w = E (D w (P (K x))) + shared p i x := by
  rw [mean_read,shared,contrast_read,gap]

theorem shared_minimum (x w : H) : shared p i x ≤ loss p (P (T x)) (P x) w ∧
    (loss p (P (T x)) (P x) w = shared p i x ↔ w = P (K x)) := by
  rw [mean_read,shared,contrast_read]
  exact ⟨lower p _ _ w,equality p _ _ w⟩

theorem shared_when (x : H) (h : P x = x) (g : P (T x) = T x) (j : S x = x) :
    shared p i x = F p i x := by
  rw [shared,contrast_read,F,ContrastMemory.C,h,g,j]

theorem shared_units : shared p i (y p i) = 𝟙 ∧ shared p i (z p i) = 𝟘 := by
  have hy : P (y p i) = y p i := d1_mode p i fresh
  have hz : P (z p i) = z p i := d1_mode p i old
  have ha : P (T (y p i)) = T (y p i) := by
    rw [first,y_first,D1,omegaHaarCompletion_reminimize_neg]
    exact congrArg G hy
  have hb : P (T (z p i)) = T (z p i) := by rw [first,z_first,hz]
  rw [shared_when p i _ hy ha (y_second p i),shared_when p i _ hz hb (z_second p i)]
  exact ⟨(frustrated_unit p i).2,(stable_unit p i).2⟩

theorem midpoint (a b : H) :
    E (D (mean p a b) a) = E (contrast p a b) ∧ E (D (mean p a b) b) = E (contrast p a b) := by
  have ha (u v : H) : D u (A u v) = G v := by
    apply omegaHaarCompletion_pair_ext p
    intro w
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
        neg_add,← add_assoc,add_neg_cancel,zero_add,omegaHaarCompletion_pair_neg_right]
  have hb (u v : H) : D u (D u v) = v := by
    apply omegaHaarCompletion_pair_ext p
    intro w
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
        neg_add,← add_assoc,add_neg_cancel,zero_add,neg_neg]
  have h := symmetric_recovery p a b
  have ha' := ha (mean p a b) (contrast p a b)
  have hb' := hb (mean p a b) (contrast p a b)
  rw [h.1] at ha'
  rw [h.2] at hb'
  rw [ha',hb',← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_neg_left,
      omegaHaarCompletion_pair_neg_right,neg_neg,omegaHaarCompletion_pair_self]
  exact ⟨rfl,rfl⟩

theorem ceiling (a b w : H) (q : R) (h : E (D w a) ≤ q) (g : E (D w b) ≤ q) :
    loss p a b w ≤ q := by
  have hp : (𝟘 : R) ≤ r := TreeR.ofQ_le_ofQ omegaHalfQ_nonneg
  have hk := TreeR.mul_le_mul_of_nonneg_left hp (TreeR.add_le_add h g)
  rw [left_distrib r q q,← right_distrib,half_sum,one_mul] at hk
  exact hk

def Fits (a b w : H) (q : R) := E (D w a) ≤ q ∧ E (D w b) ≤ q

theorem feasible (a b : H) (q : R) :
    (∃ w, Fits p a b w q) ↔ E (contrast p a b) ≤ q := by
  constructor
  · rintro ⟨w,h,g⟩
    exact TreeR.le_trans (lower p a b w) (ceiling p a b w q h g)
  · intro h
    obtain ⟨hl,hr⟩ := midpoint p a b
    exact ⟨mean p a b,hl.symm ▸ h,hr.symm ▸ h⟩

theorem unique_fit (a b w : H) :
    Fits p a b w (E (contrast p a b)) ↔ w = mean p a b := by
  constructor
  · rintro ⟨h,g⟩
    exact (equality p a b w).mp (TreeR.le_antisymm (ceiling p a b w _ h g) (lower p a b w))
  · rintro rfl
    obtain ⟨hl,hr⟩ := midpoint p a b
    exact ⟨by rw [hl]; exact TreeR.le_refl _,by rw [hr]; exact TreeR.le_refl _⟩

theorem minimax (x w : H) :
    Fits p (T x) (S x) w (F p i x) ↔ w = K x := unique_fit p _ _ _

theorem shared_minimax (x w : H) :
    Fits p (P (T x)) (P x) w (shared p i x) ↔ w = P (K x) := by
  rw [shared,contrast_read,mean_read,unique_fit]

end LocalStar.Rootless.ConflictCost
