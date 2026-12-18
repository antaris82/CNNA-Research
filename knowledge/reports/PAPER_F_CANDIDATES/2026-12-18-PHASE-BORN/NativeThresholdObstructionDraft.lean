import NativeThresholdLawDraft

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit CNNA.PaperFEventWindow
open CNNA.PaperFHalfMiss CNNA.PaperFSibling CNNA.PaperFSiblingPositive
open CNNA.PaperFPhaseComparison CNNA.PaperFRotatingOutlet CNNA.PaperFCoupledRead
open CNNA.PaperFThresholdLaw CNNA.PaperFSharpThreshold
namespace CNNA.PaperFThresholdObstruction

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "M" => r173RotationMul
local notation "R" => nativeOutletSurvival
local notation "H" => c109Half
local notation "D" => momentDenominator
local notation "N" => OmegaNode TreeN.zero

def reachedSet (p : N) (b : TreeN) (x : C) : Bool → F → Prop :=
  fun side t => Reached (readout p b x side) t

theorem reachedSet_of_same_effect (p : N) (b : TreeN) (x y v : C)
    (hx : r173RotationUnit x) (hy : r173RotationUnit y)
    (hv : MomentSpec (R b) (siblingPhase b) v) (he : leftEffect x v = leftEffect y v) :
    reachedSet p b x = reachedSet p b y := by
  funext side t
  apply propext
  unfold reachedSet
  cases side
  · rw [(complementary_threshold_law p b x v hx hv t).1,
      (complementary_threshold_law p b y v hy hv t).1,he]
  · have h₁ := (complementary_threshold_law p b x v hx hv (𝟙 + -t)).2
    have h₂ := (complementary_threshold_law p b y v hy hv (𝟙 + -t)).2
    rw [neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add] at h₁ h₂
    rw [h₁,h₂,he]

theorem rotated_square (x : C) : csq (M quadrature x) = cneg (csq x) := by
  unfold csq
  rw [c106_mul_four]
  have hi : M quadrature quadrature = cneg r173RotationOne := by
    change ((𝟘 : F)*𝟘 + -(𝟙*𝟙), (𝟙 : F)*𝟘 + 𝟘*𝟙) = (-(𝟙 : F),-(𝟘 : F))
    rw [zero_mul,zero_add,one_mul,one_mul,zero_mul,zero_add,neg_zero]
  rw [hi,r173Rotation_mul_comm (cneg _),cmul_neg,r173Rotation_mul_one]

theorem denominator_imaginary_negative (b : TreeN) (z : C) (hx : 𝟘 < z.1) (hy : 𝟘 < z.2) :
    (D (R b) z).2 < 𝟘 := by
  have hh : 𝟘 < (csq z).2 :=
    c109_pos_add (TreeR.le_of_lt (TreeR.mul_pos hy hx)) (TreeR.mul_pos hx hy)
  have hp := TreeR.mul_pos (native_outlet_survival_interval b).1 hh
  have hn := TreeR.add_lt_add_right (-(R b * (csq z).2)) hp
  rw [add_neg_cancel] at hn
  unfold momentDenominator
  rw [creal_scale]
  exact hn

theorem balanced_distinct_weights (b : TreeN) (z v : C)
    (hz : r173RotationUnit z) (hreal : 𝟘 < z.1) (him : 𝟘 < z.2) (hv : MomentSpec (R b) z v) :
    ∃ x : C, r173RotationUnit x ∧ r173RotationUnit (M quadrature x) ∧
       leftEffect x v = H ∧ leftEffect (M quadrature x) v = H ∧
       responseWeight x < H ∧ H < responseWeight (M quadrature x) := by
  obtain ⟨hp,hl,_⟩ := denominator_real_bound b z hz
  have hd := TreeR.lt_of_lt_of_le hp hl
  obtain ⟨k,hk,_,hu⟩ := positive_normalizer _ hd
  let q := M (creal k) (D (R b) z)
  have hq : 𝟘 < q.1 := by
    unfold q
    rw [creal_scale]
    exact TreeR.mul_pos hk hd
  obtain ⟨x,hx,hx2⟩ := half_angle_exists q hu hq
  have hi : (csq x).2 < 𝟘 := by
    have hh := TreeR.mul_lt_mul_of_pos_left hk (denominator_imaginary_negative b z hreal him)
    rw [mul_zero] at hh
    rw [hx2]
    unfold q
    rw [creal_scale]
    exact hh
  have he : M (csq x) v = creal (k * (𝟙 + -R b)) := by
    rw [hx2]
    unfold q
    rw [r173Rotation_mul_assoc,hv,← creal_mul]
  have him0 : (M (csq x) v).2 = 𝟘 := congrArg Prod.snd he
  have hy : (M (csq (M quadrature x)) v).2 = 𝟘 := by
    rw [rotated_square,r173Rotation_mul_comm (cneg _),cmul_neg,r173Rotation_mul_comm v]
    change -(M (csq x) v).2 = 𝟘
    rw [him0,neg_zero]
  refine ⟨x,hx,r173Rotation_mul_unit _ _ quadrature_unit hx,?_,?_,?_,?_⟩
  · rw [leftEffect,him0,add_zero,one_mul]
  · rw [leftEffect,hy,add_zero,one_mul]
  · have hh := TreeR.add_lt_add_right 𝟙 hi
    rw [zero_add,add_comm] at hh
    have hlt := TreeR.mul_lt_mul_of_pos_left c109_half_pos hh
    rw [mul_one,mul_comm] at hlt
    exact hlt
  · have hh := TreeR.add_lt_add_right 𝟙 (c109_neg_pos_of_neg hi)
    rw [zero_add,add_comm] at hh
    have hlt := TreeR.mul_lt_mul_of_pos_left c109_half_pos hh
    rw [mul_one,mul_comm] at hlt
    rw [(quadrature_weights x).1]
    exact hlt

theorem sibling_real_eventually_positive :
    ∃ B, ∀ b, TreeN.PathLE B b → 𝟘 < (siblingPhase b).1 :=
  eventual_strict _ _ _ TreeR.zero_lt_one siblingPhase_limit.1

theorem threshold_alias (p : N) (b : TreeN) (hreal : 𝟘 < (siblingPhase b).1)
    (v : C) (hv : MomentSpec (R b) (siblingPhase b) v) :
    ∃ x y : C, r173RotationUnit x ∧ r173RotationUnit y ∧
      leftEffect x v = H ∧ leftEffect y v = H ∧
      reachedSet p b x = reachedSet p b y ∧ responseWeight x < H ∧ H < responseWeight y := by
  obtain ⟨x,hx,hy,h₁,h₂,hl,hr⟩ :=
    balanced_distinct_weights b _ v (siblingPhase_unit b) hreal (siblingPhase_positive b) hv
  exact ⟨x,M quadrature x,hx,hy,h₁,h₂,reachedSet_of_same_effect p b _ _ v hx hy hv
    (h₁.trans h₂.symm),hl,hr⟩

theorem threshold_obstruction (p : N) (b : TreeN) (hreal : 𝟘 < (siblingPhase b).1)
    (v : C) (hv : MomentSpec (R b) (siblingPhase b) v) :
    (¬ ∃ f : F → F, ∀ x : C, r173RotationUnit x → f (leftEffect x v) = responseWeight x) ∧
    (¬ ∃ f : (Bool → F → Prop) → F, ∀ x : C, r173RotationUnit x →
      f (reachedSet p b x) = responseWeight x) := by
  obtain ⟨x,y,hx,hy,h₁,h₂,he,hl,hr⟩ := threshold_alias p b hreal v hv
  have hne := TreeR.ne_of_apart (Or.inl (TreeR.lt_trans hl hr))
  constructor
  · rintro ⟨f,hf⟩
    apply hne
    rw [← hf x hx,← hf y hy,h₁,h₂]
  · rintro ⟨f,hf⟩
    apply hne
    rw [← hf x hx,← hf y hy,he]

theorem eventual_threshold_obstruction :
    ∃ B, ∀ b, TreeN.PathLE B b → ∀ p : N,
      (∀ v, MomentSpec (R b) (siblingPhase b) v →
       ¬ ∃ f : F → F, ∀ x : C, r173RotationUnit x → f (leftEffect x v) = responseWeight x) ∧
      (¬ ∃ f : (Bool → F → Prop) → F, ∀ x : C, r173RotationUnit x →
        f (reachedSet p b x) = responseWeight x) := by
  obtain ⟨B,hB⟩ := sibling_real_eventually_positive
  refine ⟨B,?_⟩
  intro b hb p
  obtain ⟨hr,hr1⟩ := native_outlet_survival_interval b
  obtain ⟨v,hv⟩ := moment_exists _ _ (TreeR.le_of_lt hr) hr1 (siblingPhase_unit b)
  exact ⟨fun w hw => (threshold_obstruction p b (hB b hb) w hw).1,
    (threshold_obstruction p b (hB b hb) v hv).2⟩

#print axioms reachedSet_of_same_effect
#print axioms balanced_distinct_weights
#print axioms threshold_alias
#print axioms threshold_obstruction
#print axioms eventual_threshold_obstruction
end CNNA.PaperFThresholdObstruction
