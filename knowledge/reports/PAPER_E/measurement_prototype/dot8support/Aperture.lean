import MaskError

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex ListOps CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.MirrorReadout CNNA.MirrorVisibility
namespace CNNA.Aperture

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "D" => r173RotationNorm
local notation "M" => r173RotationMul
local notation "I" => r173RotationInv
local notation "U" => r173RotationOne
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "R" => nativeOutletSurvival

def phaseRead {n : TreeN} (b : TreeN) (z q : C) (L : List (Slot n)) : F :=
    (M q (overlapRead b z L)).1

theorem unit_component (x : C) (hx : r173RotationUnit x) : -𝟙 ≤ x.1 ∧ x.1 ≤ 𝟙 := by
    change x.1*x.1+x.2*x.2 = 𝟙 at hx
    have h := TreeR.add_le_add_right (x.1*x.1) (c109_mul_self_nonneg x.2)
    rw [zero_add,add_comm (x.2*x.2),hx,← mul_one (𝟙 : F)] at h
    have h₀ : (𝟘 : F) ≤ 𝟙 := TreeR.le_of_lt TreeR.zero_lt_one
    have h₁ := r67C_le_of_sq_le x.1 𝟙 h₀ h
    have h₂ : (-x.1)*(-x.1) ≤ 𝟙*𝟙 := by rw [r67C_id7]; exact h
    have h₃ := TreeR.neg_le_neg (r67C_le_of_sq_le (-x.1) 𝟙 h₀ h₂)
    rw [neg_neg] at h₃
    exact ⟨h₃,h₁⟩

theorem weight_nonneg (b : TreeN) {n : TreeN} (j : Slot n) : 𝟘 ≤ weight b j := by
    rw [← magnitude_sq]
    exact c109_mul_self_nonneg _

theorem mass_nonneg (b : TreeN) {n : TreeN} (L : List (Slot n)) : 𝟘 ≤ totalMass b L :=
    sumRL_nonneg L (fun j _ => weight_nonneg b j)

theorem read_bound (b : TreeN) (z q : C) (hz : r173RotationUnit z) (hq : r173RotationUnit q)
        {n : TreeN} (L : List (Slot n)) :
        -totalMass b L ≤ phaseRead b z q L ∧ phaseRead b z q L ≤ totalMass b L := by
    unfold phaseRead overlapRead totalMass
    rw [← csum_mul_left]
    have h (j : Slot n) :
            -weight b j ≤ (M q (M (creal (weight b j)) (csq (outletPhase U z (index j))))).1 ∧
            (M q (M (creal (weight b j)) (csq (outletPhase U z (index j))))).1 ≤ weight b j := by
        let v := csq (outletPhase U z (index j))
        have hu := outlet_phase_unit U z r173Rotation_one_unit hz (index j)
        have hv : r173RotationUnit v := r173Rotation_mul_unit _ _ hu hu
        have h₀ := unit_component (M q v) (r173Rotation_mul_unit _ _ hq hv)
        have h₁ := TreeR.mul_le_mul_of_nonneg_left (weight_nonneg b j) h₀.1
        have h₂ := TreeR.mul_le_mul_of_nonneg_left (weight_nonneg b j) h₀.2
        rw [mul_neg,mul_one] at h₁
        rw [mul_one] at h₂
        have he : M q (M (creal (weight b j)) v) = M (creal (weight b j)) (M q v) := by
            rw [← r173Rotation_mul_assoc,r173Rotation_mul_comm q,r173Rotation_mul_assoc]
        change -weight b j ≤ (M q (M (creal (weight b j)) v)).1 ∧ _ ≤ weight b j
        rw [he,creal_scale]
        exact ⟨h₁,h₂⟩
    constructor
    · rw [← sumRL_neg]
      exact sumRL_le L (fun j _ => (h j).1)
    · exact sumRL_le L (fun j _ => (h j).2)

theorem mass_add (b : TreeN) {n : TreeN} (L K : List (Slot n)) :
        totalMass b (appL L K) = totalMass b L+totalMass b K := sumRL_appL _ L K

theorem read_add (b : TreeN) (z q : C) {n : TreeN} (L K : List (Slot n)) :
        phaseRead b z q (appL L K) = phaseRead b z q L+phaseRead b z q K := by
    unfold phaseRead overlapRead
    simp only [← csum_mul_left]
    exact sumRL_appL _ L K

theorem normalized_between (m w v : F) (hm : 𝟘 < m) (h : m*v = w)
        (hl : -m ≤ w) (hu : w ≤ m) : -𝟙 ≤ v ∧ v ≤ 𝟙 := by
    constructor
    · apply TreeR.le_of_not_lt
      intro hlt
      have hh := TreeR.mul_lt_mul_of_pos_left hm hlt
      rw [h,mul_neg,mul_one] at hh
      exact TreeR.not_lt_of_le hl hh
    · apply TreeR.le_of_not_lt
      intro hlt
      have hh := TreeR.mul_lt_mul_of_pos_left hm hlt
      rw [h,mul_one] at hh
      exact TreeR.not_lt_of_le hu hh

theorem aperture_pointwise (b : TreeN) (z q : C) (hz : r173RotationUnit z) (hq : r173RotationUnit q)
        {n : TreeN} (L K : List (Slot n)) (v : F) (hm : 𝟘 < totalMass b L)
        (ht : totalMass b (appL L K) = 𝟙) (hv : totalMass b L*v = phaseRead b z q L) :
        -(totalMass b K+totalMass b K) ≤ v+ -(phaseRead b z q (appL L K)) ∧
        v+ -(phaseRead b z q (appL L K)) ≤ totalMass b K+totalMass b K := by
    let m := totalMass b L
    let k := totalMass b K
    let w := phaseRead b z q K
    have h := read_bound b z q hz hq L
    have hK := read_bound b z q hz hq K
    have hvb := normalized_between m (phaseRead b z q L) v hm hv h.1 h.2
    have hk := mass_nonneg b K
    have hs : m+k = 𝟙 := by rw [← mass_add]; exact ht
    have hE : v+ -(phaseRead b z q (appL L K)) = k*v+ -w := by
        rw [read_add,← hv]
        change v+ -(m*v+w) = k*v+ -w
        rw [neg_add,← add_assoc]
        have hv' : v = m*v+k*v := by rw [← right_distrib,hs,one_mul]
        have e : (m*v+k*v)+ -(m*v) = k*v := by
            rw [add_comm (m*v),add_assoc,add_neg_cancel,add_zero]
        calc
            _ = (m*v+k*v)+ -(m*v)+ -w := congrArg (fun u : F => u+ -(m*v)+ -w) hv'
            _ = _ := by rw [e]
    have h₁ := TreeR.mul_le_mul_of_nonneg_left hk hvb.1
    have h₂ := TreeR.mul_le_mul_of_nonneg_left hk hvb.2
    rw [mul_neg,mul_one] at h₁
    rw [mul_one] at h₂
    have h₃ := TreeR.neg_le_neg hK.2
    have h₄ := TreeR.neg_le_neg hK.1
    rw [neg_neg] at h₄
    rw [hE,neg_add]
    exact ⟨TreeR.add_le_add h₁ h₃,TreeR.add_le_add h₂ h₄⟩


def aged {n : TreeN} : Slot n → Slot (s n)
    | .bank => .pulse n o rfl
    | .pulse k j e => .pulse k (s j) (congrArg s e)

def full : (n : TreeN) → List (Slot n)
    | [] => [.bank]
    | _::n => .bank :: (full n).map aged

theorem aged_age {n : TreeN} (j : Slot n) : CNNA.Recombination.age (aged j) = s (CNNA.Recombination.age j) := by
    cases j <;> rfl

theorem full_distinct (n : TreeN) : (full n).Pairwise (fun i j => CNNA.Recombination.age i ≠ CNNA.Recombination.age j) := by
    induction n with
    | nil => exact List.pairwise_cons.mpr ⟨fun _ h => False.elim (List.not_mem_nil h),List.Pairwise.nil⟩
    | cons d n ih =>
        cases d
        change (.bank :: (full n).map aged).Pairwise _
        refine List.pairwise_cons.mpr ⟨?_,?_⟩
        · intro j hj
          obtain ⟨i,hi,he⟩ := List.mem_map.mp hj
          rw [← he]
          change o ≠ CNNA.Recombination.age (aged i)
          rw [aged_age]
          exact fun h => nomatch h
        · apply List.pairwise_map.mpr
          apply ih.imp
          intro a b h
          change CNNA.Recombination.age (aged a) ≠ CNNA.Recombination.age (aged b)
          rw [aged_age,aged_age]
          exact fun e => h (List.cons.inj e).2

theorem map_sum {α β : Type} (L : List α) (f : α → β) (g : β → F) :
        sumRL (L.map f) g = sumRL L (fun k => g (f k)) := by
    induction L with
    | nil => rfl
    | cons i is ih => change g (f i)+sumRL (is.map f) g = _; rw [ih]; rfl

theorem map_cons_weight (b : TreeN) (n : TreeN) (L : List (Slot n)) :
        sumRL (L.map aged) (weight b) =
            sumRL L (fun j => weight b (aged j)) := map_sum _ _ _

theorem aged_pulse_mass (b : TreeN) (n : TreeN) (L : List (Slot n))
        (h : ∀ j, j ∈ L → ∃ k i e, j = Slot.pulse k i e) :
        sumRL (L.map aged) (weight b) = sumRL L (weight b) := by
    rw [map_sum]
    apply sumRL_congr
    intro j hj
    obtain ⟨k,i,e,he⟩ := h j (mem_of_InL hj)
    rw [he]
    rfl

theorem full_tail_pulse (n : TreeN) : ∀ j, j ∈ (full n).tail → ∃ k i e, j = Slot.pulse k i e := by
    cases n with
    | nil => intro j h; exact False.elim (List.not_mem_nil h)
    | cons d n =>
      cases d
      intro j h
      have hh : j ∈ (full n).map aged := h
      obtain ⟨i,_,he⟩ := List.mem_map.mp hh
      cases i with
      | bank => exact ⟨n,o,rfl,he.symm⟩
      | pulse k i e => exact ⟨k,s i,congrArg s e,he.symm⟩

theorem full_head (n : TreeN) : full n = Slot.bank :: (full n).tail := by
    cases n <;> rfl

theorem full_mass (b : TreeN) (n : TreeN) : totalMass b (full n) = 𝟙 := by
    induction n with
    | nil => change cl104Pow (R b) o+𝟘 = 𝟙; rw [add_zero]; rfl
    | cons d n ih =>
        cases d
        change cl104Pow (R b) (s n)+sumRL ((full n).map aged) (weight b) = 𝟙
        have h := full_head n
        have he : sumRL ((full n).map aged) (weight b) =
            outletMass (R b) n+sumRL (full n).tail (weight b) := by
            rw [h]
            change outletMass (R b) n+sumRL ((full n).tail.map aged) (weight b) = _
            rw [aged_pulse_mass b n _ (full_tail_pulse n)]
            rfl
        rw [he,← add_assoc,cl104_pow_succ,outletMass,← right_distrib,add_comm 𝟙 (-R b),← add_assoc,add_neg_cancel,zero_add,one_mul]
        rw [totalMass,h] at ih
        exact ih


theorem index_aged {n : TreeN} (j : Slot n) : index (aged j) = index j := by cases j <;> rfl

theorem full_indices (n : TreeN) : (full n).tail.map index = omegaChildPrefix n := by
    induction n with
    | nil => rfl
    | cons d n ih =>
        cases d
        change ((full n).map aged).map index = n :: omegaChildPrefix n
        simp only [List.map_map,Function.comp_def,index_aged]
        calc
            _ = n :: (full n).tail.map index := by rw [full_head n]; rfl
            _ = _ := by rw [ih]

theorem csum_map {α β : Type} (L : List α) (f : α → β) (g : β → C) :
        csum (L.map f) g = csum L (fun k => g (f k)) :=
    Prod.ext (map_sum L f _) (map_sum L f _)

theorem tail_moment (b : TreeN) (z : C) (n : TreeN) :
        csum (full n).tail (fun j => M (creal (weight b j)) (csq (outletPhase U z (index j)))) =
            outletFiniteMoment (R b) z n := by
    have hu : csq U = U := r173Rotation_mul_one U
    have h := outlet_phase_moment (R b) U z n
    rw [hu,r173Rotation_mul_comm U,r173Rotation_mul_one] at h
    rw [← h,← full_indices,csum_map]
    apply Prod.ext
    · apply sumRL_congr
      intro j hj
      obtain ⟨k,i,e,he⟩ := full_tail_pulse n j (mem_of_InL hj)
      rw [he]
      rfl
    · apply sumRL_congr
      intro j hj
      obtain ⟨k,i,e,he⟩ := full_tail_pulse n j (mem_of_InL hj)
      rw [he]
      rfl

theorem full_overlap (b : TreeN) (z : C) (n : TreeN) :
        overlapRead b z (full n) = CNNA.MirrorOverlap.overlap b z n := by
    unfold overlapRead
    rw [full_head n,csum_cons]
    have h := tail_moment b z n
    rw [h,CNNA.MirrorOverlap.overlap_exact]
    exact Prod.ext (add_comm _ _) (add_comm _ _)

end CNNA.Aperture


