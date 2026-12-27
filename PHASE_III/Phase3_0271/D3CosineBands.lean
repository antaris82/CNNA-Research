import Phase3_0271.D3FiniteUnionBounds
import Phase3_0271.D3RealPhaseCuts

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeBinary CNNA.PaperEAngle CNNA.PaperELag CNNA.PaperEWaiting
open CNNA.PaperEWaiting.DoseProfile CNNA.PaperEWaiting.ActualIntervals CNNA.PaperEWaiting.PhaseParameter
open CNNA.PaperEWaiting.RealLattice CNNA.PaperEWaiting.RealPhaseCuts CNNA.PaperEWaiting.ClosedIntervalMean
open CNNA.PaperEPrototype.ReturnStep

namespace CNNA.PaperEWaiting.CosineBands

local notation "F" => TreeR QStar
local notation "Q" => QStar
local notation "o" => TreeN.zero
local notation "H" => c109Half
set_option maxRecDepth 4096
set_option maxHeartbeats 150000

def clip (v : F) : F := vmin 𝟙 (vmax (-𝟙) v)

private theorem minus_one_le_one : -(𝟙:F)≤𝟙 := by
  have h:=TreeR.neg_le_neg (TreeR.le_of_lt (TreeR.zero_lt_one (K:=QStar)))
  rw [neg_zero] at h
  exact TreeR.le_trans h (TreeR.le_of_lt TreeR.zero_lt_one)

theorem clip_range (v : F) : -(𝟙:F)≤clip v ∧ clip v≤𝟙 :=
  ⟨le_min minus_one_le_one (max_left _ _),min_left _ _⟩

theorem clip_low_strict {x v : F} (hx : -(𝟙:F)≤x) (h : x<clip v) : x<v := by
  rcases lt_max_cases ((lt_min_iff.1 h).2) with a|a
  · exact False.elim (TreeR.not_lt_of_le hx a)
  · exact a

theorem clip_high_strict {x v : F} (hx : x≤𝟙) (h : clip v<x) : v<x := by
  rcases min_lt_cases h with a|a
  · exact False.elim (TreeR.not_lt_of_le hx a)
  · exact TreeR.lt_of_le_of_lt (max_right _ _) a

theorem clip_low_weak {x v : F} (hx : x≤𝟙) (h : x≤v) : x≤clip v :=
  le_min hx (TreeR.le_trans h (max_right _ _))

theorem clip_high_weak {x v : F} (hx : -(𝟙:F)≤x) (h : v≤x) : clip v≤x :=
  TreeR.le_trans (min_right _ _) (max_le hx h)

private theorem half_range : 𝟘≤H ∧ H≤𝟙 := by
  have hp:=TreeR.le_of_lt c109_half_pos
  have e:=TreeR.add_le_add_left H hp
  rw [add_zero,c109_half_double] at e
  exact ⟨hp,e⟩

private theorem reflect_range (v : F) : 𝟘≤reflect v ∧ reflect v≤𝟙 := by
  have h:=cut_range v
  have a:=TreeR.add_le_add_left 𝟙 (TreeR.neg_le_neg (TreeR.le_trans h.2 half_range.2))
  rw [add_neg_cancel] at a
  have b:=TreeR.add_le_add_left 𝟙 (TreeR.neg_le_neg h.1)
  rw [neg_zero,add_zero] at b
  exact ⟨a,b⟩

def onHalf (p : Bool) (k : TreeN) : Prop := if p then 𝟘<Y k else ¬ 𝟘<Y k

def low (p : Bool) (v : F) : Interval :=
  if p then ⟨H,reflect (clip v),half_range,reflect_range _⟩
       else ⟨cut (clip v),H,⟨(cut_range _).1,TreeR.le_trans (cut_range _).2 half_range.2⟩,half_range⟩

def high (p : Bool) (v : F) : Interval :=
  if p then ⟨reflect (clip v),𝟙,reflect_range _,⟨TreeR.le_of_lt TreeR.zero_lt_one,TreeR.le_refl _⟩⟩
       else ⟨𝟘,cut (clip v),⟨TreeR.le_refl _,TreeR.le_of_lt TreeR.zero_lt_one⟩,
         ⟨(cut_range _).1,TreeR.le_trans (cut_range _).2 half_range.2⟩⟩

theorem left_sign (k : TreeN) (h : D k<H) : ¬ 𝟘<Y k :=
  fun z=>TreeR.not_lt_of_le (positive_range k z) h

theorem right_sign (k : TreeN) (h : H<D k) : 𝟘<Y k := by
  rcases TOField.lt_or_le 𝟘 (Y k) with a|a
  · exact a
  · exact False.elim (TreeR.not_lt_of_le (negative_range k (TOField.not_lt_of_le a)) h)

private theorem actual_range (j : Child (r248Arity o)) (k : TreeN) : -(𝟙:F)≤phaseX k ∧ phaseX k≤𝟙 := by
  have z:=actual_inside j k
  unfold Inside at z
  rw [eval_const] at z
  exact z

theorem low_inner (j : Child (r248Arity o)) (p : Bool) (v : F) (k : TreeN)
    (h : (low p v).interior (D k)) : phaseX k<v ∧ onHalf p k := by
  have hX:=actual_range j k
  cases p
  · change cut (clip v)<D k ∧ D k<H at h
    have hs:=left_sign k h.2
    exact ⟨clip_low_strict hX.1 ((on_negative_half j k hs _ (clip_range v)).2.1 h.1),hs⟩
  · change H<D k ∧ D k<reflect (clip v) at h
    have hs:=right_sign k h.1
    exact ⟨clip_low_strict hX.1 ((on_positive_half j k hs _ (clip_range v)).2.1 h.2),hs⟩

theorem high_inner (j : Child (r248Arity o)) (p : Bool) (v : F) (k : TreeN)
    (hs : onHalf p k) (h : (high p v).interior (D k)) : v<phaseX k := by
  have hX:=actual_range j k
  cases p
  · change 𝟘<D k ∧ D k<cut (clip v) at h
    exact clip_high_strict hX.2 ((on_negative_half j k hs _ (clip_range v)).1.1 h.2)
  · change reflect (clip v)<D k ∧ D k<𝟙 at h
    exact clip_high_strict hX.2 ((on_positive_half j k hs _ (clip_range v)).1.1 h.1)

theorem high_sign (p : Bool) (v : F) (k : TreeN) (h : (high p v).interior (D k)) : onHalf p k := by
  cases p
  · change 𝟘<D k ∧ D k<cut (clip v) at h
    exact left_sign k (TreeR.lt_of_lt_of_le h.2 (cut_range _).2)
  · change reflect (clip v)<D k ∧ D k<𝟙 at h
    have hcut:= (cut_range (clip v)).2
    have t:=TreeR.add_le_add_left 𝟙 (TreeR.neg_le_neg hcut)
    have eq : (𝟙:F)+ -H=H := by rw [← c109_half_double,add_assoc,add_neg_cancel,add_zero]
    rw [eq] at t
    exact right_sign k (TreeR.lt_of_le_of_lt t h.1)

theorem low_outer (j : Child (r248Arity o)) (p : Bool) (v : F) (k : TreeN)
    (hs : onHalf p k) (h : phaseX k≤v) : (low p v).closure (D k) := by
  have hX:=actual_range j k
  have hr:=clip_low_weak hX.2 h
  cases p
  · change cut (clip v)≤D k ∧ D k≤H
    refine ⟨TreeR.le_of_not_lt (fun z=>TreeR.not_lt_of_le hr ((on_negative_half j k hs _ (clip_range v)).1.1 z)),negative_range k hs⟩
  · change H≤D k ∧ D k≤reflect (clip v)
    exact ⟨positive_range k hs,TreeR.le_of_not_lt (fun z=>TreeR.not_lt_of_le hr ((on_positive_half j k hs _ (clip_range v)).1.1 z))⟩

theorem high_outer (j : Child (r248Arity o)) (p : Bool) (v : F) (k : TreeN)
    (hs : onHalf p k) (h : v≤phaseX k) : (high p v).closure (D k) := by
  have hX:=actual_range j k
  have hr:=clip_high_weak hX.1 h
  cases p
  · change 𝟘≤D k ∧ D k≤cut (clip v)
    exact ⟨(d_range _).1,TreeR.le_of_not_lt (fun z=>TreeR.not_lt_of_le hr ((on_negative_half j k hs _ (clip_range v)).2.1 z))⟩
  · change reflect (clip v)≤D k ∧ D k≤𝟙
    exact ⟨TreeR.le_of_not_lt (fun z=>TreeR.not_lt_of_le hr ((on_positive_half j k hs _ (clip_range v)).2.1 z)),(d_range _).2⟩

end CNNA.PaperEWaiting.CosineBands
