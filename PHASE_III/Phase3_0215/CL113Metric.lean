import Phase3_0215.CL113Leverage
import Rootless_Global.G88BranchNonemptyProgress
import TreeNumbers.FoundationsLedger
-- CL-113 (claim 544f92715d2d47be9fdd55112f6c1260): accepted candidate file candidates/CL-113/544f92715d2d47be9fdd55112f6c1260/CL113Metric.lean, body verbatim; integrated as native module Phase3_0215.CL113Metric; intra-candidate import lines renamed to integrated module names.

open CSR CRing TField TOField ListOps
namespace LocalStar.Rootless

local notation "V" => OmegaNode TreeN.zero
local notation "E" => OmegaOrientedEdge TreeN.zero
local notation "Cone" => OmegaInCone TreeN.zero

def gf113Far (e : E) : V := omegaStep TreeN.zero e.1 e.2

def gf113Bit (e : E) (x : V) : Bool :=
    @decide (Cone (gf113Far e) x) (omegaConeDecidable (gf113Far e) x)

theorem gf113_bit_true (e : E) (x : V) : gf113Bit e x = true ↔ Cone (gf113Far e) x := by
    letI : Decidable (Cone (gf113Far e) x) := omegaConeDecidable (gf113Far e) x
    unfold gf113Bit
    exact decide_eq_true_iff

local instance : DecidableEq QStar := decEqK

def gf113Mismatch (x y : Bool) : QStar :=
    if x = y then 𝟘 else 𝟙

theorem gf113_separation_bits (e : E) (x y : V) :
    omegaEdgeSeparatesTerminals e.1 e.2 x y ↔ gf113Bit e x ≠ gf113Bit e y := by
    change ((¬ Cone (gf113Far e) x ∧ Cone (gf113Far e) y) ∨
      (Cone (gf113Far e) x ∧ ¬ Cone (gf113Far e) y)) ↔ _
    rw [← gf113_bit_true e x,← gf113_bit_true e y]
    cases gf113Bit e x <;> cases gf113Bit e y <;> decide

theorem gf113_chi_bits (a : V) (e : E) (x : V) :
    gf113Chi a e x = gf113Mismatch (gf113Bit e a) (gf113Bit e x) := by
    have hh := (memB_iff e (omegaComputedPairHullEdges a x)).trans
      ((omegaComputedPairHullEdges_mem_iff a x e).trans (gf113_separation_bits e a x))
    unfold gf113Chi gf113Mismatch
    by_cases h : gf113Bit e a = gf113Bit e x
    · have hnot : ¬ InL e (omegaComputedPairHullEdges a x) := fun hin =>
          (gf113_separation_bits e a x).mp ((omegaComputedPairHullEdges_mem_iff a x e).mp hin) h
      rw [(memB_false_iff _ _).mpr hnot,ite_eq_left h]
      rfl
    · rw [hh.mpr h,ite_eq_right h]
      rfl

theorem gf113_mismatch_anchor (a x y : Bool) :
    (gf113Mismatch a x + -gf113Mismatch a y)*(gf113Mismatch a x + -gf113Mismatch a y)
        = gf113Mismatch x y := by
    cases a <;> cases x <;> cases y <;> decide +kernel

theorem gf113_distance_cut (a x y : V) (e : E) (r : QStar) :
    gf113Distance a e r x y = natCast (omegaComputedDistance x y) +
      (r + -𝟙)*gf113Mismatch (gf113Bit e x) (gf113Bit e y) := by
    rw [gf113_distance_update,gf113_chi_bits,gf113_chi_bits,gf113_mismatch_anchor]

theorem gf113_distance_anchor_free (a a' x y : V) (e : E) (r : QStar) :
    gf113Distance a e r x y = gf113Distance a' e r x y := by
    rw [gf113_distance_cut,gf113_distance_cut]

def gf113Length (e : E) (r : QStar) (f : E) : QStar :=
    if f = e then r else 𝟙

theorem gf113_length_positive (e f : E) (r : QStar) (hr : 𝟘 < r) :
    𝟘 < gf113Length e r f := by
    unfold gf113Length
    split
    · exact hr
    · exact TOField.zero_lt_one

theorem gf113_path_length (a x y : V) (e : E) (r : QStar) :
    gf113Distance a e r x y = sumL (omegaComputedPairHullEdges x y) (gf113Length e r) := by
    rw [gf113_distance_cut]
    let L := omegaComputedPairHullEdges x y
    have hn : NodupL L := omegaConfluentPath_edges_nodup x y (omegaComputedConfluentPath x y)
    have hlen : countL L = omegaComputedDistance x y := by
      let p := omegaComputedConfluentPath x y
      change countL (appL (omegaUpEdges x p.leftLength) (omegaUpEdges y p.rightLength)) =
        p.leftLength+p.rightLength
      rw [omegaListCount_appL,omegaUpEdges_count,omegaUpEdges_count]
    have hi : ind (memB e L) = gf113Mismatch (gf113Bit e x) (gf113Bit e y) := by
      have hh := gf113_chi_bits x e y
      change (if memB e L then 𝟙 else 𝟘) = _ at hh
      cases h : memB e L <;> rw [h] at hh <;> exact hh
    symm
    calc
      _ = sumL L (fun f => 𝟙 + (r + -𝟙)*pt e f) := by
        apply sumL_congr
        intro f _
        unfold gf113Length
        by_cases h : f = e
        · subst f
          rw [ite_eq_left rfl,pt_self,mul_one,add_comm,add_assoc,neg_add_cancel,add_zero]
        · rw [ite_eq_right h,pt_ne h,mul_zero,add_zero]
      _ = _ := by
        rw [sumL_add,sumL_mul_left]
        have hconst : sumL L (fun _ => (𝟙 : QStar)) = natCast (countL L) := by
          induction L with
          | nil => rfl
          | cons d l ih =>
            change 𝟙 + sumL l (fun _ => (𝟙 : QStar)) = natCast (TreeN.succ (countL l))
            rw [ih]
            rfl
        have hpt : sumL L (pt e) = ind (memB e L) := by
          have h := sumL_pt hn e (fun _ => (𝟙 : QStar))
          simpa only [mul_one] using h
        rw [hconst,hlen,hpt,hi]

theorem gf113_path_length_positive (a x y : V) (e : E) (r : QStar)
    (hr : 𝟘 < r) (hne : x ≠ y) : 𝟘 < gf113Distance a e r x y := by
    obtain ⟨f,hf⟩ := omegaComputedPairHullEdges_nonempty_of_ne x y hne
    rw [gf113_path_length]
    exact sumL_pos (fun g _ => TOField.le_of_lt (gf113_length_positive e g r hr)) hf
      (LocalStar.ne_zero_of_pos (gf113_length_positive e f r hr))

theorem gf113_pairing_on_hull (a x y : V) (e : E) (r : QStar) (L : List E)
    (hL : NodupL L) (hxy : ∀ f, InL f (omegaComputedPairHullEdges x y) → InL f L) :
    gf113Distance a e r x y = sumL L
      (fun f => gf113Length e r f * gf113Mismatch (gf113Bit f x) (gf113Bit f y)) := by
    rw [gf113_path_length]
    calc
      _ = sumL (omegaComputedPairHullEdges x y)
          (fun f => gf113Length e r f * gf113Mismatch (gf113Bit f x) (gf113Bit f y)) := by
        apply sumL_congr
        intro f hf
        have hh := (gf113_separation_bits f x y).mp ((omegaComputedPairHullEdges_mem_iff x y f).mp hf)
        rw [gf113Mismatch,ite_eq_right hh,mul_one]
      _ = _ := by
        apply sumL_sub_carrier (omegaConfluentPath_edges_nodup x y (omegaComputedConfluentPath x y)) hL hxy
        intro f _ hf
        have hh : gf113Bit f x = gf113Bit f y := by
          cases h1 : gf113Bit f x <;> cases h2 : gf113Bit f y
          · rfl
          · exact (hf ((omegaComputedPairHullEdges_mem_iff x y f).mpr
              ((gf113_separation_bits f x y).mpr (by rw [h1,h2]; decide)))).elim
          · exact (hf ((omegaComputedPairHullEdges_mem_iff x y f).mpr
              ((gf113_separation_bits f x y).mpr (by rw [h1,h2]; decide)))).elim
          · rfl
        rw [gf113Mismatch,ite_eq_left hh,mul_zero]

theorem gf113_cones_comparable (p q x : V) (hp : Cone p x) (hq : Cone q x) :
    Cone p q ∨ Cone q p := by
    obtain ⟨n,hn⟩ := omegaParentIter_from_cone TreeN.zero p x hp
    obtain ⟨m,hm⟩ := omegaParentIter_from_cone TreeN.zero q x hq
    cases TreeN.le_total n m with
    | inl h =>
      obtain ⟨k,hk⟩ := (TreeN.le_iff_exists_add n m).1 h
      rw [hk,omegaParentIter_add,hn] at hm
      exact Or.inr (hm ▸ omegaParentIter_inCone p k)
    | inr h =>
      obtain ⟨k,hk⟩ := (TreeN.le_iff_exists_add m n).1 h
      rw [hk,omegaParentIter_add,hm] at hn
      exact Or.inl (hn ▸ omegaParentIter_inCone q k)

theorem gf113_cones_laminar (p q : V) :
    (∀ x, Cone p x → Cone q x) ∨ (∀ x, Cone q x → Cone p x) ∨
      (∀ x, Cone p x → ¬ Cone q x) := by
    letI : Decidable (Cone p q) := omegaConeDecidable p q
    letI : Decidable (Cone q p) := omegaConeDecidable q p
    by_cases hp : Cone p q
    · exact Or.inr (Or.inl (fun x hx => omegaConfluentCone_trans p q x hp hx))
    · by_cases hq : Cone q p
      · exact Or.inl (fun x hx => omegaConfluentCone_trans q p x hq hx)
      · exact Or.inr (Or.inr (fun x hpx hqx => (gf113_cones_comparable p q x hpx hqx).elim hp hq))

end LocalStar.Rootless

#print axioms LocalStar.Rootless.gf113_distance_anchor_free
#print axioms LocalStar.Rootless.gf113_path_length
#print axioms LocalStar.Rootless.gf113_path_length_positive
#print axioms LocalStar.Rootless.gf113_pairing_on_hull
#print axioms LocalStar.Rootless.gf113_cones_laminar
