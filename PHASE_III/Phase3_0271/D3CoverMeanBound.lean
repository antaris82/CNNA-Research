import Phase3_0271.D3TransverseArcBound
import Phase3_0271.D3FiniteUnionBounds

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperELag CNNA.PaperEWaiting CNNA.PaperEWaiting.RealLattice
open CNNA.PaperEWaiting.ClosedIntervalMean CNNA.PaperEWaiting.FiniteUnionBounds
open CNNA.PaperEPrototype.ReturnStep

namespace CNNA.PaperEWaiting.CoverMeanBound
local notation "F" => TreeR QStar
local notation "H" => c109Half
set_option maxRecDepth 4096
set_option maxHeartbeats 150000

def lengthSum : List Interval→F
  | [] => 𝟘
  | I::l => I.length+lengthSum l

theorem lengthSum_append (l m : List Interval) : lengthSum (l++m)=lengthSum l+lengthSum m := by
  induction l with
  | nil => exact (zero_add _).symm
  | cons I l ih =>
    change I.length+lengthSum (l++m)=(I.length+lengthSum l)+lengthSum m
    rw [ih,add_assoc]

theorem lengthSum_nonneg (l : List Interval) : 𝟘≤lengthSum l := by
  induction l with
  | nil => exact TreeR.le_refl _
  | cons I l ih =>
    have t:=TreeR.add_le_add (length_nonneg I) ih
    rwa [zero_add] at t

private theorem bit_nonneg {x : F} (h : x=𝟘∨x=𝟙) : 𝟘≤x := by
  rcases h with a|a
  · rw [a]; exact TreeR.le_refl _
  · rw [a]; exact TreeR.le_of_lt TreeR.zero_lt_one

theorem cover_approx (j : TreeN) (l : List Interval) (δ : F) (hd : 𝟘<δ) :
    ∃ g : TreeN→F, ∃ m : F, Mean g m ∧ m≤lengthSum l+δ ∧
      (∀ n, 𝟘≤g n) ∧ (∀ n, anyClosure l (phaseAt j n)→𝟙≤g n) := by
  induction l generalizing δ with
  | nil =>
    refine ⟨fun _=>𝟘,𝟘,Mean.const _,?_,fun _=>TreeR.le_refl _,fun _ h=>False.elim h⟩
    change 𝟘≤𝟘+δ
    rw [zero_add]
    exact TreeR.le_of_lt hd
  | cons I l ih =>
    let e:=H*δ
    have he:=TreeR.mul_pos c109_half_pos hd
    obtain ⟨a,_,hU⟩:=bracket I j e he
    obtain ⟨g,m,hm,hgap,hgn,hcover⟩:=ih e he
    let f:=fun n=>a.hi n+g n
    refine ⟨f,a.upper.length+m,a.hiMean.plus hm,?_,?_,?_⟩
    · have z:=TreeR.add_le_add hU hgap
      rw [add_add_add_comm,half_split] at z
      exact z
    · intro n
      have z:=TreeR.add_le_add (bit_nonneg (a.hiCode n).1) (hgn n)
      rwa [zero_add] at z
    · intro n h
      change I.closure (phaseAt j n)∨anyClosure l (phaseAt j n) at h
      rcases h with h|h
      · have t:=a.hiStrong n h
        change 𝟙≤a.hi n+g n
        rw [t]
        have v:=TreeR.add_le_add_left 𝟙 (hgn n)
        rwa [add_zero] at v
      · have t:=TreeR.add_le_add (bit_nonneg (a.hiCode n).1) (hcover n h)
        rwa [zero_add] at t

theorem cover_bound (j : TreeN) (l : List Interval) {f : TreeN→F} {x : F}
    (hM : Mean f x) (hB : ∀ n, f n=𝟘∨f n=𝟙)
    (hC : ∀ n, f n=𝟙 → ¬¬anyClosure l (phaseAt j n)) :
    x≤lengthSum l := by
  apply TreeR.le_of_not_lt
  intro ht
  have hgap:=gap_pos ht
  obtain ⟨δ,hd,hd',_⟩:=smaller hgap hgap
  obtain ⟨g,m,hm,hm',hg,hgc⟩:=cover_approx j l δ hd
  have hfg : ∀ n, f n≤g n := by
    intro n
    rcases hB n with h|h
    · rw [h]; exact hg n
    · rw [h]
      apply TreeR.le_of_not_lt
      intro z
      exact hC n h (fun hc=>TreeR.not_lt_of_le (hgc n hc) z)
  have v:=TreeR.le_trans (mean_order hM hm hfg) hm'
  have z:=TreeR.add_lt_add_right (lengthSum l) hd'
  rw [add_assoc,neg_add_cancel,add_zero,add_comm δ] at z
  exact TreeR.not_lt_of_le v z

theorem nn_excluded_middle (P : Prop) : ¬¬(P∨¬P) := fun h=>h (Or.inr (fun p=>h (Or.inl p)))

end CNNA.PaperEWaiting.CoverMeanBound
