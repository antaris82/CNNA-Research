import Phase3_0271.D3TranslatedArc

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeBinary CNNA.PaperELag CNNA.PaperEWaiting
open CNNA.PaperEWaiting.ActualCode CNNA.PaperEWaiting.ActualIntervals CNNA.PaperEWaiting.EarlyProfile
open CNNA.PaperEWaiting.TranslatedArc CNNA.PaperEWaiting.LatePositiveMean
open CNNA.PaperEWindow CNNA.DotActiveDetector CNNA.PaperERegeneration CNNA.PaperECompletion
open CNNA.PaperEPrototype.ReturnStep CNNA.PaperEWaiting.PhaseArc

namespace CNNA.PaperEWaiting.AllContactMean

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

def streamIndex (i early : Bool) (n : TreeN) := if early then earlyBlock i n else block true n

theorem actual_positive_submean (j : Child (r248Arity o)) (i early : Bool) (ε : F) (he : 𝟘<ε) :
    ∃ f : TreeN→F, ∃ a : F, 𝟘<a ∧ Mean f a ∧ (∀ n, f n=𝟘 ∨ f n=𝟙) ∧
      ∀ n, f n=𝟙 → starts i early (streamIndex i early n)=true ∧
      𝟘<excess i early (streamIndex i early n) ∧ excess i early (streamIndex i early n)<ε := by
  cases early
  · exact actual_late_positive_mean j i ε he
  · exact actual_early_positive_mean j i ε he

variable (p : OmegaNode o) (g : FFLateralSite)

theorem all_waiting_positive_submean (j : Child (r248Arity o)) (i early : Bool) {κ G : F}
    (hk : 𝟙 < κ) (hg : 𝟙 ≤ G) (m : TreeN) :
    ∃ f : TreeN → F, ∃ a : F, 𝟘 < a ∧ Mean f a ∧ (∀ n, f n=𝟘 ∨ f n=𝟙) ∧
      ∀ n, f n=𝟙 → waiting p g κ G (excess i early) m (streamIndex i early n) := by
  have hG := TreeR.lt_of_lt_of_le TreeR.zero_lt_one hg
  have hb : 𝟘 < bound κ m := by
    rw [bound_eq]
    exact TreeR.mul_pos twice_pos (amplifier_pos (factor_gt hk) m)
  let v := bound κ m*G
  have hv : 𝟘 < v := TreeR.mul_pos hb hG
  obtain ⟨e,he⟩ := TreeR.exists_inv_of_apart (Or.inr hv : RApart v 𝟘)
  have hep : 𝟘 < e := c109_pos_of_mul_pos hv (by rw [mul_comm,he]; exact TreeR.zero_lt_one)
  obtain ⟨f,a,ha,hm,hbit,hf⟩ := actual_positive_submean j i early e hep
  refine ⟨f,a,ha,hm,hbit,?_⟩
  intro n hn
  obtain ⟨_,hp,hlt⟩ := hf n hn
  have h := TreeR.mul_lt_mul_of_pos_left hv hlt
  rw [he,mul_assoc] at h
  exact ⟨hp,(window p g hk hg (TreeR.le_of_lt hp) (excess_bounds j i early (streamIndex i early n)).2 m).1 h⟩

include p g

theorem all_wait_code_lower_prefix (j : Child (r248Arity o)) (i early : Bool) (K G : Quad)
    (hk : 𝟙 < eval K) (hg : 𝟙 ≤ eval G) (m : TreeN) :
    ∃ f : TreeN → F, ∃ a : F, 𝟘 < a ∧ Mean f a ∧
      ∀ n, total f n ≤ total (fun k => waitCode K G i early m (streamIndex i early k)) n := by
  obtain ⟨f,a,ha,hm,hbit,hf⟩ := all_waiting_positive_submean p g j i early hk hg m
  refine ⟨f,a,ha,hm,total_mono ?_⟩
  intro k
  rcases hbit k with h|h
  · rw [h]
    exact (codes_bdd (wait_codes p g K G i early m) (streamIndex i early k)).1
  · have hw := hf k h
    rcases wait_codes p g K G i early m (streamIndex i early k) with z|z
    · exact False.elim (z.2 hw)
    · rw [h,z.1]
      exact TreeR.le_refl _

theorem every_contact_wait_mean_positive (j : Child (r248Arity o)) (i early : Bool) (K G : Quad)
    (hk : 𝟙 < eval K) (hg : 𝟙 ≤ eval G) (m : TreeN) (x : F)
    (hm : Mean (fun n => waitCode K G i early m (streamIndex i early n)) x) : 𝟘 < x := by
  obtain ⟨f,a,ha,hmean,hbit,hf⟩ := all_waiting_positive_submean p g j i early hk hg m
  have h : ∀ k, f k ≤ waitCode K G i early m (streamIndex i early k) := by
    intro k
    rcases hbit k with h|h
    · rw [h]
      exact (codes_bdd (wait_codes p g K G i early m) (streamIndex i early k)).1
    · have hw := hf k h
      rcases wait_codes p g K G i early m (streamIndex i early k) with z|z
      · exact False.elim (z.2 hw)
      · rw [h,z.1]
        exact TreeR.le_refl _
  exact TreeR.lt_of_lt_of_le ha (mean_order hmean hm h)

end CNNA.PaperEWaiting.AllContactMean
