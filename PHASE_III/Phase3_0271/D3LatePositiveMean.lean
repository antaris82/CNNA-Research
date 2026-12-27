import Phase3_0271.D3LateSector
import Phase3_0271.D3PhaseArc

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeBinary CNNA.PaperELag CNNA.PaperELagCoding
open CNNA.PaperEWaiting.PhaseArc CNNA.PaperEWaiting.ActualIntervals CNNA.PaperEWaiting.ActualCode
open CNNA.PaperEWaiting.LateSector CNNA.PaperEPrototype.ReturnStep CNNA.PaperEWaiting

namespace CNNA.PaperEWaiting.LatePositiveMean

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "H" => c109Half

private theorem phase_eq (n : TreeN) : phaseAt u n = D (block true n) := by
  unfold phaseAt block
  rw [ite_eq_left rfl]
  change D (s o+(n+n))=D (s (n+n))
  rw [TreeN.succ_add,TreeN.zero_add]

private theorem width_index (j : TreeN) : D (s (j+s j)) = stride j := by
  unfold stride
  rw [TreeN.succ_add]

theorem sector_code (i : Bool) (θ : F) (hp : 𝟘 < θ) (hu : θ < 𝟙) :
    ∃ f : TreeN → F, ∃ a : F, 𝟘 < a ∧ Mean f a ∧
      (∀ n, f n=𝟘 ∨ f n=𝟙) ∧ ∀ n, f n=𝟙 →
        if i then D (block true n) < θ else 𝟙 + -θ < D (block true n) := by
  cases i
  · obtain ⟨j,hj,hjθ⟩ := aperiodic.dense (TreeR.le_refl 𝟘) hp hu
    let k := j+s j
    let a := stride j
    let f := rotateCode u k
    have hm := orbit_arc_mean u k
    rw [show D (s k)=a from width_index j] at hm
    have ha := orbit_arc u k
    rw [show D (s k)=a from width_index j] at ha
    refine ⟨f,a,hj,hm,?_,?_⟩
    · intro n
      rcases ha.sector n with h|h
      · exact Or.inl h.1
      · exact Or.inr h.1
    · intro n hn
      change rotateCode u k n = 𝟙 at hn
      have h : 𝟙 ≤ phaseAt u n+a := by
        rcases ha.sector n with t|t
        · rw [hn] at t
          exact False.elim (TreeR.lt_irrefl _ (t.1 ▸ TreeR.zero_lt_one))
        · exact t.2
      rw [phase_eq] at h
      have ht := TreeR.add_lt_add_right (D (block true n)) hjθ
      rw [add_comm a,add_comm θ] at ht
      have h' := TreeR.lt_of_le_of_lt h ht
      have z := TreeR.add_lt_add_right (-θ) h'
      rwa [add_assoc,add_neg_cancel,add_zero] at z
  · have ht : 𝟘 < H*θ := TreeR.mul_pos c109_half_pos hp
    have hsmall : H*θ < θ := half_smaller hp
    have hlow : 𝟘 ≤ 𝟙+ -θ := TreeR.le_of_lt (gap_pos hu)
    have hm := TreeR.add_lt_add_right (-θ) hsmall
    rw [add_neg_cancel] at hm
    have hv := TreeR.add_lt_add_right (-(H*θ)) hm
    rw [add_right_comm (H*θ),add_neg_cancel,zero_add,zero_add] at hv
    have hinterval := TreeR.add_lt_add_right 𝟙 hv
    rw [add_comm (-θ),add_comm (-(H*θ))] at hinterval
    have htop : 𝟙+ -(H*θ) < 𝟙 := by
      have t := TreeR.add_lt_add_right (-(H*θ)) ht
      rw [zero_add,add_neg_cancel] at t
      have t' := TreeR.add_lt_add_right 𝟙 t
      rwa [zero_add,add_comm (-(H*θ))] at t'
    obtain ⟨j,hj,hj'⟩ := aperiodic.dense hlow hinterval htop
    let k := j+s j
    let a := stride j
    let f := rotateCode u k
    have hm := orbit_arc_mean u k
    rw [show D (s k)=a from width_index j] at hm
    have ha := orbit_arc u k
    rw [show D (s k)=a from width_index j] at ha
    have hapos := gap_pos (TreeR.lt_trans hj' htop)
    refine ⟨fun n => 𝟙 + -f n,𝟙+ -a,hapos,(Mean.const 𝟙).plus hm.negate,?_,?_⟩
    · intro n
      rcases ha.sector n with z|z
      · right; change 𝟙 + -rotateCode u k n=𝟙; rw [z.1,neg_zero,add_zero]
      · left; change 𝟙 + -rotateCode u k n=𝟘; rw [z.1,add_neg_cancel]
    · intro n hn
      change 𝟙 + -rotateCode u k n=𝟙 at hn
      have h : phaseAt u n+a ≤ 𝟙 := by
        rcases ha.sector n with z|z
        · exact z.2
        · rw [z.1,add_neg_cancel] at hn
          exact False.elim (TreeR.lt_irrefl _ (hn ▸ TreeR.zero_lt_one))
      rw [phase_eq] at h
      have q := TreeR.add_lt_add_right θ hj
      rw [add_assoc,neg_add_cancel,add_zero] at q
      have zz := TreeR.lt_of_le_of_lt h q
      have z := TreeR.add_lt_add_right (-a) zz
      rwa [add_assoc,add_neg_cancel,add_zero,add_right_comm,add_neg_cancel,zero_add] at z

theorem actual_late_positive_mean (j : Child (r248Arity o)) (i : Bool) (ε : F) (he : 𝟘 < ε) :
    ∃ f : TreeN → F, ∃ a : F, 𝟘 < a ∧ Mean f a ∧ (∀ n, f n=𝟘 ∨ f n=𝟙) ∧
      ∀ n, f n=𝟙 → starts i false (block true n)=true ∧
        𝟘 < excess i false (block true n) ∧ excess i false (block true n) < ε := by
  obtain ⟨θ,hθ,hθ1,h⟩ := actual_late_sector j i ε he
  obtain ⟨f,a,ha,hm,hbit,hf⟩ := sector_code i θ hθ hθ1
  exact ⟨f,a,ha,hm,hbit,fun n hn => h n (hf n hn)⟩

variable (p : OmegaNode o) (g : FFLateralSite)

open CNNA.PaperEWindow CNNA.DotActiveDetector CNNA.PaperERegeneration CNNA.PaperECompletion

theorem waiting_positive_submean (j : Child (r248Arity o)) (i : Bool) {κ G : F}
    (hk : 𝟙 < κ) (hg : 𝟙 ≤ G) (m : TreeN) :
    ∃ f : TreeN → F, ∃ a : F, 𝟘 < a ∧ Mean f a ∧ (∀ n, f n=𝟘 ∨ f n=𝟙) ∧
      ∀ n, f n=𝟙 → waiting p g κ G (excess i false) m (block true n) := by
  have hG := TreeR.lt_of_lt_of_le TreeR.zero_lt_one hg
  have hb : 𝟘 < bound κ m := by
    rw [bound_eq]
    exact TreeR.mul_pos twice_pos (amplifier_pos (factor_gt hk) m)
  let v := bound κ m*G
  have hv : 𝟘 < v := TreeR.mul_pos hb hG
  obtain ⟨e,he⟩ := TreeR.exists_inv_of_apart (Or.inr hv : RApart v 𝟘)
  have hep : 𝟘 < e := c109_pos_of_mul_pos hv (by rw [mul_comm,he]; exact TreeR.zero_lt_one)
  obtain ⟨f,a,ha,hm,hbit,hf⟩ := actual_late_positive_mean j i e hep
  refine ⟨f,a,ha,hm,hbit,?_⟩
  intro n hn
  obtain ⟨_,hp,hlt⟩ := hf n hn
  have h := TreeR.mul_lt_mul_of_pos_left hv hlt
  rw [he,mul_assoc] at h
  exact ⟨hp,(window p g hk hg (TreeR.le_of_lt hp) (excess_bounds j i false (block true n)).2 m).1 h⟩

include p g
theorem wait_code_lower_prefix (j : Child (r248Arity o)) (i : Bool) (K G : Quad)
    (hk : 𝟙 < eval K) (hg : 𝟙 ≤ eval G) (m : TreeN) :
    ∃ f : TreeN → F, ∃ a : F, 𝟘 < a ∧ Mean f a ∧
      ∀ n, total f n ≤ total (fun k => waitCode K G i false m (block true k)) n := by
  obtain ⟨f,a,ha,hm,hbit,hf⟩ := waiting_positive_submean p g j i hk hg m
  refine ⟨f,a,ha,hm,total_mono ?_⟩
  intro k
  rcases hbit k with h|h
  · rw [h]
    exact (codes_bdd (wait_codes p g K G i false m) (block true k)).1
  · have hw := hf k h
    rcases wait_codes p g K G i false m (block true k) with z|z
    · exact False.elim (z.2 hw)
    · rw [h,z.1]
      exact TreeR.le_refl _

theorem any_late_wait_mean_positive (j : Child (r248Arity o)) (i : Bool) (K G : Quad)
    (hk : 𝟙 < eval K) (hg : 𝟙 ≤ eval G) (m : TreeN) (x : F)
    (hm : Mean (fun n => waitCode K G i false m (block true n)) x) : 𝟘 < x := by
  obtain ⟨f,a,ha,hmean,hbit,hf⟩ := waiting_positive_submean p g j i hk hg m
  have h : ∀ k, f k ≤ waitCode K G i false m (block true k) := by
    intro k
    rcases hbit k with h|h
    · rw [h]
      exact (codes_bdd (wait_codes p g K G i false m) (block true k)).1
    · have hw := hf k h
      rcases wait_codes p g K G i false m (block true k) with z|z
      · exact False.elim (z.2 hw)
      · rw [h,z.1]
        exact TreeR.le_refl _
  exact TreeR.lt_of_lt_of_le ha (mean_order hmean hm h)

end CNNA.PaperEWaiting.LatePositiveMean
