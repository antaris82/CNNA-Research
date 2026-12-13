import Phase3_0004.ProfileScale
import Rootless_Global.G0j55PathIntegratedRealEnergyClosure

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

private theorem p3f_descend_append (v : OmegaNode TreeN.zero) (w u : Word TreeN) :
    omegaDescend TreeN.zero v (w ++ u) = omegaDescend TreeN.zero (omegaDescend TreeN.zero v u) w := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    change omegaStep TreeN.zero (omegaDescend TreeN.zero v (w ++ u)) c =
      omegaStep TreeN.zero (omegaDescend TreeN.zero (omegaDescend TreeN.zero v u) w) c
    rw [ih]

theorem p3f_pin_outside_cone (o : OmegaNode TreeN.zero) (b : TreeN)
    (x : Child (r248Arity b)) (ρ : R248Word b) :
    ¬ OmegaInCone TreeN.zero (omegaSelectedWordNode TreeN.zero o (x::ρ)) o := by
  intro ⟨w, hw⟩
  change omegaDescend TreeN.zero (omegaDescend TreeN.zero o (ArityEmbedding.wordOmega (x::ρ))) w = o at hw
  rw [← p3f_descend_append] at hw
  have hn := omega_no_forward_cycle TreeN.zero o _ hw
  change w ++ (ArityEmbedding.letterOmega x :: ArityEmbedding.wordOmega ρ) = [] at hn
  cases w <;> cases hn

theorem p3f_selected_potential_nonempty (o : OmegaNode TreeN.zero) (b d : TreeN) (h : TreeN.PathLE b d)
    (x : Child (r248Arity b)) (ρ : R248Word b) (w : R248Word d) :
    (omegaHaarNamedEnergyCompletion_pinned o (p3bPathProjection o b d (x::ρ))).potential
      (omegaSelectedWordNode TreeN.zero (omegaSelectedWordNode TreeN.zero o (x::ρ)) w) =
      TreeR.ofQ (r249NormSq b (Word.depth (x::ρ))) * (TreeR.ofQ (r248Input b (ArityEmbedding.wordOmega w) +
        r248Constant b d * omegaNoteDecay (TreeN.succ d) (Word.depth w)) + -TreeR.ofQ (r248Constant b d)) :=
  p3d_projection_selected_potential o b d h (x::ρ) w (p3f_pin_outside_cone o b x ρ)

theorem p3f_word_eventually_selected (b : TreeN) (w : Word TreeN) (n : TreeN)
    (hn : TreeN.PathLE (ArityEmbedding.bound w) n) :
    ∃ s : R248Word (b+n), ArityEmbedding.wordOmega s = w ∧ Word.depth s = Word.depth w := by
  have hb : TreeN.PathLE n (r248Arity (b+n)) := by
    apply TreeN.le_trans _ (TreeN.le_of_lt (TreeN.lt_succ_self _))
    apply TreeN.le_trans _ (TreeN.le_of_lt (TreeN.lt_succ_self _))
    rw [TreeN.add_comm b n]
    exact TreeN.le_add n b
  let s := ArityEmbedding.liftWord (r248Arity (b+n)) w (fun c hc =>
    TreeN.lt_of_lt_of_le (ArityEmbedding.lt_bound hc) (TreeN.le_trans hn hb))
  have hs : ArityEmbedding.wordOmega s = w := ArityEmbedding.wordOmega_liftWord _ _ _
  refine ⟨s,hs,?_⟩
  rw [← hs]
  exact (ArityEmbedding.depth_mapWord ArityEmbedding.letterOmega s).symm

theorem p3f_edgewise_walk_converges {o : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier o) (L : OmegaPinnedRealEnergyCarrier o)
    (h : OmegaPinnedRealEdgewiseConverges V L) {u v : OmegaNode TreeN.zero}
    (w : OmegaDataWalk TreeN.zero u v) :
    TreeR.ConvergesTo (fun n => (V n).potential u + -(V n).potential v) (L.potential u + -L.potential v) := by
  induction w with
  | refl u =>
    simp only [add_neg_cancel]
    exact omegaRealConverges_constant 𝟘
  | forward u c => exact h (u,c)
  | reverse _ ih =>
    have he := omegaRealConverges_difference_reverse ih
    rw [CRing.neg_sub'] at he
    exact he
  | trans _ _ ih₁ ih₂ =>
    have he := omegaRealConverges_difference_trans ih₁ ih₂
    rw [CRing.sub_add_sub] at he
    exact he

theorem p3f_strong_potential_converges {o : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier o) (L : OmegaPinnedRealEnergyCarrier o)
    (h : OmegaPinnedRealStrongConverges V L) (v : OmegaNode TreeN.zero) :
    TreeR.ConvergesTo (fun n => (V n).potential v) (L.potential v) := by
  have he := p3f_edgewise_walk_converges V L (omegaPinnedRealStrongConverges_edgewise V L h) (omegaCanonicalDataWalk v o)
  simp only [OmegaPinnedRealEnergyCarrier.gauge,neg_zero,add_zero] at he
  exact he

theorem p3f_converges_of_eventual_eq (f g : TreeN → TreeR QStar) (L : TreeR QStar)
    (N : TreeN) (h : ∀ n, TreeN.PathLE N n → f n = g n) (hg : TreeR.ConvergesTo g L) :
    TreeR.ConvergesTo f L := by
  intro k
  obtain ⟨M,hM⟩ := hg k
  refine ⟨TreeN.maxN N M,fun n hn => ?_⟩
  rw [h n (TreeN.le_trans (TreeN.le_maxN_left N M) hn)]
  exact hM n (TreeN.le_trans (TreeN.le_maxN_right N M) hn)

theorem p3f_arity_limit_exterior_zero (o : OmegaNode TreeN.zero) (b : TreeN)
    (x : Child (r248Arity b)) (ρ : R248Word b) (v : OmegaNode TreeN.zero)
    (hv : ¬ OmegaInCone TreeN.zero (omegaSelectedWordNode TreeN.zero o (x::ρ)) v) :
    (omegaHaarNamedEnergyCompletion_pinned o (p3cArityLimit o b (x::ρ))).potential v = 𝟘 := by
  let V := fun n => omegaHaarNamedEnergyCompletion_pinned o (p3bPathProjection o b (b+n) (x::ρ))
  have hc := p3f_strong_potential_converges V _ (p3c_arity_limit_converges o b (x::ρ)) v
  apply TreeR.limit_unique hc
  apply p3f_converges_of_eventual_eq _ (fun _ => 𝟘) _ TreeN.zero _ (omegaRealConverges_constant 𝟘)
  intro n _
  exact p3d_projection_exterior_zero o b (b+n) (TreeN.le_add b n) (x::ρ) v (p3f_pin_outside_cone o b x ρ) hv

theorem p3f_decay_le_one (b n : TreeN) : omegaNoteDecay b n ≤ (𝟙 : QStar) := by
  have hq : (𝟙 : QStar) ≤ omegaNoteArity b := by
    change (𝟙 : QStar) ≤ 𝟙 + natCast b
    exact TOField.le_add_of_nonneg_right (TOField.natCast_nonneg b)
  have hi := TOField.inv_le_inv (K := QStar) TOField.zero_lt_one hq
  rw [TOField.inv_one] at hi
  induction n with
  | nil => exact TOField.le_refl _
  | cons c n ih =>
    cases c
    change inv (omegaNoteArity b) * omegaNoteDecay b n ≤ (𝟙 : QStar)
    have h := TOField.mul_le_mul (TOField.le_of_lt (TOField.inv_pos (omegaNoteArity_positive b))) hi (omegaNoteDecay_nonneg b n) ih
    rw [one_mul] at h
    exact h

theorem p3f_profile_const_le_inverse (b d : TreeN) : r248Constant b d ≤ inv (r249M d) := by
  have hp : (𝟘 : QStar) < natCast (r248Arity b) := TOField.natCast_pos (TreeN.zero_lt_succ _)
  have hd : (𝟘 : QStar) < r249M d := TOField.natCast_pos (TreeN.zero_lt_succ _)
  have hm : natCast (K := QStar) (TreeN.succ b) ≤ natCast (r248Arity b) :=
    TOField.natCast_le (TreeN.le_succ _)
  have h := TOField.mul_le_mul_of_nonneg_right (TOField.le_of_lt (TOField.inv_pos hp)) hm
  rw [mul_inv_cancel' (LocalStar.ne_zero_of_pos hp)] at h
  have ht := TOField.mul_le_mul_of_nonneg_right (TOField.le_of_lt (TOField.inv_pos hd)) h
  rw [one_mul] at ht
  exact ht

theorem p3f_arity_inverse_small (b k n : TreeN)
    (hn : TreeN.PathLE (TOField.archBound (inv (eps (K := QStar) k))) n) : inv (r249M (b+n)) ≤ eps (K := QStar) k := by
  let e := eps (K := QStar) k
  have he : (𝟘 : QStar) < e := eps_pos k
  have hd : (𝟘 : QStar) < r249M (b+n) := TOField.natCast_pos (TreeN.zero_lt_succ _)
  have h0 : inv e ≤ r249M (b+n) := by
    apply TOField.le_trans (TOField.le_archBound (inv e))
    apply TOField.natCast_le
    have hb : TreeN.PathLE n (b+n) := by rw [TreeN.add_comm b n]; exact TreeN.le_add n b
    exact TreeN.le_trans hn (TreeN.le_trans hb (TreeN.le_succ _))
  have h1 := TOField.mul_le_mul_of_nonneg_right (TOField.le_of_lt he) h0
  rw [inv_mul_cancel' (LocalStar.ne_zero_of_pos he)] at h1
  have h2 := TOField.mul_le_mul_of_nonneg_right (TOField.le_of_lt (TOField.inv_pos hd)) h1
  rw [one_mul,mul_comm (r249M (b+n)) e,mul_assoc e (r249M (b+n)) (inv (r249M (b+n))),mul_inv_cancel' (LocalStar.ne_zero_of_pos hd),mul_one] at h2
  exact h2

theorem p3f_profile_correction_converges (b : TreeN) (w : Word TreeN) :
    TreeR.ConvergesTo (fun n => TreeR.ofQ (r248Constant b (b+n)*omegaNoteDecay (TreeN.succ (b+n)) (Word.depth w)) +
      -TreeR.ofQ (r248Constant b (b+n))) 𝟘 := by
  intro k
  refine ⟨TOField.archBound (inv (eps (K := QStar) k)),fun n hn => ?_⟩
  let D := r248Constant b (b+n)
  let t := omegaNoteDecay (TreeN.succ (b+n)) (Word.depth w)
  have hD : (𝟘 : QStar) ≤ D := (r248C_const_bounds b (b+n)).1
  have ht : (𝟘 : QStar) ≤ t := omegaNoteDecay_nonneg _ _
  have hu := TOField.mul_le_mul_of_nonneg_left hD (p3f_decay_le_one (TreeN.succ (b+n)) (Word.depth w))
  change D*t ≤ D*𝟙 at hu
  rw [mul_one] at hu
  have hsmall : D ≤ eps (K := QStar) k := TOField.le_trans (p3f_profile_const_le_inverse b (b+n)) (p3f_arity_inverse_small b k n hn)
  have hupper := TOField.add_le_add_right (-D) hu
  rw [add_neg_cancel] at hupper
  have hlower : (𝟘 : QStar) ≤ (D*t + -D) + eps (K := QStar) k := by
    rw [add_assoc,add_comm (-D)]
    have h := TOField.add_le_add (TOField.mul_nonneg hD ht) (TOField.sub_nonneg_of_le hsmall)
    rw [zero_add] at h
    exact h
  change TreeR.ofQ (D*t) + -TreeR.ofQ D ≤ 𝟘 + TreeR.ofQ (eps (K := QStar) k) ∧
    (𝟘 : TreeR QStar) ≤ (TreeR.ofQ (D*t) + -TreeR.ofQ D) + TreeR.ofQ (eps (K := QStar) k)
  constructor
  · have hh := TreeR.ofQ_le_ofQ (TOField.le_trans hupper (eps_nonneg k))
    simp only [TreeR.ofQ_add,TreeR.ofQ_neg,zero_add] at hh ⊢
    exact hh
  · have hh := TreeR.ofQ_le_ofQ hlower
    simp only [TreeR.ofQ_zero,TreeR.ofQ_add,TreeR.ofQ_neg] at hh
    exact hh

theorem p3f_arity_limit_word_profile (o : OmegaNode TreeN.zero) (b : TreeN)
    (x : Child (r248Arity b)) (ρ : R248Word b) (w : Word TreeN) :
    (omegaHaarNamedEnergyCompletion_pinned o (p3cArityLimit o b (x::ρ))).potential
      (omegaDescend TreeN.zero (omegaSelectedWordNode TreeN.zero o (x::ρ)) w) =
      TreeR.ofQ (r249NormSq b (Word.depth (x::ρ))) * TreeR.ofQ (r248Input b w) := by
  let v := omegaDescend TreeN.zero (omegaSelectedWordNode TreeN.zero o (x::ρ)) w
  let V := fun n => omegaHaarNamedEnergyCompletion_pinned o (p3bPathProjection o b (b+n) (x::ρ))
  let N := TreeR.ofQ (r249NormSq b (Word.depth (x::ρ)))
  have hV := p3f_strong_potential_converges V _ (p3c_arity_limit_converges o b (x::ρ)) v
  apply TreeR.limit_unique hV
  let g := fun n => N * (TreeR.ofQ (r248Input b w) + (TreeR.ofQ (r248Constant b (b+n)*omegaNoteDecay (TreeN.succ (b+n)) (Word.depth w)) +
      -TreeR.ofQ (r248Constant b (b+n))))
  have hg := TreeR.converges_mul (omegaRealConverges_constant N)
    (TreeR.converges_add (omegaRealConverges_constant (TreeR.ofQ (r248Input b w))) (p3f_profile_correction_converges b w))
  rw [add_zero] at hg
  apply p3f_converges_of_eventual_eq _ g _ (ArityEmbedding.bound w) _ hg
  intro n hn
  obtain ⟨s,hs,hd⟩ := p3f_word_eventually_selected b w n hn
  have hv : omegaSelectedWordNode TreeN.zero (omegaSelectedWordNode TreeN.zero o (x::ρ)) s = v := by
    change omegaDescend TreeN.zero (omegaSelectedWordNode TreeN.zero o (x::ρ)) (ArityEmbedding.wordOmega s) = v
    rw [hs]
  have he := p3f_selected_potential_nonempty o b (b+n) (TreeN.le_add b n) x ρ s
  rw [hv,hs,hd,TreeR.ofQ_add,add_assoc] at he
  exact he

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3f_pin_outside_cone
#print axioms LocalStar.Rootless.p3f_selected_potential_nonempty
#print axioms LocalStar.Rootless.p3f_word_eventually_selected
#print axioms LocalStar.Rootless.p3f_edgewise_walk_converges
#print axioms LocalStar.Rootless.p3f_strong_potential_converges
#print axioms LocalStar.Rootless.p3f_converges_of_eventual_eq
#print axioms LocalStar.Rootless.p3f_arity_limit_exterior_zero
#print axioms LocalStar.Rootless.p3f_decay_le_one
#print axioms LocalStar.Rootless.p3f_profile_const_le_inverse
#print axioms LocalStar.Rootless.p3f_arity_inverse_small
#print axioms LocalStar.Rootless.p3f_profile_correction_converges
#print axioms LocalStar.Rootless.p3f_arity_limit_word_profile
