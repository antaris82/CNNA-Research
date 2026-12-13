import Phase3_0148.GenesisResponseOrder
import Phase3_0119.SelectionTransport

open CSR CRing TreeR
namespace LocalStar.Rootless




local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "A" => OmegaHaarAnchorIndex.mk
local notation "D" => omegaHaarCompletion_difference
local notation "Z" => omegaHaarCompletion_zero
local notation "ip" => omegaHaarCompletion_pair
local notation "S" => omegaStep TreeN.zero

def p3gpEdge (p u : N) (b c : TreeN) (x : H p) : H p :=
  D p (P p (A u b) x) (P p (A (S u c) b) x)

theorem p3gp_anchor_le (u : N) (b c : TreeN) (hc : TreeN.PathLT c (r248Arity b)) :
    OmegaHaarAnchorLE (A (S u c) b) (A u b) :=
  ⟨TreeN.le_refl _,(omegaSelectedWordReach_step_iff _ _ _ _ .origin c).mpr hc⟩

theorem p3gp_difference_zero_right (p : N) (x : H p) : D p x (Z p) = x := by
  apply omegaHaarCompletion_pair_ext p
  intro y
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,neg_zero,add_zero]

theorem p3gp_parent_absorbs (p u : N) (b c : TreeN) (hc : TreeN.PathLT c (r248Arity b)) (x : H p) :
    P p (A u b) (p3gpEdge p u b c x) = p3gpEdge p u b c x := by
  unfold p3gpEdge
  rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_idem,
    omegaHaarCompletion_reminimize_nested_up _ _ _ (p3gp_anchor_le u b c hc)]

theorem p3gp_child_zero (p u : N) (b c : TreeN) (hc : TreeN.PathLT c (r248Arity b)) (x : H p) :
    P p (A (S u c) b) (p3gpEdge p u b c x) = Z p := by
  unfold p3gpEdge
  rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_idem,
    omegaHaarCompletion_reminimize_nested_down _ _ _ (p3gp_anchor_le u b c hc)]
  exact (omegaHaarCompletion_difference_zero_iff _ _ _).mpr rfl

theorem p3gp_fixed_iff (p u : N) (b c : TreeN) (hc : TreeN.PathLT c (r248Arity b)) (x : H p) :
    p3gpEdge p u b c x = x ↔ P p (A u b) x = x ∧ P p (A (S u c) b) x = Z p := by
  constructor
  · intro hx
    exact ⟨(congrArg (P p (A u b)) hx.symm).trans ((p3gp_parent_absorbs p u b c hc x).trans hx),
      (congrArg (P p (A (S u c) b)) hx.symm).trans (p3gp_child_zero p u b c hc x)⟩
  · rintro ⟨hp,hq⟩
    unfold p3gpEdge
    rw [hp,hq,p3gp_difference_zero_right]

theorem p3gp_idem (p u : N) (b c : TreeN) (hc : TreeN.PathLT c (r248Arity b)) (x : H p) :
    p3gpEdge p u b c (p3gpEdge p u b c x) = p3gpEdge p u b c x :=
  (p3gp_fixed_iff p u b c hc _).mpr
    ⟨p3gp_parent_absorbs p u b c hc x,p3gp_child_zero p u b c hc x⟩

theorem p3gp_symmetric (p u : N) (b c : TreeN) (x y : H p) :
    ip p (p3gpEdge p u b c x) y = ip p x (p3gpEdge p u b c y) := by
  unfold p3gpEdge
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarCompletion_reminimize_selfAdjoint]

theorem p3gp_sibling_disjoint (u : N) (a b c d : TreeN) (hcd : c ≠ d) :
    R251EdgeDisjoint (A (S u c) a) (A (S u d) b) := by
  apply r251_disjoint_of_no_reach
  · intro h
    obtain ⟨w,hw⟩ := (omegaSelectedWordReach_iff_image _ _ _ _).mp h
    exact hcd (r252C_sibling u c d (ArityEmbedding.wordOmega w) [] hw)
  · intro h
    obtain ⟨w,hw⟩ := (omegaSelectedWordReach_iff_image _ _ _ _).mp h
    exact hcd (r252C_sibling u d c (ArityEmbedding.wordOmega w) [] hw).symm

theorem p3gp_stage_dependence (p u : N) (b f c : TreeN)
    (hbf : TreeN.PathLT b f) (hc : TreeN.PathLT c (r248Arity b)) :
    ∃ x : H p, x ≠ Z p ∧ p3gpEdge p u b c x = Z p ∧ p3gpEdge p u f c x = x := by
  let k := r248Arity b
  let a := r252CAux (A u b)
  have hk : TreeN.PathLT k (r248Arity f) := TreeN.PathLT.succ_lt _ _ (TreeN.PathLT.succ_lt _ _ hbf)
  have hca : c ≠ k := by
    intro he
    have h0 : TreeN.PathLT c k := hc
    rw [he] at h0
    exact TreeN.lt_irrefl k h0
  have ha : OmegaHaarAnchorLE a (A u f) :=
    ⟨TreeN.zero_le _,(omegaSelectedWordReach_step_iff _ _ _ _ .origin k).mpr hk⟩
  obtain ⟨x,hx,hn⟩ := r252C_image_vector p a
  have hb : P p (A u b) x = Z p := by
    rw [← hx]
    exact omegaHaarCompletion_reminimize_disjoint_zero p _ a x (r252C_aux_disjoint (A u b))
  have hfc : P p (A (S u c) f) x = Z p := by
    rw [← hx]
    exact omegaHaarCompletion_reminimize_disjoint_zero p _ a x (p3gp_sibling_disjoint u f _ c k hca)
  have hf : P p (A u f) x = x := by
    rw [← hx,omegaHaarCompletion_reminimize_nested_up _ _ _ ha]
  have hbc : P p (A (S u c) b) x = Z p := by
    rw [← omegaHaarCompletion_reminimize_nested_down _ _ _ (p3gp_anchor_le u b c hc) x,
      hb,omegaHaarCompletion_reminimize_zero]
  refine ⟨x,hn,?_,?_⟩
  · unfold p3gpEdge
    rw [hb,hbc,p3gp_difference_zero_right]
  · unfold p3gpEdge
    rw [hf,hfc,p3gp_difference_zero_right]

theorem p3gp_stage_reverse_witness (u : N) (b f : TreeN) (c : Child (r248Arity b))
    (hbf : TreeN.PathLT b f) :
    ∃ x : H u, p3gpEdge u u b c.idx x = x ∧ p3gpEdge u u f c.idx x ≠ x := by
  let x := r249Eval u b [] c
  have hb : P u (A u b) x = x := by
    unfold x r249Eval r249Block
    exact r228_block_fixed _ _ _ _
  have hproj (d : TreeN) (hd : TreeN.PathLE b d) :
      P u (A (S u c.idx) d) x = r249Profile u b d hd [c] := by
    have hh := r249_Q_ancestor u b d hd [] c [] (r249Amplitude b c) (r249_amp_balanced b c)
    change P u (A (S u c.idx) d) x =
      omegaHaarCompletion_scale u (TreeR.ofQ (r249Coeff b (r249Amplitude b c) c []))
        (r249Profile u b d hd [c]) at hh
    have hc : r249Coeff b (r249Amplitude b c) c [] = (𝟙 : QStar) := by
      unfold r249Coeff
      rw [r249_amp_selected]
      rfl
    rw [hc,TreeR.ofQ_one,omegaHaarCompletion_scale_one] at hh
    exact hh
  have hbc : P u (A (S u c.idx) b) x = Z u := by
    rw [hproj b (TreeN.le_refl b)]
    apply omegaHaarNamedEnergyCompletion_pinned_injective u
    rw [omegaHaarCompletion_zero_pinned,← omegaHaarCompletion_pair_self_zero,r249_profile_self]
    rw [r249C_energy_regroup,add_neg_cancel,zero_mul,mul_zero,mul_zero,TreeR.ofQ_zero]
  have hfc : P u (A (S u c.idx) f) x ≠ Z u := by
    rw [hproj f (TreeN.le_of_lt hbf)]
    intro he
    have hh := r249_profile_self u b f (TreeN.le_of_lt hbf) [c]
    rw [he,omegaHaarCompletion_pair_zero_left] at hh
    have hp := TreeR.ofQ_lt_ofQ (r249C_energy_pos b f hbf)
    rw [TreeR.ofQ_zero,← hh] at hp
    exact TreeR.lt_irrefl _ hp
  have hc : TreeN.PathLT c.idx (r248Arity f) :=
    TreeN.lt_of_lt_of_le c.lt (TreeN.le_of_lt (TreeN.PathLT.succ_lt _ _ (TreeN.PathLT.succ_lt _ _ hbf)))
  exact ⟨x,(p3gp_fixed_iff u u b c.idx c.lt _).mpr ⟨hb,hbc⟩,
    fun he => hfc ((p3gp_fixed_iff u u f c.idx hc _).mp he).2⟩

theorem p3gp_transport_difference (p : N) (t : TreeZ) (x y : H p) :
    p3selTransport t p (D p x y) = D p (p3selTransport t p x) (p3selTransport t p y) := by
  apply omegaHaarCompletion_pair_ext p
  intro v
  let w := p3selTransport (-t) p v
  have he : p3selTransport t p w = v := p3sel_transport_right_inverse t p v
  rw [← he,p3sel_transport_pair,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_difference_right,p3sel_transport_pair,p3sel_transport_pair]

theorem p3gp_edge_covariant (p u : N) (t : TreeZ) (b c : TreeN) (x : H p) :
    p3selTransport t p (p3gpEdge p u b c x) =
      p3gpEdge p (omegaTranslate TreeN.zero (-t) u) b c (p3selTransport t p x) := by
  unfold p3gpEdge
  rw [p3gp_transport_difference,p3sel_transport_covariant,p3sel_transport_covariant]
  unfold r237TranslateAnchor
  rw [omegaTranslate_step]

end LocalStar.Rootless
#print axioms LocalStar.Rootless.p3gp_anchor_le
#print axioms LocalStar.Rootless.p3gp_difference_zero_right
#print axioms LocalStar.Rootless.p3gp_parent_absorbs
#print axioms LocalStar.Rootless.p3gp_child_zero
#print axioms LocalStar.Rootless.p3gp_fixed_iff
#print axioms LocalStar.Rootless.p3gp_idem
#print axioms LocalStar.Rootless.p3gp_symmetric
#print axioms LocalStar.Rootless.p3gp_sibling_disjoint
#print axioms LocalStar.Rootless.p3gp_stage_dependence
#print axioms LocalStar.Rootless.p3gp_stage_reverse_witness
#print axioms LocalStar.Rootless.p3gp_transport_difference
#print axioms LocalStar.Rootless.p3gp_edge_covariant
