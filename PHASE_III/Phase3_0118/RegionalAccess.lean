import Phase3_0116.PrimitiveWordGroup
import RESEARCH_R252_GENERAL_COMPLEX_SUPPORT.R252C_ReflectionInjectivity

set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar.Rootless
open Energy FTree Ground

def p3accBoundaryAlphabet (r : OmegaHaarAnchorIndex) : R185Region :=
  fun a => ¬ (R251Cross r a ∨ R251Cross a r)

section

variable (g : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion g
local notation "P" => omegaHaarCompletion_reminimize g
local notation "D" => omegaHaarCompletion_difference g
local notation "B" => omegaHaarCompletion_pair g
local notation "R" => omegaHaarCompletion_reflection g
local notation "N" => omegaHaarCompletion_neg g
local notation "Z" => omegaHaarCompletion_zero g
local notation "ev" => r181ResponseEval g
local notation "W" => p3dkPrimitiveWordExpr

theorem p3acc_cross_lower_witness (a d : OmegaHaarAnchorIndex) (hc : R251Cross a d) :
    ∃ x : H, P a x = x ∧ P d x = Z ∧ x ≠ Z := by
  obtain ⟨o,b,f,c,w,_,rfl,rfl⟩ := hc
  exact r252C_deep_sep g (r249Base o b) (r249Deep o b f (c::w)) c.idx (ArityEmbedding.wordOmega w) rfl

theorem p3acc_cross_upper_witness (a d : OmegaHaarAnchorIndex) (hc : R251Cross a d) :
    ∃ x : H, P d x = x ∧ P a x = Z ∧ x ≠ Z := by
  obtain ⟨o,b,f,c,w,hlt,rfl,rfl⟩ := hc
  let v := omegaSelectedWordNode TreeN.zero o (c::w)
  let a := r249Base o b
  let d := r249Deep o b f (c::w)
  let k := r248Arity b
  let e : OmegaHaarAnchorIndex := ⟨omegaStep TreeN.zero v k,TreeN.zero⟩
  have hr : OmegaSelectedWordReach TreeN.zero o (r248Arity b) v :=
    (omegaSelectedWordReach_iff_image TreeN.zero o (r248Arity b) v).mpr ⟨c::w,rfl⟩
  have hk : TreeN.PathLT k (r248Arity f) :=
    TreeN.PathLT.succ_lt _ _ (TreeN.PathLT.succ_lt _ _ hlt)
  have he : OmegaHaarAnchorLE e d :=
    ⟨TreeN.zero_le _,(omegaSelectedWordReach_step_iff TreeN.zero v (r248Arity f) v
      OmegaSelectedWordReach.origin k).mpr hk⟩
  have hd : R251EdgeDisjoint a e := by
    apply r251_disjoint_of_no_reach
    · intro h
      exact TreeN.lt_irrefl k ((omegaSelectedWordReach_step_iff TreeN.zero o (r248Arity b) v hr k).mp h)
    · intro h
      obtain ⟨z,hz⟩ := (omegaSelectedWordReach_iff_image TreeN.zero e.root (r248Arity e.b) o).mp h
      let t := k :: ArityEmbedding.wordOmega (c::w)
      have ht : omegaDescend TreeN.zero o t = e.root := rfl
      have hh : omegaDescend TreeN.zero o (ArityEmbedding.wordOmega z ++ t) = o := by
        rw [r252C_descend_append,ht]
        exact hz
      have hn := omega_no_forward_cycle TreeN.zero o _ hh
      cases z with
      | nil =>
        change k :: ArityEmbedding.wordOmega (c::w) = [] at hn
        cases hn
      | cons j z =>
        change j.idx :: (ArityEmbedding.wordOmega z ++ t) = [] at hn
        cases hn
  obtain ⟨x,hx,hn⟩ := r252C_image_vector g e
  refine ⟨x,?_,?_,hn⟩
  · rw [← hx]
    exact omegaHaarCompletion_reminimize_nested_up g e d he x
  · rw [← hx]
    exact omegaHaarCompletion_reminimize_disjoint_zero g a e x hd

theorem p3acc_nested_strict_witness (a r : OmegaHaarAnchorIndex)
    (h : OmegaHaarAnchorLE r a) (hn : a ≠ r) :
    ∃ x : H, P a x = x ∧ P r x = Z ∧ x ≠ Z := by
  obtain ⟨w,hw⟩ := (omegaSelectedWordReach_iff_image TreeN.zero a.root (r248Arity a.b) r.root).mp h.2
  cases w with
  | cons c w => exact r252C_deep_sep g a r c.idx (ArityEmbedding.wordOmega w) hw
  | nil =>
    obtain ⟨o,b⟩ := a
    obtain ⟨t,d⟩ := r
    have hr : o = t := hw
    subst t
    cases TreeN.lt_or_eq_or_gt d b with
    | inl hd =>
      obtain ⟨x,h0,h1,hx⟩ := r252C_same_root_sep g o d b hd
      exact ⟨x,h1,h0,hx⟩
    | inr hd =>
      cases hd with
      | inl hs => exact (hn (congrArg (fun k : TreeN => (⟨o,k⟩ : OmegaHaarAnchorIndex)) hs.symm)).elim
      | inr hs => exact (TreeN.not_lt_of_le h.1 hs).elim

theorem p3acc_nonlocal_witness (a r : OmegaHaarAnchorIndex) (hn : ¬ OmegaHaarAnchorLE a r) :
    ∃ x : H, P a x = x ∧ P r x = Z ∧ x ≠ Z := by
  rcases r251_sector_cases a r with h|h|h|h|h
  · exact (hn h).elim
  · apply p3acc_nested_strict_witness g a r h
    intro he
    subst r
    exact hn (omegaHaarAnchorLE_refl a)
  · obtain ⟨x,hx,he⟩ := r252C_image_vector g a
    refine ⟨x,hx,?_,he⟩
    rw [← hx]
    exact omegaHaarCompletion_reminimize_disjoint_zero g r a x (fun e => (h e).symm)
  · exact p3acc_cross_lower_witness g a r h
  · exact p3acc_cross_upper_witness g r a h

theorem p3acc_range_inclusion_iff (a r : OmegaHaarAnchorIndex) :
    (∀ x : H, P a x = x → P r x = x) ↔ OmegaHaarAnchorLE a r := by
  constructor
  · intro h
    cases r251_anchor_le_or_not a r with
    | inl ha => exact ha
    | inr hn =>
      obtain ⟨x,ha,hr,hz⟩ := p3acc_nonlocal_witness g a r hn
      exact (hz ((h x ha).symm.trans hr)).elim
  · intro h x hx
    rw [← hx]
    exact omegaHaarCompletion_reminimize_nested_up g a r h x

theorem p3acc_exterior_kill_iff (a r : OmegaHaarAnchorIndex) :
    (∀ x : H, P r x = Z → P a x = Z) ↔ OmegaHaarAnchorLE a r := by
  constructor
  · intro h
    cases r251_anchor_le_or_not a r with
    | inl ha => exact ha
    | inr hn =>
      obtain ⟨x,ha,hr,hz⟩ := p3acc_nonlocal_witness g a r hn
      exact (hz (ha.symm.trans (h x hr))).elim
  · intro h x hx
    have hp := omegaHaarCompletion_reminimize_nested_down g a r h x
    rw [hx,omegaHaarCompletion_reminimize_zero] at hp
    exact hp.symm

theorem p3acc_reflection_neg_iff (a : OmegaHaarAnchorIndex) (x : H) :
    R a x = N x ↔ P a x = Z := by
  constructor
  · intro h
    apply omegaHaarCompletion_pair_ext g
    intro y
    have hp := congrArg (B y) h
    rw [omegaHaarCompletion_pair_reflection_right,omegaHaarCompletion_pair_neg_right] at hp
    have hq : omegaRealTwo * B y (P a x) = 𝟘 :=
      CRing.add_right_cancel (hp.trans (zero_add _).symm)
    have ht := congrArg (fun t : TreeR QStar => TreeR.ofQ omegaHalfQ * t) hq
    rw [omegaRealHalf_two_mul,mul_zero] at ht
    rw [omegaHaarCompletion_pair_zero_right]
    exact ht
  · intro h
    unfold omegaHaarCompletion_reflection
    rw [h,omegaHaarCompletion_scale_zeroVector]
    unfold omegaHaarCompletion_difference
    exact omegaHaarCompletion_zero_add g _

theorem p3acc_exterior_silent_iff (a r : OmegaHaarAnchorIndex) :
    (∀ x : H, P r x = Z → R a x = N x) ↔ OmegaHaarAnchorLE a r := by
  constructor
  · intro h
    exact (p3acc_exterior_kill_iff g a r).mp (fun x hx => (p3acc_reflection_neg_iff g a x).mp (h x hx))
  · intro h x hx
    exact (p3acc_reflection_neg_iff g a x).mpr ((p3acc_exterior_kill_iff g a r).mpr h x hx)

theorem p3acc_boundary_sector_commute_iff (r a : OmegaHaarAnchorIndex) :
    (∀ x : H, P r (P a x) = P a (P r x)) ↔ p3accBoundaryAlphabet r a := by
  rw [p3accBoundaryAlphabet,← r251_square_iff_not_cross g r a]
  constructor
  · intro h x
    exact (omegaHaarCompletion_responseStep_square_fixed_iff g r a x).mpr
      ((omegaHaarCompletion_difference_zero_iff g _ _).mpr (h x))
  · intro h x
    exact (omegaHaarCompletion_difference_zero_iff g _ _).mp
      ((omegaHaarCompletion_responseStep_square_fixed_iff g r a x).mp (h x))

theorem p3acc_boundary_reflection_commute_iff (r a : OmegaHaarAnchorIndex) :
    (∀ x : H, P r (R a x) = R a (P r x)) ↔ p3accBoundaryAlphabet r a := by
  rw [← p3acc_boundary_sector_commute_iff g r a]
  constructor
  · intro h x
    apply omegaHaarCompletion_pair_ext g
    intro y
    have hc := congrArg (B y) (h x)
    unfold omegaHaarCompletion_reflection at hc
    rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_scale] at hc
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
      omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right] at hc
    have ht := congrArg (fun t : TreeR QStar => TreeR.ofQ omegaHalfQ * t)
      (CRing.add_right_cancel hc)
    rw [omegaRealHalf_two_mul,omegaRealHalf_two_mul] at ht
    exact ht
  · intro h x
    unfold omegaHaarCompletion_reflection
    rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_scale,h x]

theorem p3acc_boundary_word_commute (r : OmegaHaarAnchorIndex) (w : List OmegaHaarAnchorIndex)
    (hw : ∀ a, InL a w → p3accBoundaryAlphabet r a) (x : H) :
    P r (ev (W w) x) = ev (W w) (P r x) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change P r (ev (r186ReflectionExpr a) (ev (W w) x)) =
      ev (r186ReflectionExpr a) (ev (W w) (P r x))
    rw [r186ReflectionExpr_eval,r186ReflectionExpr_eval,
      (p3acc_boundary_reflection_commute_iff g r a).mpr (hw a (Or.inl rfl)),
      ih (fun b hb => hw b (Or.inr hb))]

theorem p3acc_cone_readout_commute (r : OmegaHaarAnchorIndex) (X : R181ResponseExpr)
    (hX : r185RegionExpr (r185ConeRegion r) X) (x : H) :
    P r (ev X x) = ev X (P r x) := by
  apply r185RegionExpr_commute g (r185ConeRegion r) (P r)
    (omegaHaarCompletion_reminimize_add g r) (fun s y => omegaHaarCompletion_reminimize_scale g r y s) _ X hX x
  intro a ha y
  rw [omegaHaarCompletion_reminimize_nested_up g a r ha,omegaHaarCompletion_reminimize_nested_down g a r ha]

theorem p3acc_boundary_pullback_commute (r : OmegaHaarAnchorIndex) (w : List OmegaHaarAnchorIndex)
    (hw : ∀ a, InL a w → p3accBoundaryAlphabet r a) (X : R181ResponseExpr)
    (hX : r185RegionExpr (r185ConeRegion r) X) (x : H) :
    P r (ev (p3dmPullWord w X) x) = ev (p3dmPullWord w X) (P r x) := by
  have hI : P r (ev (W (p3dnReverseWord w)) x) = ev (W (p3dnReverseWord w)) (P r x) := by
    calc
      _ = ev (W (p3dnReverseWord w)) (ev (W w) (P r (ev (W (p3dnReverseWord w)) x))) :=
        (p3dn_reverse_left_inverse g w _).symm
      _ = _ := by
        rw [← p3acc_boundary_word_commute g r w hw,p3dn_reverse_right_inverse]
  rw [p3dn_pullword_eval,p3dn_pullword_eval,p3acc_boundary_word_commute g r w hw,
    p3acc_cone_readout_commute g r X hX,hI]

theorem p3acc_boundary_history_cross_read_zero (r : OmegaHaarAnchorIndex) (w : List OmegaHaarAnchorIndex)
    (hw : ∀ a, InL a w → p3accBoundaryAlphabet r a) (X : R181ResponseExpr)
    (hX : r185RegionExpr (r185ConeRegion r) X) (x y : H)
    (hx : P r x = x) (hy : P r y = Z) :
    B x (ev (p3dmPullWord w X) y) = 𝟘 := by
  have hzero : ev (p3dmPullWord w X) Z = Z := by
    calc
      _ = ev (p3dmPullWord w X) (omegaHaarCompletion_scale g 𝟘 Z) :=
        congrArg (ev (p3dmPullWord w X)) (omegaHaarCompletion_scale_zero g Z).symm
      _ = _ := by rw [r181ResponseEval_scale,omegaHaarCompletion_scale_zero]
  calc
    _ = B (P r x) (ev (p3dmPullWord w X) y) := congrArg (fun t => B t _) hx.symm
    _ = _ := by
      rw [omegaHaarCompletion_reminimize_selfAdjoint,p3acc_boundary_pullback_commute g r w hw X hX,hy,
        hzero,omegaHaarCompletion_pair_zero_right]

theorem p3acc_pullback_eval_congr (a : OmegaHaarAnchorIndex) (X Y : R181ResponseExpr)
    (h : ∀ x : H, ev X x = ev Y x) (x : H) :
    ev (cnnaPrimitivePullback a X) x = ev (cnnaPrimitivePullback a Y) x :=
  congrArg (ev (r186ReflectionExpr a)) (h (ev (r186ReflectionExpr a) x))

theorem p3acc_remote_pullback_eq (r a : OmegaHaarAnchorIndex) (X : R181ResponseExpr)
    (hX : r185RegionExpr (r185ConeRegion r) X)
    (ha : OmegaHaarAnchorLE r a ∨ R251EdgeDisjoint r a) (x : H) :
    ev (cnnaPrimitivePullback a X) x = ev X x := by
  have hc : ∀ d, r185ConeRegion r d → ∀ y : H, R a (P d y) = P d (R a y) := by
    intro d hd y
    have hp : ∀ z : H, P d (P a z) = P a (P d z) := by
      intro z
      cases ha with
      | inl hle =>
        have ht := omegaHaarAnchorLE_trans d r a hd hle
        rw [omegaHaarCompletion_reminimize_nested_up g d a ht,
          omegaHaarCompletion_reminimize_nested_down g d a ht]
      | inr hdis =>
        have h : R251EdgeDisjoint d a :=
          r185AnchorDisjoint_down r a d a hd (omegaHaarAnchorLE_refl a) hdis
        rw [omegaHaarCompletion_reminimize_disjoint_zero g d a z h,
          omegaHaarCompletion_reminimize_disjoint_zero g a d z (fun e => (h e).symm)]
    exact ((p3acc_boundary_reflection_commute_iff g d a).mpr
      ((p3acc_boundary_sector_commute_iff g d a).mp hp) y).symm
  have hadd (u v : H) : R a (omegaHaarCompletion_add g u v) =
      omegaHaarCompletion_add g (R a u) (R a v) := by
    simpa only [r186ReflectionExpr_eval] using r181ResponseEval_add g (r186ReflectionExpr a) u v
  have hscale (s : TreeR QStar) (u : H) : R a (omegaHaarCompletion_scale g s u) =
      omegaHaarCompletion_scale g s (R a u) := by
    simpa only [r186ReflectionExpr_eval] using r181ResponseEval_scale g (r186ReflectionExpr a) s u
  have ht := r185RegionExpr_commute g (r185ConeRegion r) (R a) hadd hscale hc X hX (R a x)
  change ev (r186ReflectionExpr a) (ev X (ev (r186ReflectionExpr a) x)) = _
  rw [r186ReflectionExpr_eval,r186ReflectionExpr_eval,ht,omegaHaarCompletion_reflection_involution]

theorem p3acc_boundary_word_has_regional_readout (r : OmegaHaarAnchorIndex)
    (w : List OmegaHaarAnchorIndex) (hw : ∀ a, InL a w → p3accBoundaryAlphabet r a)
    (X : R181ResponseExpr) (hX : r185RegionExpr (r185ConeRegion r) X) :
    ∃ Y : R181ResponseExpr, r185RegionExpr (r185ConeRegion r) Y ∧
      ∀ x : H, ev (p3dmPullWord w X) x = ev Y x := by
  induction w with
  | nil => exact ⟨X,hX,fun _ => rfl⟩
  | cons a w ih =>
    obtain ⟨Y,hY,he⟩ := ih (fun d hd => hw d (Or.inr hd))
    have step (x : H) : ev (p3dmPullWord (a::w) X) x = ev (cnnaPrimitivePullback a Y) x :=
      p3acc_pullback_eval_congr g a (p3dmPullWord w X) Y he x
    rcases r251_sector_cases r a with ha|ha|ha|ha|ha
    · exact ⟨Y,hY,fun x => (step x).trans (p3acc_remote_pullback_eq g r a Y hY (Or.inl ha) x)⟩
    · have hL := r186ReflectionExpr_local (r185ConeRegion r) a ha
      exact ⟨cnnaPrimitivePullback a Y,⟨hL,hY,hL⟩,step⟩
    · exact ⟨Y,hY,fun x => (step x).trans (p3acc_remote_pullback_eq g r a Y hY (Or.inr ha) x)⟩
    · exact ((hw a (Or.inl rfl)) (Or.inl ha)).elim
    · exact ((hw a (Or.inl rfl)) (Or.inr ha)).elim

theorem p3acc_common_exterior (a r : OmegaHaarAnchorIndex) :
    ∃ x : H, P a x = Z ∧ P r x = Z ∧ x ≠ Z := by
  obtain ⟨s,ha,hr⟩ := omegaHaarAnchorLE_common a r
  let e := r252CAux s
  obtain ⟨x,hx,hn⟩ := r252C_image_vector g e
  have hd : r185AnchorDisjoint s e := r252C_aux_disjoint s
  have had := r185AnchorDisjoint_down s e a e ha (omegaHaarAnchorLE_refl e) hd
  have hrd := r185AnchorDisjoint_down s e r e hr (omegaHaarAnchorLE_refl e) hd
  refine ⟨x,?_,?_,hn⟩
  · rw [← hx]
    exact omegaHaarCompletion_reminimize_disjoint_zero g a e x had
  · rw [← hx]
    exact omegaHaarCompletion_reminimize_disjoint_zero g r e x hrd

theorem p3acc_controller_exterior_read_zero (r s : OmegaHaarAnchorIndex)
    (hrs : OmegaHaarAnchorLE r s) (w : List OmegaHaarAnchorIndex)
    (hw : ∀ a, InL a w → p3accBoundaryAlphabet s a) (X : R181ResponseExpr)
    (hX : r185RegionExpr (r185ConeRegion r) X) (x y : H)
    (hx : P r x = x) (hy : P s y = Z) :
    B x (ev (p3dmPullWord w X) y) = 𝟘 := by
  have hs : P s x = x := by
    have hh := omegaHaarCompletion_reminimize_nested_up g r s hrs x
    rw [hx] at hh
    exact hh
  have hXs : r185RegionExpr (r185ConeRegion s) X :=
    r185RegionExpr_mono _ _ (fun d hd => omegaHaarAnchorLE_trans d r s hd hrs) X hX
  exact p3acc_boundary_history_cross_read_zero g s w hw X hXs x y hs hy

end

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3acc_cross_lower_witness
#print axioms LocalStar.Rootless.p3acc_cross_upper_witness
#print axioms LocalStar.Rootless.p3acc_nested_strict_witness
#print axioms LocalStar.Rootless.p3acc_nonlocal_witness
#print axioms LocalStar.Rootless.p3acc_range_inclusion_iff
#print axioms LocalStar.Rootless.p3acc_exterior_kill_iff
#print axioms LocalStar.Rootless.p3acc_reflection_neg_iff
#print axioms LocalStar.Rootless.p3acc_exterior_silent_iff
#print axioms LocalStar.Rootless.p3acc_boundary_sector_commute_iff
#print axioms LocalStar.Rootless.p3acc_boundary_reflection_commute_iff
#print axioms LocalStar.Rootless.p3acc_boundary_word_commute
#print axioms LocalStar.Rootless.p3acc_cone_readout_commute
#print axioms LocalStar.Rootless.p3acc_boundary_pullback_commute
#print axioms LocalStar.Rootless.p3acc_boundary_history_cross_read_zero
#print axioms LocalStar.Rootless.p3acc_pullback_eval_congr
#print axioms LocalStar.Rootless.p3acc_remote_pullback_eq
#print axioms LocalStar.Rootless.p3acc_boundary_word_has_regional_readout
#print axioms LocalStar.Rootless.p3acc_common_exterior
#print axioms LocalStar.Rootless.p3acc_controller_exterior_read_zero

#print axioms LocalStar.Rootless.p3accBoundaryAlphabet
