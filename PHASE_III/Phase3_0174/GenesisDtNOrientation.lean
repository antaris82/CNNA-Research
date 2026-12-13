import Rootless_Global.G154HistoryHaarProgress
import Rootless_Global.G412ResponseTerminalRecovery
import Rootless_Global.G191GreenUnitCurrentSuperposition
import Rootless_Global.G16SiblingFiniteCuts
import Rootless_Global.G17SiblingFreeResponse
import LocalStar.PolyIdentity
import Rootless_Global.G702HaarResponseRankOne
import RESEARCH_R252_GENERAL_COMPLEX_SUPPORT.R252_RebaseSupport

open CSR CRing TField TOField TreeR FinSum ListOps
namespace LocalStar.Rootless

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "U" => r163EdgeUnit

def ffGenesisDtNJ (p v : N) {b : TreeN} (i j : Child b) (x : H p) : H p :=
  D p (r184Outer p (U p (v,j.idx)) (U p (v,i.idx)) x)
      (r184Outer p (U p (v,i.idx)) (U p (v,j.idx)) x)

def ffGenesisDtNPlane (p v : N) {b : TreeN} (i j : Child b) (x : H p) : H p :=
  A p (r184Outer p (U p (v,i.idx)) (U p (v,i.idx)) x)
      (r184Outer p (U p (v,j.idx)) (U p (v,j.idx)) x)

private theorem ff_dtn_edge_ne {b : TreeN} (v : N) {i j : Child b} (h : i ≠ j) :
    ((v,j.idx) : OmegaOrientedEdge o) ≠ (v,i.idx) := fun he => h (Child.ext (congrArg Prod.snd he).symm)

theorem ff_dtn_genesis_pair (p v : N) {b : TreeN} (i j : Child b) (x y : H p) :
    B p x (ffGenesisDtNJ p v i j y) =
      B p x (U p (v,j.idx)) * B p y (U p (v,i.idx)) +
        -(B p x (U p (v,i.idx)) * B p y (U p (v,j.idx))) := by
  unfold ffGenesisDtNJ r184Outer
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_comm p (U p (v,i.idx)) y,
    omegaHaarCompletion_pair_comm p (U p (v,j.idx)) y,
    mul_comm (B p y (U p (v,i.idx))),mul_comm (B p y (U p (v,j.idx)))]

theorem ff_dtn_genesis_reverse (p v : N) {b : TreeN} (i j : Child b) (x : H p) :
    ffGenesisDtNJ p v j i x = S p (-𝟙) (ffGenesisDtNJ p v i j x) := by
  apply omegaHaarCompletion_pair_ext p
  intro y
  rw [ff_dtn_genesis_pair,omegaHaarCompletion_pair_scale_right,ff_dtn_genesis_pair,
    neg_mul,one_mul,neg_add,neg_neg,add_comm]

theorem ff_dtn_genesis_square (p v : N) {b : TreeN} {i j : Child b} (h : i ≠ j) (x : H p) :
    ffGenesisDtNJ p v i j (ffGenesisDtNJ p v i j x) =
      S p (-𝟙) (ffGenesisDtNPlane p v i j x) := by
  let e := U p (v,i.idx)
  let f := U p (v,j.idx)
  have he : B p e e = 𝟙 := r163EdgeUnit_pair_self p _
  have hf : B p f f = 𝟙 := r163EdgeUnit_pair_self p _
  have hef : B p e f = 𝟘 := r163EdgeUnit_pair_distinct p _ _ (ff_dtn_edge_ne v h)
  have hfe : B p f e = 𝟘 := (omegaHaarCompletion_pair_comm p f e).trans hef
  have h₁ : B p e (ffGenesisDtNJ p v i j x) = -B p f x := by
    rw [ff_dtn_genesis_pair]
    change B p e f * B p x e + -(B p e e * B p x f) = _
    rw [hef,he,zero_mul,one_mul,zero_add,omegaHaarCompletion_pair_comm p x f]
  have h₂ : B p f (ffGenesisDtNJ p v i j x) = B p e x := by
    rw [ff_dtn_genesis_pair]
    change B p f f * B p x e + -(B p f e * B p x f) = _
    rw [hf,hfe,one_mul,zero_mul,neg_zero,add_zero,omegaHaarCompletion_pair_comm p x e]
  change D p (S p (B p e (ffGenesisDtNJ p v i j x)) f)
    (S p (B p f (ffGenesisDtNJ p v i j x)) e) = S p (-𝟙) (A p (S p (B p e x) e) (S p (B p f x) f))
  rw [h₁,h₂,omegaHaarCompletion_scale_add,omegaHaarCompletion_scale_mul,
    omegaHaarCompletion_scale_mul,neg_mul,neg_mul,one_mul,one_mul]
  apply omegaHaarCompletion_pair_ext p
  intro y
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_scale_right,
    neg_mul (B p e x),add_comm]

theorem ff_dtn_genesis_arrows (p v : N) {b : TreeN} {i j : Child b} (h : i ≠ j) :
    ffGenesisDtNJ p v i j (U p (v,i.idx)) = U p (v,j.idx) ∧
    ffGenesisDtNJ p v i j (U p (v,j.idx)) = S p (-𝟙) (U p (v,i.idx)) := by
  have h₁ := r163EdgeUnit_pair_distinct p (v,i.idx) (v,j.idx) (ff_dtn_edge_ne v h)
  have h₂ := r163EdgeUnit_pair_distinct p (v,j.idx) (v,i.idx) (ff_dtn_edge_ne v (Ne.symm h))
  unfold ffGenesisDtNJ r184Outer
  rw [r163EdgeUnit_pair_self,r163EdgeUnit_pair_self,h₁,h₂,omegaHaarCompletion_scale_one,
    omegaHaarCompletion_scale_one,omegaHaarCompletion_scale_zero,omegaHaarCompletion_scale_zero,
]
  constructor
  · apply omegaHaarCompletion_pair_ext p
    intro x
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,neg_zero,add_zero]
  · apply omegaHaarCompletion_pair_ext p
    intro x
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,
      zero_add,omegaHaarCompletion_pair_scale_right,neg_mul,one_mul]

theorem ff_dtn_genesis_overlap_obstruction (p v : N) {b : TreeN} {i j k : Child b}
    (hij : TreeN.PathLT i.idx j.idx) (hjk : TreeN.PathLT j.idx k.idx) :
    ¬ ∃ J : H p → H p,
      J (U p (v,j.idx)) = ffGenesisDtNJ p v i j (U p (v,j.idx)) ∧
      J (U p (v,j.idx)) = ffGenesisDtNJ p v j k (U p (v,j.idx)) := by
  intro h
  obtain ⟨J,h₁,h₂⟩ := h
  have ij : i ≠ j := fun e => TreeN.ne_of_lt hij (congrArg Child.idx e)
  have jk : j ≠ k := fun e => TreeN.ne_of_lt hjk (congrArg Child.idx e)
  have ik : i ≠ k := fun e => TreeN.ne_of_lt (TreeN.lt_trans hij hjk) (congrArg Child.idx e)
  rw [(ff_dtn_genesis_arrows p v ij).2] at h₁
  rw [(ff_dtn_genesis_arrows p v jk).1] at h₂
  have he := congrArg (B p (U p (v,k.idx))) (h₁.symm.trans h₂)
  change B p (U p (v,k.idx)) (S p (-𝟙) (U p (v,i.idx))) =
    B p (U p (v,k.idx)) (U p (v,k.idx)) at he
  rw [omegaHaarCompletion_pair_scale_right,r163EdgeUnit_pair_distinct p _ _ (ff_dtn_edge_ne v (Ne.symm ik)),
    mul_zero,r163EdgeUnit_pair_self] at he
  have hh := TreeR.zero_lt_one (K := QStar)
  rw [← he] at hh
  exact TreeR.lt_irrefl _ hh

theorem ff_dtn_schur_unequal_but_commuting {b : TreeN} {i j : Child b} (h : i ≠ j) :
    IsSymm (respP (pairSel i j)) ∧ IsSymm (respP (single i)) ∧
      respP (pairSel i j) ≠ respP (single i) ∧ IsZeroOp (comm (respP (pairSel i j)) (respP (single i))) := by
  refine ⟨respP_symm _,respP_symm _,?_,mandatory_PP_zero i j⟩
  intro he
  have hh := congrArg (fun M : Op b => M (LV.leaf i) (LV.leaf j)) he
  change respP (pairSel i j) (LV.leaf i) (LV.leaf j) = respP (single i) (LV.leaf i) (LV.leaf j) at hh
  rw [mandatory_P_single_zero,respP_leaf_leaf,
    single_sub_pairSel _ _ _ (single_self i),pairSel_right,ind_true,
    delta_ne _ h,one_mul,one_mul,zero_add] at hh
  exact TOField.inv_ne_zero (card_ne_zero (pairSel_right i j)) (neg_eq_zero' hh)

private theorem ff_dtn_single_voltage {b : TreeN} (i : Child b) (x : LV b → QStar) :
    pair (sigR (single i)) x = x (LV.leaf i) + -x LV.center := by
  rw [pair_sigR]
  exact dot_ind_single i (fun l => x (LV.leaf l) + -x LV.center)

private theorem ff_dtn_pair_voltage {b : TreeN} {i j : Child b} (h : i ≠ j) (x : LV b → QStar) :
    pair (sigR (pairSel i j)) x = (x (LV.leaf i) + -x LV.center) + (x (LV.leaf j) + -x LV.center) := by
  rw [pair_sigR]
  exact dot_ind_pairSel h (fun l => x (LV.leaf l) + -x LV.center)

theorem ff_dtn_history_is_edge_wedge (v : N) {b : TreeN} {i j : Child b} (h : i ≠ j)
    (x y : N → QStar) :
    omegaHistoryChartSkew v (fun c : Child b => c.idx) i j x y =
      omegaEdgeDrop o x (v,j.idx) * omegaEdgeDrop o y (v,i.idx) +
       -(omegaEdgeDrop o x (v,i.idx) * omegaEdgeDrop o y (v,j.idx)) := by
  unfold omegaHistoryChartSkew
  rw [skewForm_RR,ff_dtn_single_voltage,ff_dtn_single_voltage,ff_dtn_pair_voltage h,ff_dtn_pair_voltage h]
  change ((x (omegaStep o v i.idx) + -x v) + (x (omegaStep o v j.idx) + -x v)) *
      (y (omegaStep o v i.idx) + -y v) +
    -((x (omegaStep o v i.idx) + -x v) *
      ((y (omegaStep o v i.idx) + -y v) + (y (omegaStep o v j.idx) + -y v))) = _
  have hx (c : Child b) : x (omegaStep o v c.idx) + -x v = -omegaEdgeDrop o x (v,c.idx) :=
    (neg_sub_eq (x v) (x (omegaStep o v c.idx))).symm
  have hy (c : Child b) : y (omegaStep o v c.idx) + -y v = -omegaEdgeDrop o y (v,c.idx) :=
    (neg_sub_eq (y v) (y (omegaStep o v c.idx))).symm
  rw [hx i,hx j,hy i,hy j,right_distrib,left_distrib]
  simp only [neg_mul_neg]
  generalize omegaEdgeDrop o x (v,i.idx) * omegaEdgeDrop o y (v,i.idx) = q
  generalize omegaEdgeDrop o x (v,j.idx) * omegaEdgeDrop o y (v,i.idx) = r
  generalize omegaEdgeDrop o x (v,i.idx) * omegaEdgeDrop o y (v,j.idx) = t
  rw [neg_add,← add_assoc,add_right_comm q r (-q),add_neg_cancel,zero_add]

theorem ff_dtn_history_realized (p v : N) {b : TreeN} {i j : Child b} (h : i ≠ j)
    (F G : List (OmegaOrientedEdge o)) (hF : NodupL F) (hG : NodupL G)
    (x y : N → QStar)
    (hx : ∀ e, ¬ InL e F → omegaEdgeDrop o x e = 𝟘)
    (hy : ∀ e, ¬ InL e G → omegaEdgeDrop o y e = 𝟘) :
    B p (r163FiniteRationalCompletion p F hF x hx)
      (ffGenesisDtNJ p v i j (r163FiniteRationalCompletion p G hG y hy)) =
    TreeR.ofQ (omegaHistoryChartSkew v (fun c : Child b => c.idx) i j x y) := by
  rw [ff_dtn_genesis_pair,r163EdgeUnit_pair,r163EdgeUnit_pair,r163EdgeUnit_pair,r163EdgeUnit_pair,
    r163FiniteRationalCompletion_drop,r163FiniteRationalCompletion_drop,r163FiniteRationalCompletion_drop,
    r163FiniteRationalCompletion_drop,ff_dtn_history_is_edge_wedge v h,
    TreeR.ofQ_add,TreeR.ofQ_mul,TreeR.ofQ_neg,TreeR.ofQ_mul]

theorem ff_dtn_edge_rebase (p t : N) (e : OmegaOrientedEdge o) :
    omegaHaarCompletion_rebase p t (U p e) = U t e := by
  apply omegaHaarCompletion_pair_ext t
  intro x
  let y := omegaHaarCompletion_rebase t p x
  have hr : omegaHaarCompletion_rebase p t y = x := by
    unfold y
    rw [omegaHaarCompletion_rebase_comp,omegaHaarCompletion_rebase_id]
  calc
    B t x (omegaHaarCompletion_rebase p t (U p e)) = B p y (U p e) := by
      conv => lhs; arg 2; rw [← hr]
      exact r252_rebase_pair p t y _
    _ = B t x (U t e) := by
      rw [r163EdgeUnit_pair,r163EdgeUnit_pair]
      unfold y
      rw [omegaHaarCompletion_rebase_pinned,omegaPinnedRealRebase_edgeDrop]

theorem ff_dtn_genesis_rebase (p t v : N) {b : TreeN} (i j : Child b) (x : H p) :
    omegaHaarCompletion_rebase p t (ffGenesisDtNJ p v i j x) =
    ffGenesisDtNJ t v i j (omegaHaarCompletion_rebase p t x) := by
  unfold ffGenesisDtNJ r184Outer
  rw [omegaHaarCompletion_rebase_difference,omegaHaarCompletion_rebase_scale,
    omegaHaarCompletion_rebase_scale]
  have hi := r252_rebase_pair p t (U p (v,i.idx)) x
  have hj := r252_rebase_pair p t (U p (v,j.idx)) x
  rw [ff_dtn_edge_rebase] at hi hj
  rw [ff_dtn_edge_rebase,ff_dtn_edge_rebase,hi,hj]

def ffDtNMarkedTerminals (v : N) (cs : List TreeN) : List N :=
  v :: omegaSiblingTerminals v cs

def ffDtNMarkedCurrent (v : N) (cs : List TreeN) (g h : N → QStar) : QStar :=
  omegaIndependentBoundaryCurrentValue v (ffDtNMarkedTerminals v cs) (Or.inl rfl) g h

private theorem ff_dtn_marked_energy (v : N) (cs : List TreeN) (hc : NodupL cs) (g : N → QStar) :
    ffDtNMarkedCurrent v cs g g = sumL cs (fun c =>
      omegaEdgeDrop o g (v,c) * omegaEdgeDrop o g (v,c)) := by
  let a := fun c => g (omegaStep o v c)
  let t := g v
  let V := omegaSiblingFinitePotential v cs a t
  let en := sumL cs (fun c => (t + -a c) * (t + -a c))
  have htrace : ∀ w, InL w (ffDtNMarkedTerminals v cs) → V w = g w := by
    intro w hw
    rcases hw with he | he
    · subst w
      exact omegaSiblingFinitePotential_parent v cs a t
    · obtain ⟨c,hm,hw⟩ := inL_mapL_inv he
      rw [hw]
      exact omegaSiblingFinitePotential_leaf v cs hc a t c hm
  have hf : OmegaFiniteFreeResponse (ffDtNMarkedTerminals v cs) g V en := by
    refine ⟨htrace,omegaSiblingFinitePotential_energyBound v cs hc a t,?_⟩
    intro W M hW hbound
    have hh := omegaSiblingEnergy_lower_bound v cs hc a W M hbound
      (fun c he => hW _ (Or.inr (inL_mapL (fun c => omegaStep o v c) he)))
    have hv : W v = t := hW v (Or.inl rfl)
    rw [hv] at hh
    exact hh
  exact omegaIndependentFlux_self_energy v (ffDtNMarkedTerminals v cs) (Or.inl rfl) g V en _
    hf (omegaIndependentBoundaryCurrentValue_correct _ _ _ _ _)

open LocalStar.PolyId
private def ffDQ0 : PE := PE.var o
private def ffDQ1 : PE := PE.var TreeN.one
private def ffDQ2 : PE := PE.var (TreeN.succ TreeN.one)
private def ffDQ3 : PE := PE.var (TreeN.succ (TreeN.succ TreeN.one))

private theorem ff_dtn_drop_add_cert :
    polyCheck ((ffDQ0+ffDQ1)+ -(ffDQ2+ffDQ3)) ((ffDQ0+ -ffDQ2)+(ffDQ1+ -ffDQ3)) = true := by decide +kernel

private theorem ff_dtn_square_add_cert :
    polyCheck ((ffDQ0+ffDQ1)*(ffDQ0+ffDQ1))
      ((ffDQ0*ffDQ0+(PE.one+PE.one)*(ffDQ0*ffDQ1))+ffDQ1*ffDQ1) = true := by decide +kernel

private theorem ff_dtn_expand_cross_cert :
    polyCheck ((ffDQ0+ffDQ1)+(ffDQ1+ffDQ2))
      ((ffDQ0+(PE.one+PE.one)*ffDQ1)+ffDQ2) = true := by decide +kernel

theorem ff_dtn_marked_current_exact (v : N) (cs : List TreeN) (hc : NodupL cs) (g h : N → QStar) :
    ffDtNMarkedCurrent v cs g h =
      sumL cs (fun c => omegaEdgeDrop o g (v,c) * omegaEdgeDrop o h (v,c)) := by
  let f := fun x => g x + 𝟙 * h x
  let C := ffDtNMarkedCurrent v cs
  let a := fun c => omegaEdgeDrop o g (v,c)
  let b := fun c => omegaEdgeDrop o h (v,c)
  let cross := sumL cs (fun c => a c * b c)
  let eg := sumL cs (fun c => a c * a c)
  let eh := sumL cs (fun c => b c * b c)
  have ex (c : TreeN) : omegaEdgeDrop o f (v,c) = a c + b c := by
    change (g v+𝟙*h v) + -(g (omegaStep o v c)+𝟙*h (omegaStep o v c)) = _
    rw [one_mul,one_mul]
    exact polyCheck_sound (lookup [g v,h v,g (omegaStep o v c),h (omegaStep o v c)]) ff_dtn_drop_add_cert
  have ef : C f f = (eg + (𝟙+𝟙)*cross)+eh := by
    unfold C eg cross eh
    rw [ff_dtn_marked_energy v cs hc]
    calc
      _ = sumL cs (fun c => (a c*a c+(𝟙+𝟙)*(a c*b c))+b c*b c) := by
        apply sumL_congr
        intro c _
        rw [ex]
        exact polyCheck_sound (lookup [a c,b c]) ff_dtn_square_add_cert
      _ = _ := by rw [sumL_add,sumL_add,sumL_mul_left]
  have eg' : C g g = eg := ff_dtn_marked_energy v cs hc g
  have eh' : C h h = eh := ff_dtn_marked_energy v cs hc h
  have el : C f f = (eg + C g h) + (C g h + eh) := by
    let V := ffDtNMarkedTerminals v cs
    let hv : InL v V := Or.inl rfl
    change omegaIndependentBoundaryCurrentValue v V hv (fun x => g x + 𝟙 * h x) (fun x => g x + 𝟙 * h x) = _
    rw [omegaCurrentValue_linear_source v V hv g h (fun x => g x + 𝟙 * h x) 𝟙,one_mul,
      omegaCurrentValue_linear_test v V _ g g h 𝟙,omegaCurrentValue_linear_test v V _ h g h 𝟙,
      one_mul,one_mul,omegaCurrentValue_symmetric v V _ h g]
    change (C g g + C g h) + (C g h + C h h) = _
    rw [eg',eh']
  have he := (polyCheck_sound (lookup [eg,C g h,eh]) ff_dtn_expand_cross_cert)
  have hs : (eg + (𝟙+𝟙)*C g h)+eh = (eg + (𝟙+𝟙)*cross)+eh :=
    he.symm.trans (el.symm.trans ef)
  exact mul_left_cancel' two_ne_zero' (add_left_cancel (add_right_cancel hs))

private theorem ff_dtn_local_bilinear {b : TreeN} (C : Child b → Bool) (x y : LV b → QStar) :
    pair x (act (respR C) y) = sumC b (fun c =>
      ind (C c) * ((x (LV.leaf c) + -x LV.center) * (y (LV.leaf c) + -y LV.center))) := by
  show x LV.center * act (respR C) y LV.center +
    sumC b (fun c => x (LV.leaf c) * act (respR C) y (LV.leaf c)) = _
  have hl (c : Child b) : x (LV.leaf c) * act (respR C) y (LV.leaf c) =
      x (LV.leaf c) * (ind (C c) * (y (LV.leaf c) + -y LV.center)) := by rw [act_respR_leaf]
  rw [act_respR_center,sumC_congr hl]
  have h (c : Child b) :
      ind (C c) * ((x (LV.leaf c) + -x LV.center) * (y (LV.leaf c) + -y LV.center)) =
      x (LV.leaf c) * (ind (C c) * (y (LV.leaf c) + -y LV.center)) +
      -(x LV.center * (ind (C c) * (y (LV.leaf c) + -y LV.center))) := by
    rw [← sub_mul,mul_left_comm]
  rw [sumC_congr h,sumC_sub,sumC_mul_left,mul_neg,add_comm]

theorem ff_dtn_executable_stages (v : N) {b : TreeN} {i j : Child b} (h : i ≠ j) (x y : N → QStar) :
    let a := omegaMarkedRChart v (fun c : Child b => c.idx) x
    let d := omegaMarkedRChart v (fun c : Child b => c.idx) y
    ffDtNMarkedCurrent v [i.idx] x y = pair a (act (respR (single i)) d) ∧
    ffDtNMarkedCurrent v [i.idx,j.idx] x y = pair a (act (respR (pairSel i j)) d) := by
  let a := omegaMarkedRChart v (fun c : Child b => c.idx) x
  let d := omegaMarkedRChart v (fun c : Child b => c.idx) y
  let f := fun c : Child b => (a (LV.leaf c) + -a LV.center) * (d (LV.leaf c) + -d LV.center)
  have fdrop (c : Child b) :
      f c = omegaEdgeDrop o x (v,c.idx) * omegaEdgeDrop o y (v,c.idx) := by
    change (x (omegaStep o v c.idx) + -x v) * (y (omegaStep o v c.idx) + -y v) = _
    rw [← neg_sub_eq (x v),← neg_sub_eq (y v),neg_mul_neg]
    rfl
  have hn : NodupL [i.idx] := ⟨fun h => h.elim,trivial⟩
  have hn₂ : NodupL [i.idx,j.idx] := by
    refine ⟨?_,⟨fun h => h.elim,trivial⟩⟩
    intro he
    rcases he with he | he
    · exact h (Child.ext he)
    · exact he.elim
  constructor
  · rw [ff_dtn_marked_current_exact v _ hn,ff_dtn_local_bilinear]
    change omegaEdgeDrop o x (v,i.idx) * omegaEdgeDrop o y (v,i.idx) + 𝟘 =
      sumC b (fun c => ind (single i c) * f c)
    rw [add_zero,← fdrop i]
    exact (dot_ind_single i f).symm
  · rw [ff_dtn_marked_current_exact v _ hn₂,ff_dtn_local_bilinear]
    change omegaEdgeDrop o x (v,i.idx) * omegaEdgeDrop o y (v,i.idx) +
      (omegaEdgeDrop o x (v,j.idx) * omegaEdgeDrop o y (v,j.idx) + 𝟘) =
      sumC b (fun c => ind (pairSel i j c) * f c)
    rw [add_zero,← fdrop i,← fdrop j]
    exact (dot_ind_pairSel h f).symm

theorem ff_dtn_order_retained_by_history (p v : N) {b : TreeN} {i j : Child b}
    (h : TreeN.PathLT i.idx j.idx) :
    let vi := omegaStep o v i.idx
    let vj := omegaStep o v j.idx
    let s := omegaTerminalSingleton v
    let si := omegaTerminalConfigurationInsert s vi
    let sj := omegaTerminalConfigurationInsert s vj
    let sij := omegaTerminalConfigurationInsert si vj
    let sji := omegaTerminalConfigurationInsert sj vi
    omegaTerminalConfigurationDtN sij = omegaTerminalConfigurationDtN sji ∧
      omegaTerminalConfigurationDtN si ≠ omegaTerminalConfigurationDtN sj ∧
      B p (U p (v,j.idx)) (ffGenesisDtNJ p v i j (U p (v,i.idx))) = 𝟙 ∧
      B p (U p (v,j.idx)) (ffGenesisDtNJ p v j i (U p (v,i.idx))) = -𝟙 := by
  have hi : v ≠ omegaStep o v i.idx := fun he => omegaHeight_step_ne o v i.idx (congrArg (omegaHeight o) he.symm)
  have hj : omegaStep o v i.idx ≠ omegaStep o v j.idx := by
    intro he
    have hh := congrArg (omegaIncoming o) he
    rw [omegaIncoming_step,omegaIncoming_step] at hh
    exact TreeN.ne_of_lt h hh
  have hij : i ≠ j := fun he => TreeN.ne_of_lt h (congrArg Child.idx he)
  have hd := omegaTerminalPair_same_final_distinct_predecessors v _ _ hi hj
  refine ⟨hd.1,hd.2,?_,?_⟩
  · rw [(ff_dtn_genesis_arrows p v hij).1,r163EdgeUnit_pair_self]
  · rw [ff_dtn_genesis_reverse p v i j (U p (v,i.idx)),(ff_dtn_genesis_arrows p v hij).1,
      omegaHaarCompletion_pair_scale_right,r163EdgeUnit_pair_self,mul_one]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_dtn_genesis_pair
#print axioms LocalStar.Rootless.ff_dtn_genesis_reverse
#print axioms LocalStar.Rootless.ff_dtn_genesis_square
#print axioms LocalStar.Rootless.ff_dtn_genesis_arrows
#print axioms LocalStar.Rootless.ff_dtn_genesis_overlap_obstruction
#print axioms LocalStar.Rootless.ff_dtn_schur_unequal_but_commuting
#print axioms LocalStar.Rootless.ff_dtn_history_is_edge_wedge
#print axioms LocalStar.Rootless.ff_dtn_history_realized
#print axioms LocalStar.Rootless.ff_dtn_edge_rebase
#print axioms LocalStar.Rootless.ff_dtn_genesis_rebase
#print axioms LocalStar.Rootless.ff_dtn_marked_current_exact
#print axioms LocalStar.Rootless.ff_dtn_executable_stages
#print axioms LocalStar.Rootless.ff_dtn_order_retained_by_history
