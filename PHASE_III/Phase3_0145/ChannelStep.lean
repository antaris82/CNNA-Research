import Phase3_0145.PacketPassage
import Phase3_0107.ModeLadder
import Rootless_Global.G615HaarPolarFrameTransport

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

local notation "Node" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "W" => R248Word TreeN.zero
local notation "lch" => p3daBinaryChild
local notation "rch" => cnnaBinaryOne
local notation "P" => omegaHaarCompletion_reminimize
local notation "R" => omegaHaarCompletion_reflection
local notation "ip" => omegaHaarCompletion_pair
local notation "ad" => omegaHaarCompletion_add
local notation "sc" => omegaHaarCompletion_scale
local notation "subV" => omegaHaarCompletion_difference
local notation "d2" => TreeN.succ TreeN.one
local notation "d4" => TreeN.succ (TreeN.succ d2)
local notation "cut" => (fun o d w => r249Deep o TreeN.zero d w)
local notation "root" => omegaSelectedWordNode TreeN.zero
local notation "U" => p3selTransport
local notation "y" => p3daBinaryMode

theorem p3cs_packet_cut (o : Node) (d : TreeN) (w : W) (x : H o)
    (h : P3ppPacket o d w x) : P o (cut o d w) x = x := by
  induction h with
  | front n => exact p3pf_supported o o d n w _ ⟨TreeN.le_refl _,.origin⟩ _
  | add _ _ h1 h2 => rw [omegaHaarCompletion_reminimize_add,h1,h2]
  | scale k _ h1 => rw [omegaHaarCompletion_reminimize_scale,h1]

theorem p3cs_packet_shadow (o : Node) (d : TreeN) (w : W) (x : H o)
    (h : P3ppPacket o d w x) :
    ∃ k : TreeR QStar, P o (r249Base o TreeN.zero) x = sc o k (y o w) := by
  induction h with
  | front n =>
    cases n with
    | nil =>
      change ∃ k : TreeR QStar, P o (r249Base o TreeN.zero) (P o (cut o d w) (y o w)) = _
      exact ⟨𝟙,by rw [p3pp_seed_fixed,p3da_binary_mode_fixed,omegaHaarCompletion_scale_one]⟩
    | cons _ n =>
      refine ⟨omegaRealTwo * (p3frontDecay n * TreeR.ofQ (r248CEnergy TreeN.zero d)),?_⟩
      change P o (r249Base o TreeN.zero) (p3frontGlobal o o d (y o w) (TreeN.succ n) w) = _
      have hf := p3pp_front_same o d (TreeN.succ n) w (y o w)
      dsimp only at hf
      rw [hf]
      exact p3front_node_shadow o d (TreeN.zero_le d) n w
  | add _ _ h1 h2 =>
    obtain ⟨s,hs⟩ := h1
    obtain ⟨t,ht⟩ := h2
    exact ⟨s+t, by rw [omegaHaarCompletion_reminimize_add,hs,ht,omegaHaarCompletion_scale_add_scalar]⟩
  | scale k _ h1 =>
    obtain ⟨s,hs⟩ := h1
    exact ⟨k*s, by rw [omegaHaarCompletion_reminimize_scale,hs,omegaHaarCompletion_scale_mul]⟩

def p3csW (o : Node) (w : W) (x : H o) : H o :=
  R o (cut o d4 w) (R o (r249Base o TreeN.zero) (R o (cut o d4 w)
    (R o (r249Base o TreeN.zero) (R o (cut o d4 w) x))))

theorem p3cs_W_packet (o : Node) (w v : W) (x : H o) (hx : P3ppPacket o d2 v x)
    (hl : OmegaHaarAnchorLE (cut o d2 v) (cut o d4 w)) :
    p3csW o w x = x := by
  let a := r249Base o TreeN.zero
  let q := cut o d4 w
  have hh : P o q x = x := by
    calc
      _ = P o q (P o (cut o d2 v) x) := congrArg (P o q) (p3cs_packet_cut o d2 v x hx).symm
      _ = _ := (omegaHaarCompletion_reminimize_nested_up o _ _ hl x).trans (p3cs_packet_cut o d2 v x hx)
  have hy : P o q (y o v) = y o v := by
    calc
      _ = P o q (P o (cut o d2 v) (y o v)) := congrArg (P o q) (p3pp_seed_fixed o d2 v).symm
      _ = _ :=  (omegaHaarCompletion_reminimize_nested_up o _ _ hl _).trans (p3pp_seed_fixed o d2 v)
  obtain ⟨k,hk⟩ := p3cs_packet_shadow o d2 v x hx
  have hr : P o q (R o a x) = R o a x := by
    unfold omegaHaarCompletion_reflection
    rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_scale,
      hk,omegaHaarCompletion_reminimize_scale,hy,hh]
  change R o q (R o a (R o q (R o a (R o q x)))) = _
  rw [r234_reflection_fixed o q x hh,r234_reflection_fixed o q (R o a x) hr,
    omegaHaarCompletion_reflection_involution,r234_reflection_fixed o q x hh]

private theorem p3cs_neg_scale (g : Node) (x : H g) :
    omegaHaarCompletion_neg g x = sc g (-𝟙) x := by
  apply omegaHaarCompletion_pair_ext g
  intro z
  rw [omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_scale_right,neg_mul,one_mul]

theorem p3cs_transport_diff (t : TreeZ) (g : Node) (x z : H g) :
    U t g (subV g x z) = subV g (U t g x) (U t g z) := by
  unfold omegaHaarCompletion_difference
  rw [p3cs_neg_scale,p3sel_transport_add,p3sel_transport_scale,p3cs_neg_scale]

theorem p3cs_transport_reflect (t : TreeZ) (g : Node) (a : OmegaHaarAnchorIndex) (x : H g) :
    U t g (R g a x) = R g (r237TranslateAnchor (-t) a) (U t g x) := by
  unfold omegaHaarCompletion_reflection
  rw [p3cs_transport_diff,p3sel_transport_scale,p3sel_transport_covariant]

theorem p3cs_child_translate (o : Node) (t : TreeZ) (w v : W)
    (hr : omegaTranslate TreeN.zero t (root o w) = root o v)
    (c : Child (r248Arity TreeN.zero)) :
    omegaTranslate TreeN.zero t (root o (c::w)) = root o (c::v) := by
  change omegaTranslate TreeN.zero t (root o (appL [c] w)) = root o (appL [c] v)
  rw [omegaSelectedWordNode_appL,omegaSelectedWordNode_appL,r237_translate_selected,hr]

theorem p3cs_word_transport (o : Node) (t : TreeZ) (d n : TreeN) (w v : W) (x : H o)
    (hr : omegaTranslate TreeN.zero (-t) (root o w) = root o v) :
    U t o (p3pfWord o o d n w x) = p3pfWord o o d n v (U t o x) := by
  induction n generalizing w v x with
  | nil =>
    change U t o (R o (cut o d w) x) = R o (cut o d v) (U t o x)
    rw [p3cs_transport_reflect]
    have hc : r237TranslateAnchor (-t) (cut o d w) = cut o d v := by
      unfold r237TranslateAnchor
      rw [hr]
    rw [hc]
  | cons _ n ih =>
    simp only [p3pfWord, ih _ _ _ (p3cs_child_translate o (-t) w v hr lch),
      ih _ _ _ (p3cs_child_translate o (-t) w v hr rch)]

theorem p3cs_shell_transport (o : Node) (t : TreeZ) (w v : W) (x : H o)
    (hr : omegaTranslate TreeN.zero (-t) (root o w) = root o v) :
    U t o (p3cvShellWord o w x) = p3cvShellWord o v (U t o x) := by
  unfold p3cvShellWord
  simp only [p3cs_transport_reflect,r237TranslateAnchor]
  change R o ⟨omegaTranslate TreeN.zero (-t) (root o w),TreeN.zero⟩
    (R o ⟨omegaTranslate TreeN.zero (-t) (root o (lch::w)),TreeN.zero⟩
      (R o ⟨omegaTranslate TreeN.zero (-t) (root o (rch::w)),TreeN.zero⟩ (U t o x))) = _
  rw [hr,p3cs_child_translate o _ w v hr lch,p3cs_child_translate o _ w v hr rch]

theorem p3cs_T_transport (o : Node) (t : TreeZ) (w v : W) (x : H o)
    (hr : omegaTranslate TreeN.zero (-t) (root o w) = root o v) :
    U t o (p3cvT o w x) = p3cvT o v (U t o x) := by
  unfold p3cvT p3cvB p3cvAi
  simp only [p3cs_word_transport o t _ _ w v _ hr,p3cs_shell_transport o t w v _ hr]

theorem p3cs_full_packet_step (o : Node) (t : TreeZ) (w : W) (k m : TreeN)
    (hw : OmegaHaarAnchorLE (cut o d2 (p3ppSpine k w)) (cut o d4 w))
    (ha : omegaTranslate TreeN.zero (-t) (root o (p3ppSpine k w)) = root o (p3ppSpine m w))
    (hy : U t o (y o (p3ppSpine k w)) = y o (p3ppSpine m w))
    (hn : w ≠ p3ppSpine m w) :
    p3cvT o w (U t o (p3csW o w (p3cvT o (p3ppSpine k w) (y o (p3ppSpine k w))))) =
      p3cvT o (p3ppSpine m w) (y o (p3ppSpine m w)) := by
  rw [p3cs_W_packet o w _ _ (p3pp_emission_packet o _) hw,
    p3cs_T_transport o t _ _ _ ha,hy,p3pp_actual_converter_passes o w m hn]

local notation "J" => omegaHaarCompletion_rebase
local notation "rootMode" => (fun g t => J t g (p3daBinaryMode t []))

theorem p3cs_root_potential (g t v : Node) :
    (omegaHaarNamedEnergyCompletion_pinned g (rootMode g t)).potential v =
      TreeR.ofQ (r248Mode TreeN.zero t (r249Amplitude TreeN.zero p3daBinaryChild) v) +
        -TreeR.ofQ (r248Mode TreeN.zero t (r249Amplitude TreeN.zero p3daBinaryChild) g) := by
  change (omegaHaarNamedEnergyCompletion_pinned g
    (J t g (r228Block t ⟨t,TreeN.zero⟩ [] (r249Amplitude TreeN.zero p3daBinaryChild)))).potential v = _
  rw [omegaHaarCompletion_rebase_pinned,omegaPinnedRealRebase_potential,
    r248_root_pinned TreeN.zero t v _ (r249_amp_balanced _ _),
    r248_root_pinned TreeN.zero t g _ (r249_amp_balanced _ _)]

theorem p3cs_root_transport (k : TreeZ) (g t : Node) :
    p3selTransport k g (rootMode g t) = rootMode g (omegaTranslate TreeN.zero (-k) t) := by
  apply omegaHaarNamedEnergyCompletion_pinned_injective g
  apply omegaPinnedReal_ext
  intro v
  have hm (u : Node) : r248Mode TreeN.zero (omegaTranslate TreeN.zero (-k) t)
      (r249Amplitude TreeN.zero p3daBinaryChild) u =
      r248Mode TreeN.zero t (r249Amplitude TreeN.zero p3daBinaryChild) (omegaTranslate TreeN.zero k u) := by
    unfold r248Mode
    calc
      _ = omegaShiftedHaarMode (TreeN.succ TreeN.zero) (omegaTranslate TreeN.zero (-k) t)
        (omegaFiniteSectorAmplitudeExtend TreeN.zero (fun c => r249Amplitude TreeN.zero p3daBinaryChild c.idx))
        (omegaTranslate TreeN.zero (-k) (omegaTranslate TreeN.zero k u)) := by rw [omegaTranslate_inverse]
      _ = _ := r237_translate_shifted_mode (-k) _ t _ _
  rw [p3sel_transport_at,p3cs_root_potential,p3cs_root_potential,p3cs_root_potential,hm,hm,add_sub_add_right]


theorem p3cs_mode_transport (o : Node) (t : TreeZ) (w v : W)
    (hr : omegaTranslate TreeN.zero (-t) (root o w) = root o v) :
    U t o (y o w) = y o v := by
  calc
    _ = U t o (rootMode o (root o w)) :=
      congrArg (U t o) (p3de_binary_mode_reanchor o w)
    _ = rootMode o (root o v) := by
      rw [p3cs_root_transport, hr]
    _ = _ := (p3de_binary_mode_reanchor o v).symm

theorem p3cs_spine_succ (k : TreeN) (w : W) :
    p3ppSpine (TreeN.succ k) w = lch :: p3ppSpine k w := by
  induction k generalizing w with
  | nil => rfl
  | cons _ k ih =>
    change p3ppSpine (TreeN.succ k) (lch::w) = lch :: p3ppSpine k (lch::w)
    exact ih _

theorem p3cs_spine_root (o : Node) (k : TreeN) (w : W) (z : TreeZ)
    (hz : root o w = .spine z) : ∃ t : TreeZ, root o (p3ppSpine k w) = .spine t := by
  induction k generalizing w z with
  | nil => exact ⟨z,hz⟩
  | cons _ k ih =>
    have hh : root o (lch::w) = .spine (z+TreeZ.oneZ) := by
      rw [omegaSelectedWordNode_cons,hz]
      rfl
    exact ih (lch::w) _ hh

private theorem p3cs_spine_depth (k : TreeN) (w : W) :
    Word.depth (p3ppSpine k w) = k + Word.depth w := by
  induction k generalizing w with
  | nil => rfl
  | cons u k ih =>
    cases u
    change Word.depth (p3ppSpine k (lch::w)) = TreeN.succ k + Word.depth w
    rw [ih]
    change k + TreeN.succ (Word.depth w) = TreeN.succ k + Word.depth w
    rw [TreeN.add_succ, TreeN.succ_add]

theorem p3cs_spine_ne (k : TreeN) (w : W) : w ≠ p3ppSpine (TreeN.succ k) w := by
  intro h
  have hh := congrArg Word.depth h
  rw [p3cs_spine_depth] at hh
  have hc : TreeN.zero + Word.depth w = TreeN.succ k + Word.depth w := hh
  exact TreeN.succ_ne_zero k (TreeN.add_right_cancel hc).symm


local notation "emit" => ([lch,lch] : W)
local notation "oZ" => (fun z : TreeZ => (OmegaNode.spine z : Node))
local notation "Uf" => (-TreeZ.oneZ)

def p3csEmitted (z : TreeZ) (k : TreeN) : H (oZ z) :=
  p3cvT (oZ z) (p3ppSpine k emit) (y (oZ z) (p3ppSpine k emit))

def p3csStep (z : TreeZ) (x : H (oZ z)) : H (oZ z) :=
  p3cvT (oZ z) emit (U Uf (oZ z) (p3csW (oZ z) emit x))

theorem p3cs_actual_shift (z : TreeZ) (k : TreeN) :
    p3csStep z (p3csEmitted z k) = p3csEmitted z (TreeN.succ k) := by
  unfold p3csStep p3csEmitted
  have hw : OmegaHaarAnchorLE (cut (oZ z) d2 (p3ppSpine k emit)) (cut (oZ z) d4 emit) :=
    omegaHaarAnchorLE_trans _ _ _ (p3pp_spine_le (oZ z) d2 k emit)
      ⟨TreeN.le_add d2 d2,.origin⟩
  obtain ⟨l,hl⟩ := p3cs_spine_root (oZ z) k emit ((z+TreeZ.oneZ)+TreeZ.oneZ) rfl
  have ht : omegaTranslate TreeN.zero (-Uf) (root (oZ z) (p3ppSpine k emit)) =
      root (oZ z) (p3ppSpine (TreeN.succ k) emit) := by
    rw [neg_neg,p3cs_spine_succ,omegaSelectedWordNode_cons,hl]
    rfl
  exact p3cs_full_packet_step (oZ z) Uf emit k (TreeN.succ k) hw ht
    (p3cs_mode_transport (oZ z) Uf _ _ ht) (p3cs_spine_ne k emit)


theorem p3cs_T_passes_earlier (o : Node) (w : W) (k : TreeN)
    (hn : w ≠ p3ppSpine k w) :
    p3cvT o (p3ppSpine k w) (y o w) = y o w := by
  apply p3cv_word_passes
  · rw [omegaHaarCompletion_pair_comm]
    exact p3pp_packet_pair o _ k w _ _ hn (p3pp_seed_packet o _ w) (p3pp_axis_A o _)
  · rw [omegaHaarCompletion_pair_comm]
    exact p3pp_packet_pair o _ k w _ _ hn (p3pp_seed_packet o _ w) (p3pp_axis_B o _)

theorem p3cs_held_fixed (z : TreeZ) :
    p3cvT (oZ z) emit (y (oZ z) [lch]) = y (oZ z) [lch] :=
  p3cs_T_passes_earlier (oZ z) [lch] TreeN.one (p3cs_spine_ne TreeN.zero [lch])

theorem p3cs_line_add (o : Node) (a x v : H o) :
    p3cvLine o a (ad o x v) = ad o (p3cvLine o a x) (p3cvLine o a v) := by
  apply omegaHaarCompletion_pair_ext o
  intro z
  simp only [p3cv_line_pair,omegaHaarCompletion_pair_add_right,left_distrib,right_distrib,neg_add,add_add_add_comm]

theorem p3cs_line_scale (o : Node) (a x : H o) (k : TreeR QStar) :
    p3cvLine o a (sc o k x) = sc o k (p3cvLine o a x) := by
  apply omegaHaarCompletion_pair_ext o
  intro z
  simp only [p3cv_line_pair,omegaHaarCompletion_pair_scale_right,left_distrib,mul_neg,mul_left_comm,mul_assoc]

theorem p3cs_T_frame (o : Node) (w : W) (x v : H o) (a b : TreeR QStar) :
    p3cvT o w (r169Frame o x v a b) = r169Frame o (p3cvT o w x) (p3cvT o w v) a b := by
  simp only [p3cv_word_identified,r169Frame,p3cs_line_add,p3cs_line_scale]

theorem p3cs_charge_holding (z : TreeZ) (h : H (oZ z)) (a b : TreeR QStar)
    (hw : U Uf (oZ z) (p3csW (oZ z) emit h) =
      r169Frame (oZ z) (y (oZ z) [lch]) (y (oZ z) emit) a b) :
    p3csStep z h = r169Frame (oZ z) (y (oZ z) [lch]) (p3csEmitted z TreeN.zero) a b := by
  unfold p3csStep
  rw [hw,p3cs_T_frame,p3cs_held_fixed]
  rfl

theorem p3cs_T_pair (o : Node) (w : W) (x v : H o) :
    ip o (p3cvT o w x) (p3cvT o w v) = ip o x v := by
  unfold p3cvT p3cvShellWord p3cvB p3cvAi
  simp only [p3pf_word_pair,omegaHaarCompletion_reflection_pair]

theorem p3cs_emitted_unit (z : TreeZ) (k : TreeN) :
    ip (oZ z) (p3csEmitted z k) (p3csEmitted z k) = 𝟙 := by
  unfold p3csEmitted
  rw [p3cs_T_pair,p3da_binary_mode_unit]


theorem p3cs_step_pair (z : TreeZ) (x v : H (oZ z)) :
    ip (oZ z) (p3csStep z x) (p3csStep z v) = ip (oZ z) x v := by
  unfold p3csStep p3csW
  simp only [p3cs_T_pair,p3sel_transport_pair,omegaHaarCompletion_reflection_pair]

theorem p3cs_emitted_orthogonal (z : TreeZ) (i j : TreeN) (hn : i ≠ j) :
    ip (oZ z) (p3csEmitted z i) (p3csEmitted z j) = 𝟘 := by
  induction i generalizing j with
  | nil =>
    cases j with
    | nil => exact False.elim (hn rfl)
    | cons _ j =>
      exact p3pp_actual_emitted_orthogonal (oZ z) emit (TreeN.succ j) (p3cs_spine_ne j emit)
  | cons _ i ih =>
    cases j with
    | nil =>
      rw [omegaHaarCompletion_pair_comm]
      exact p3pp_actual_emitted_orthogonal (oZ z) emit (TreeN.succ i) (p3cs_spine_ne i emit)
    | cons _ j =>
      change ip (oZ z) (p3csEmitted z (TreeN.succ i)) (p3csEmitted z (TreeN.succ j)) = _
      rw [← p3cs_actual_shift,← p3cs_actual_shift,p3cs_step_pair]
      exact ih j (fun h => hn (congrArg TreeN.succ h))

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3cs_packet_cut
#print axioms LocalStar.Rootless.p3cs_packet_shadow
#print axioms LocalStar.Rootless.p3cs_W_packet
#print axioms LocalStar.Rootless.p3cs_transport_diff
#print axioms LocalStar.Rootless.p3cs_transport_reflect
#print axioms LocalStar.Rootless.p3cs_child_translate
#print axioms LocalStar.Rootless.p3cs_word_transport
#print axioms LocalStar.Rootless.p3cs_shell_transport
#print axioms LocalStar.Rootless.p3cs_T_transport
#print axioms LocalStar.Rootless.p3cs_full_packet_step
#print axioms LocalStar.Rootless.p3cs_root_potential
#print axioms LocalStar.Rootless.p3cs_root_transport
#print axioms LocalStar.Rootless.p3cs_mode_transport
#print axioms LocalStar.Rootless.p3cs_spine_succ
#print axioms LocalStar.Rootless.p3cs_spine_root
#print axioms LocalStar.Rootless.p3cs_spine_ne
#print axioms LocalStar.Rootless.p3cs_actual_shift
#print axioms LocalStar.Rootless.p3cs_T_passes_earlier
#print axioms LocalStar.Rootless.p3cs_held_fixed
#print axioms LocalStar.Rootless.p3cs_line_add
#print axioms LocalStar.Rootless.p3cs_line_scale
#print axioms LocalStar.Rootless.p3cs_T_frame
#print axioms LocalStar.Rootless.p3cs_charge_holding
#print axioms LocalStar.Rootless.p3cs_T_pair
#print axioms LocalStar.Rootless.p3cs_emitted_unit
#print axioms LocalStar.Rootless.p3cs_step_pair
#print axioms LocalStar.Rootless.p3cs_emitted_orthogonal
