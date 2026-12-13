import Phase3_0154.SharedRecordDualCapture
import Phase3_0154.ExteriorWordBridge
import Rootless_Global.G705HaarRegionalAlgebraNet

open CSR CRing TField TreeR ListOps
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "W" => R248Word TreeN.zero
local notation "oZ" => (fun z : TreeZ => (OmegaNode.spine z : N))
local notation "P" => omegaHaarCompletion_reminimize
local notation "R" => omegaHaarCompletion_reflection
local notation "B" => omegaHaarCompletion_pair
local notation "G" => omegaHaarCompletion_neg
local notation "S" => omegaHaarCompletion_scale
local notation "e" => p3daBinaryMode
local notation "r" => p3csEmitted
local notation "lch" => p3daBinaryChild
local notation "rch" => cnnaBinaryOne
local notation "d2" => TreeN.two
local notation "cut" => (fun o d w => r249Deep o TreeN.zero d w)
local notation "base" => (fun o => r249Base o TreeN.zero)
local notation "tail" => (fun k => p3ppSpine k [lch,lch,lch])

private theorem ff_aut_narrow (o : N) (w : W) :
    OmegaHaarAnchorLE (cut o TreeN.zero w) (cut o d2 w) :=
  ⟨TreeN.zero_le _, .origin⟩

private theorem ff_aut_chain (o : N) (d k : TreeN) :
    OmegaHaarAnchorLE (cut o d (tail k)) (cut o d [lch,lch,lch]) ∧
    OmegaHaarAnchorLE (cut o d (tail k)) (cut o d [lch,lch]) ∧
    OmegaHaarAnchorLE (cut o d (tail k)) (cut o d [lch]) ∧
    OmegaHaarAnchorLE (cut o d (tail k)) (cut o d []) := by
  have h3 := p3pp_spine_le o d k [lch,lch,lch]
  have h2 := omegaHaarAnchorLE_trans _ _ _ h3 (p3pf_child_le o d [lch,lch] lch)
  have h1 := omegaHaarAnchorLE_trans _ _ _ h2 (p3pf_child_le o d [lch] lch)
  have h0 := omegaHaarAnchorLE_trans _ _ _ h1 (p3pf_child_le o d [] lch)
  exact ⟨h3,h2,h1,h0⟩

private theorem ff_aut_packet_fixed (o : N) (w : W) (x : H o) (a : OmegaHaarAnchorIndex)
    (hx : P3ppPacket o d2 w x) (h : OmegaHaarAnchorLE (cut o d2 w) a) :
    R o a x = x := by
  apply r234_reflection_fixed
  have hh := omegaHaarCompletion_reminimize_nested_up o _ _ h x
  rw [p3cs_packet_cut o d2 w x hx] at hh
  exact hh

private theorem ff_aut_packet_dark (o : N) (w : W) (x : H o) (a : OmegaHaarAnchorIndex)
    (hx : P3ppPacket o d2 w x) (h : R251EdgeDisjoint a (cut o d2 w)) :
    R o a x = G o x := by
  apply r234_reflection_zero_mode
  have hh := omegaHaarCompletion_reminimize_disjoint_zero o a (cut o d2 w) x h
  rw [p3cs_packet_cut o d2 w x hx] at hh
  exact hh

private theorem ff_aut_packet_binary (o : N) (w v : W) (x : H o)
    (hx : P3ppPacket o d2 w x)
    (h : OmegaHaarAnchorLE (cut o TreeN.zero w) (cut o TreeN.zero v))
    (hb : OmegaHaarAnchorLE (cut o TreeN.zero v) (base o)) :
    R o (cut o TreeN.zero v) x = R o (base o) x := by
  obtain ⟨s,hs⟩ := p3cs_packet_shadow o d2 w x hx
  have hy := omegaHaarCompletion_reminimize_nested_up o _ _ h (e o w)
  rw [p3pp_seed_fixed o TreeN.zero w] at hy
  have hv : P o (cut o TreeN.zero v) x = P o (base o) x := by
    calc
      _ = P o (cut o TreeN.zero v) (P o (base o) x) :=
        (omegaHaarCompletion_reminimize_nested_down o _ _ hb x).symm
      _ = P o (cut o TreeN.zero v) (S o s (e o w)) := congrArg (P o (cut o TreeN.zero v)) hs
      _ = S o s (e o w) := by rw [omegaHaarCompletion_reminimize_scale,hy]
      _ = _ := hs.symm
  unfold omegaHaarCompletion_reflection
  rw [hv]

private theorem ff_aut_base_packet (o : N) (w : W) (x : H o) (hx : P3ppPacket o d2 w x) :
    P3ppPacket o d2 w (R o (base o) x) := by
  obtain ⟨s,hs⟩ := p3cs_packet_shadow o d2 w x hx
  unfold omegaHaarCompletion_reflection
  rw [hs]
  exact p3pp_packet_diff o d2 w _ _ (.scale _ (.scale _ (p3pp_seed_packet o d2 w))) hx

private theorem ff_aut_neg_packet (o : N) (w : W) (x : H o) (hx : P3ppPacket o d2 w x) :
    P3ppPacket o d2 w (G o x) := by
  have hn : G o x = S o (-𝟙) x := by
    apply omegaHaarCompletion_pair_ext o
    intro y
    rw [omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_scale_right,neg_mul,one_mul]
  rw [hn]
  exact .scale _ hx

def ffAutLetterBits : CNNAExterior.Letter → Bool × Bool
    | .base => (true,false)
    | .childL => (true,false)
    | .childR => (false,true)
    | .outerL => (false,false)
    | .outerR => (false,true)

def ffAutBits : List CNNAExterior.Letter → Bool × Bool
    | [] => (false,false)
    | g::gs => (Bool.xor (ffAutLetterBits g).1 (ffAutBits gs).1,
                Bool.xor (ffAutLetterBits g).2 (ffAutBits gs).2)

def ffAutAct (o : N) (a : Bool × Bool) (x : H o) : H o :=
    ffSigned o a.2 (if a.1 then R o (base o) x else x)

private theorem ff_aut_act_packet (o : N) (w : W) (x : H o) (a : Bool × Bool)
    (hx : P3ppPacket o d2 w x) : P3ppPacket o d2 w (ffAutAct o a x) := by
  obtain ⟨u,v⟩ := a
  cases u <;> cases v
  · exact hx
  · exact ff_aut_neg_packet o w x hx
  · exact ff_aut_base_packet o w x hx
  · exact ff_aut_neg_packet o w _ (ff_aut_base_packet o w x hx)

private theorem ff_aut_act_comp (o : N) (a b : Bool × Bool) (x : H o) :
    ffAutAct o b (ffAutAct o a x) = ffAutAct o (Bool.xor a.1 b.1,Bool.xor a.2 b.2) x := by
  obtain ⟨u,v⟩ := a
  obtain ⟨s,t⟩ := b
  have hn (y : H o) : R o (base o) (G o y) = G o (R o (base o) y) :=
    ffRunNeg o [base o] y
  cases u <;> cases v <;> cases s <;> cases t <;>
    simp only [ffAutAct,ffSigned,Bool.false_xor,Bool.true_xor,Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_false,ite_true,hn,
      r247_neg_neg,omegaHaarCompletion_reflection_involution]

private theorem ff_aut_anchored_letter (o : N) (w : W)
    (all : ∀ d : TreeN, OmegaHaarAnchorLE (cut o d w) (cut o d [lch,lch,lch]))
    (side : Bool) (g : CNNAExterior.Letter)
    (x : H o) (hx : P3ppPacket o d2 w x) :
    R o (p3exCut (if side then p3exLeft o else o) g) x = ffAutAct o (ffAutLetterBits g) x := by
  have q3 := all d2
  have q2 := omegaHaarAnchorLE_trans _ _ _ q3 (p3pf_child_le o d2 [lch,lch] lch)
  have q1 := omegaHaarAnchorLE_trans _ _ _ q2 (p3pf_child_le o d2 [lch] lch)
  have b2 := omegaHaarAnchorLE_trans _ _ _ (all TreeN.zero) (p3pf_child_le o TreeN.zero [lch,lch] lch)
  have b1 := omegaHaarAnchorLE_trans _ _ _ b2 (p3pf_child_le o TreeN.zero [lch] lch)
  have h1 := p3pf_child_le o TreeN.zero [] lch
  have h2 := omegaHaarAnchorLE_trans _ _ _ (p3pf_child_le o TreeN.zero [lch] lch) h1
  have dj0 := p3pf_child_disjoint o d2 [] rch lch (Ne.symm p3pf_children_ne)
  have dj1 := p3pf_child_disjoint o d2 [lch] rch lch (Ne.symm p3pf_children_ne)
  cases side <;> cases g
  · rfl
  · exact ff_aut_packet_binary o _ [lch] x hx b1 h1
  · exact ff_aut_packet_dark o _ x _ hx (r185AnchorDisjoint_down _ _ _ _ (ff_aut_narrow o [rch]) q1 dj0)
  · exact ff_aut_packet_fixed o _ x _ hx q2
  · exact ff_aut_packet_dark o _ x _ hx (r185AnchorDisjoint_down _ _ _ _ (p3pf_child_le o d2 [rch] lch) q1 dj0)
  · exact ff_aut_packet_binary o _ [lch] x hx b1 h1
  · exact ff_aut_packet_binary o _ [lch,lch] x hx b2 h2
  · exact ff_aut_packet_dark o _ x _ hx (r185AnchorDisjoint_down _ _ _ _ (ff_aut_narrow o [rch,lch]) q2 dj1)
  · exact ff_aut_packet_fixed o _ x _ hx q3
  · exact ff_aut_packet_dark o _ x _ hx (r185AnchorDisjoint_down _ _ _ _ (p3pf_child_le o d2 [rch,lch] lch) q2 dj1)

theorem ff_aut_anchored_word (o : N) (w : W)
    (all : ∀ d : TreeN, OmegaHaarAnchorLE (cut o d w) (cut o d [lch,lch,lch]))
    (side : Bool) (gs : List CNNAExterior.Letter)
    (x : H o) (hx : P3ppPacket o d2 w x) :
    p3exRunCuts o (gs.map (p3exCut (if side then p3exLeft o else o))) x = ffAutAct o (ffAutBits gs) x := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    change p3exRunCuts o (gs.map (p3exCut (if side then p3exLeft o else o)))
      (R o (p3exCut (if side then p3exLeft o else o) g) x) = _
    rw [ff_aut_anchored_letter o w all side g x hx]
    rw [ih _ (ff_aut_act_packet o _ x _ hx),ff_aut_act_comp] <;> rfl

theorem ff_aut_packet_word (o : N) (k : TreeN) (side : Bool) (gs : List CNNAExterior.Letter)
    (x : H o) (hx : P3ppPacket o d2 (tail k) x) :
    p3exRunCuts o (gs.map (p3exCut (if side then p3exLeft o else o))) x = ffAutAct o (ffAutBits gs) x :=
  ff_aut_anchored_word o (tail k) (fun d => (ff_aut_chain o d k).1) side gs x hx

theorem ff_aut_capture_route_tail (o : N) (k : TreeN) (x : H o)
    (hx : P3ppPacket o d2 (tail k) x) :
    p3exRunCuts o (ffCaptureRoute o) (p3exActualWord o ffSharedWord x) = x := by
  rw [p3ex_actual_word_existing,ffCaptureRoute,p3ex_run_append,← List.map_reverse]
  change p3exRunCuts o (CNNAExterior.word.reverse.map (p3exCut o))
    (p3exRunCuts o (CNNAExterior.descent.map (p3exCut (p3exLeft o)))
      (p3exRunCuts o (ffSharedWord.map (p3exCut o)) x)) = x
  have h1 := ff_aut_packet_word o k false ffSharedWord x hx
  change p3exRunCuts o (ffSharedWord.map (p3exCut o)) x = ffAutAct o (ffAutBits ffSharedWord) x at h1
  rw [h1]
  have hx1 := ff_aut_act_packet o (tail k) x (ffAutBits ffSharedWord) hx
  have h2 := ff_aut_packet_word o k true CNNAExterior.descent _ hx1
  change p3exRunCuts o (CNNAExterior.descent.map (p3exCut (p3exLeft o))) _ = _ at h2
  rw [h2]
  have hx2 := ff_aut_act_packet o (tail k) _ (ffAutBits CNNAExterior.descent) hx1
  have h3 := ff_aut_packet_word o k false CNNAExterior.word.reverse _ hx2
  change p3exRunCuts o (CNNAExterior.word.reverse.map (p3exCut o)) _ = _ at h3
  rw [h3,ff_aut_act_comp,ff_aut_act_comp] <;> rfl

theorem ff_aut_dual_route_tail (o : N) (w : W)
    (all : ∀ d : TreeN, OmegaHaarAnchorLE (cut o d w) (cut o d [lch,lch,lch]))
    (x : H o) (hx : P3ppPacket o d2 w x) :
    R o (base o) (p3exRunCuts o (ffDualRoute o) (p3exActualWord o ffSharedWord x)) = G o x := by
  rw [p3ex_actual_word_existing,ffDualRoute,p3ex_run_append,← List.map_reverse]
  change R o (base o) (p3exRunCuts o (CNNAExterior.word.reverse.map (p3exCut o))
    (p3exRunCuts o (CNNAExterior.descentRight.map (p3exCut (p3exLeft o)))
      (p3exRunCuts o (ffSharedWord.map (p3exCut o)) x))) = _
  have h1 := ff_aut_anchored_word o w all false ffSharedWord x hx
  change p3exRunCuts o (ffSharedWord.map (p3exCut o)) x = ffAutAct o (ffAutBits ffSharedWord) x at h1
  rw [h1]
  have hx1 := ff_aut_act_packet o w x (ffAutBits ffSharedWord) hx
  have h2 := ff_aut_anchored_word o w all true CNNAExterior.descentRight _ hx1
  change p3exRunCuts o (CNNAExterior.descentRight.map (p3exCut (p3exLeft o))) _ = _ at h2
  rw [h2]
  have hx2 := ff_aut_act_packet o w _ (ffAutBits CNNAExterior.descentRight) hx1
  have h3 := ff_aut_anchored_word o w all false CNNAExterior.word.reverse _ hx2
  change p3exRunCuts o (CNNAExterior.word.reverse.map (p3exCut o)) _ = _ at h3
  rw [h3,ff_aut_act_comp,ff_aut_act_comp]
  change R o (base o) (G o (R o (base o) x)) = G o x
  have hn : R o (base o) (G o (R o (base o) x)) = G o (R o (base o) (R o (base o) x)) :=
    ffRunNeg o [base o] (R o (base o) x)
  rw [hn,omegaHaarCompletion_reflection_involution]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_aut_packet_word
#print axioms LocalStar.Rootless.ff_aut_capture_route_tail

#print axioms LocalStar.Rootless.ff_aut_dual_route_tail
