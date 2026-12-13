import Phase3_0154.SharedRecordSideOrbit

open CSR CRing TField TreeR ListOps
namespace LocalStar.Rootless
open Energy FTree Ground

local notation "N" => OmegaNode TreeN.zero
local notation "oZ" => (fun z : TreeZ => (OmegaNode.spine z : N))
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "G" => omegaHaarCompletion_neg
local notation "lch" => p3daBinaryChild
local notation "rch" => cnnaBinaryOne
local notation "e" => p3daBinaryMode
local notation "r" => p3csEmitted
local notation "L" => p3csStep
local notation "emit" => ([lch,lch] : R248Word TreeN.zero)
local notation "U" => (fun z : TreeZ => p3selTransport (-TreeZ.oneZ) (oZ z))

set_option maxRecDepth 8000
set_option maxHeartbeats 350000

def ffDualRoute (o : N) : List OmegaHaarAnchorIndex :=
    ffHopCuts (p3exLeft o) true ++ (CNNAExterior.word.map (p3exCut o)).reverse

theorem ff_dual_route_count (o : N) : LocalStar.countL (ffDualRoute o) = (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))))) := by
    rfl

theorem ff_dual_route_left (o : N) : ∃ s : Bool,
    p3exRunCuts o (ffDualRoute o) (e o [lch]) = ffSigned o s (e o [rch,lch]) := by
    have hh := ff_chart_hop o o [lch] true
    simp only [ffModeAt,omegaHaarCompletion_rebase_id] at hh
    change p3exRunCuts o (ffHopCuts (p3exLeft o) true) (e o [lch]) =
        ffSigned o true (e o [rch,lch]) at hh
    have h := ff_word_spectator o o [] [rch,lch] CNNAExterior.word.reverse (Or.inr (by decide))
    simp only [ffModeAt,omegaHaarCompletion_rebase_id,List.map_reverse] at h
    obtain ⟨s,hs⟩ := h
    refine ⟨Bool.xor true s,?_⟩
    change p3exRunCuts o (CNNAExterior.word.map (p3exCut o)).reverse (e o [rch,lch]) = _ at hs
    rw [ffDualRoute,p3ex_run_append,hh,ffRunSign,hs]
    exact ffSignCompose o true s (e o [rch,lch])

theorem ff_dual_route_right (o : N) : ∃ s : Bool,
    p3exRunCuts o (ffDualRoute o) (e o [rch]) = ffSigned o s (e o [lch]) := by
    have h := ff_word_spectator o o [lch] [rch] CNNAExterior.descentRight
      (Or.inl (ff_incomparable_by_reverse _ _ (by decide) (by decide)))
    simp only [ffModeAt,omegaHaarCompletion_rebase_id] at h
    obtain ⟨s,hs⟩ := h
    refine ⟨Bool.xor s true,?_⟩
    change p3exRunCuts o (ffHopCuts (p3exLeft o) true) (e o [rch]) = _ at hs
    rw [ffDualRoute,p3ex_run_append,hs,ffRunSign,ff_capture_reverse_sibling]
    exact ffSignCompose o s true (e o [lch])

def ffDualCapture (z : TreeZ) (x : H (oZ z)) : H (oZ z) :=
    ffSharedCapture z (p3exRunCuts (oZ z) (ffDualRoute (oZ z)) x)

def ffDualMark (z : TreeZ) (b : Bool) (k : TreeN) : H (oZ z) :=
    if b then r z k else ffDualSide z k

theorem ff_dual_capture_pair (z : TreeZ) (x y : H (oZ z)) :
    B (oZ z) (ffDualCapture z x) (ffDualCapture z y) = B (oZ z) x y := by
    unfold ffDualCapture
    rw [ff_shared_capture_pair,ff_capture_run_pair]

private theorem ff_dual_capture_side_seed (z : TreeZ) :
    ffSharedCapture z (e (oZ z) [rch,lch]) = ffDualSide z TreeN.zero := by
    unfold ffSharedCapture
    have h := p3cs_child_translate (oZ z) TreeZ.oneZ [lch] emit (by rfl) rch
    have hu := p3cs_mode_transport (oZ z) (-TreeZ.oneZ) [rch,lch] [rch,lch,lch]
        (by rw [neg_neg]; exact h)
    rw [hu]
    apply ff_dual_converter_passes_binary
    intro h; cases h

theorem ff_dual_capture_sign (z : TreeZ) (b : Bool) (x : H (oZ z)) :
    ffSharedCapture z (ffSigned (oZ z) b x) =
        ffSigned (oZ z) b (ffSharedCapture z x) := by
    cases b
    · rfl
    · have h (y : H (oZ z)) : G (oZ z) y = omegaHaarCompletion_scale (oZ z) (-𝟙) y := by
        apply omegaHaarCompletion_pair_ext (oZ z)
        intro w
        rw [omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_scale_right,neg_mul,one_mul]
      change ffSharedCapture z (G (oZ z) x) = G (oZ z) (ffSharedCapture z x)
      rw [h,h]
      unfold ffSharedCapture
      rw [p3sel_transport_scale,p3cv_word_identified,p3cv_word_identified,p3cs_line_scale,p3cs_line_scale]

theorem ff_dual_capture_seed (z : TreeZ) (b : Bool) : ∃ s : Bool,
    ffDualCapture z (ffSharedMode (oZ z) b) = ffSigned (oZ z) s (ffDualMark z b TreeN.zero) := by
    cases b
    · obtain ⟨s,hs⟩ := ff_dual_route_left (oZ z)
      refine ⟨s,?_⟩
      have he : ffSharedMode (oZ z) false = e (oZ z) [lch] := rfl
      have hm : ffDualMark z false TreeN.zero = ffDualSide z TreeN.zero := by simp only [ffDualMark,Bool.false_eq_true,ite_false]
      rw [he,hm,ffDualCapture,hs,ff_dual_capture_sign,ff_dual_capture_side_seed]
    · obtain ⟨s,hs⟩ := ff_dual_route_right (oZ z)
      refine ⟨s,?_⟩
      have he : ffSharedMode (oZ z) true = e (oZ z) [rch] := rfl
      have hm : ffDualMark z true TreeN.zero = r z TreeN.zero := by simp only [ffDualMark,ite_true]
      rw [he,hm,ffDualCapture,hs,ff_dual_capture_sign,ff_shared_capture_seed]

theorem ff_dual_capture_word (z : TreeZ) (x : H (oZ z)) :
    p3cvEval (oZ z) (p3cvLetters (oZ z) emit)
      (U z (p3exRunCuts (oZ z) (ffDualRoute (oZ z)) x)) = ffDualCapture z x :=
    ff_shared_capture_word z _

theorem ff_dual_capture_count (z : TreeZ) :
    LocalStar.countL (ffDualRoute (oZ z)) + Word.depth (p3cvLetters (oZ z) emit) = (TreeN.succ (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))) := by
    rw [ff_dual_route_count,p3cv_letter_count] <;> rfl

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_dual_capture_seed
#print axioms LocalStar.Rootless.ff_dual_capture_pair
#print axioms LocalStar.Rootless.ff_dual_capture_word
#print axioms LocalStar.Rootless.ff_dual_capture_count
