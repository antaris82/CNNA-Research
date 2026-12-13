import Phase3_0154.SharedRecordCapture
import Phase3_0154.ExteriorPacketExample

open CSR CRing TField TreeR ListOps
namespace LocalStar.Rootless
open Energy FTree Ground

local notation "N" => OmegaNode TreeN.zero
local notation "oZ" => (fun z : TreeZ => (OmegaNode.spine z : N))
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "J" => omegaHaarCompletion_rebase
local notation "G" => omegaHaarCompletion_neg
local notation "lch" => p3daBinaryChild
local notation "rch" => cnnaBinaryOne
local notation "e" => p3daBinaryMode
local notation "r" => p3csEmitted
local notation "L" => p3csStep

def ffCaptureRoute (o : N) : List OmegaHaarAnchorIndex :=
    ffDescentCuts (p3exLeft o) ++ (CNNAExterior.word.map (p3exCut o)).reverse

theorem ff_capture_route_count (o : N) : LocalStar.countL (ffCaptureRoute o) = (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.two * TreeN.two))))))) := by
    rfl

theorem ff_capture_run_pair (o : N) (cuts : List OmegaHaarAnchorIndex) (x y : H o) :
    B o (p3exRunCuts o cuts x) (p3exRunCuts o cuts y) = B o x y := by
    induction cuts generalizing x y with
    | nil => rfl
    | cons a cuts ih =>
        change B o (p3exRunCuts o cuts (omegaHaarCompletion_reflection o a x))
          (p3exRunCuts o cuts (omegaHaarCompletion_reflection o a y)) = _
        rw [ih,omegaHaarCompletion_reflection_pair]

theorem ff_capture_descends (o : N) :
    p3exRunCuts o (ffDescentCuts (p3exLeft o)) (e o [lch]) = e o [lch,lch] := by
    let t := p3exLeft o
    have ht : p3exRunCuts o (ffDescentCuts t) (J t o (e t [])) = J t o (e t [lch]) := by
        rw [← p3ex_run_rebase,ff_descent_cuts]
    have h₁ := p3ex_mode_reanchor o o [lch]
    have h₂ := p3ex_mode_reanchor o o [lch,lch]
    rw [omegaHaarCompletion_rebase_id] at h₁ h₂
    have h₃ := p3ex_mode_reanchor t o [lch]
    exact (congrArg (p3exRunCuts o (ffDescentCuts t)) h₁).trans (ht.trans (h₃.trans h₂.symm))

theorem ff_capture_reverse_sibling (o : N) :
    p3exRunCuts o (CNNAExterior.word.map (p3exCut o)).reverse (e o [rch]) = G o (e o [lch]) := by
    let w := CNNAExterior.word.map (p3exCut o)
    have h : p3exRunCuts o w (e o [lch]) = G o (e o [rch]) := by
        unfold w p3exRunCuts p3psWord
        rw [List.foldl_map]
        exact ff_actual_sibling o
    have h₁ := ff_run_inverse o w (e o [lch])
    rw [h] at h₁
    change p3exRunCuts o w.reverse (ffSigned o true (e o [rch])) = _ at h₁
    rw [ffRunSign] at h₁
    have h₂ := congrArg (ffSigned o true) h₁
    rw [ffSignCompose] at h₂
    exact h₂

theorem ff_capture_route_left (o : N) : ∃ s : Bool,
    p3exRunCuts o (ffCaptureRoute o) (e o [lch]) = ffSigned o s (e o [lch,lch]) := by
    rw [ffCaptureRoute,p3ex_run_append,ff_capture_descends,← List.map_reverse]
    have h := ff_word_spectator o o [] [lch,lch] CNNAExterior.word.reverse (Or.inr (by decide))
    simp only [ffModeAt,omegaHaarCompletion_rebase_id] at h
    exact h

theorem ff_capture_route_right (o : N) : ∃ s : Bool,
    p3exRunCuts o (ffCaptureRoute o) (e o [rch]) = ffSigned o s (e o [lch]) := by
    have h := ff_word_spectator o o [lch] [rch] CNNAExterior.descent
      (Or.inl (ff_incomparable_by_reverse _ _ (by decide) (by decide)))
    simp only [ffModeAt,omegaHaarCompletion_rebase_id] at h
    obtain ⟨s,hs⟩ := h
    refine ⟨Bool.xor s true,?_⟩
    rw [ffCaptureRoute,p3ex_run_append]
    change p3exRunCuts o (CNNAExterior.word.map (p3exCut o)).reverse
      (p3exRunCuts o (CNNAExterior.descent.map (p3exCut (p3exLeft o))) (e o [rch])) = _
    change p3exRunCuts o (CNNAExterior.descent.map (p3exCut (p3exLeft o))) (e o [rch]) = _ at hs
    rw [hs,ffRunSign,ff_capture_reverse_sibling]
    exact ffSignCompose o s true (e o [lch])

def ffCaptureTwo (z : TreeZ) (x : H (oZ z)) : H (oZ z) :=
    p3cvT (oZ z) [lch,lch]
      (p3cvT (oZ z) [lch,lch,lch]
        (p3selTransport (-TreeZ.oneZ) (oZ z) (p3exRunCuts (oZ z) (ffCaptureRoute (oZ z)) x)))

theorem ff_capture_two_pair (z : TreeZ) (x y : H (oZ z)) :
    B (oZ z) (ffCaptureTwo z x) (ffCaptureTwo z y) = B (oZ z) x y := by
    unfold ffCaptureTwo
    rw [p3cs_T_pair,p3cs_T_pair,p3sel_transport_pair,ff_capture_run_pair]

local notation "tC" => (fun z : TreeZ => p3cvT (oZ z) [lch,lch])
local notation "tD" => (fun z : TreeZ => p3cvT (oZ z) [lch,lch,lch])
local notation "U" => (fun z : TreeZ => p3selTransport (-TreeZ.oneZ) (oZ z))

private theorem ff_capture_lane_right (z : TreeZ) :
    tC z (tD z (U z (e (oZ z) [lch]))) = r z TreeN.zero := by
    have h := p3cs_mode_transport (oZ z) (-TreeZ.oneZ) [lch] [lch,lch] (by rw [neg_neg]; rfl)
    change tC z (tD z (p3selTransport (-TreeZ.oneZ) (oZ z) (e (oZ z) [lch]))) = _
    rw [h]
    have h₁ := p3cs_T_passes_earlier (oZ z) [lch,lch] TreeN.one (p3cs_spine_ne TreeN.zero [lch,lch])
    change p3cvT (oZ z) [lch,lch,lch] (e (oZ z) [lch,lch]) = _ at h₁
    change tC z (p3cvT (oZ z) [lch,lch,lch] (e (oZ z) [lch,lch])) = _
    rw [h₁]
    rfl

private theorem ff_capture_lane_left (z : TreeZ) :
    tC z (tD z (U z (e (oZ z) [lch,lch]))) = r z TreeN.one := by
    have h := p3cs_mode_transport (oZ z) (-TreeZ.oneZ) [lch,lch] [lch,lch,lch] (by rw [neg_neg]; rfl)
    change tC z (tD z (p3selTransport (-TreeZ.oneZ) (oZ z) (e (oZ z) [lch,lch]))) = _
    rw [h]
    exact p3pp_actual_converter_passes (oZ z) [lch,lch] TreeN.one (p3cs_spine_ne TreeN.zero [lch,lch])
set_option maxRecDepth 4096 in
private theorem ff_capture_tail_signed (z : TreeZ) (x : H (oZ z)) (s : Bool) :
    tC z (tD z (U z (ffSigned (oZ z) s x))) =
      ffSigned (oZ z) s (tC z (tD z (U z x))) := by
    cases s
    · rfl
    · have h (y : H (oZ z)) : G (oZ z) y = omegaHaarCompletion_scale (oZ z) (-𝟙) y := by
        apply omegaHaarCompletion_pair_ext (oZ z)
        intro w
        rw [omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_scale_right,neg_mul,one_mul]
      change tC z (tD z (U z (G (oZ z) x))) = G (oZ z) (tC z (tD z (U z x)))
      have ht (w : R248Word TreeN.zero) (y : H (oZ z)) :
          p3cvT (oZ z) w (omegaHaarCompletion_scale (oZ z) (-𝟙) y) =
            omegaHaarCompletion_scale (oZ z) (-𝟙) (p3cvT (oZ z) w y) := by
        rw [p3cv_word_identified,p3cv_word_identified,p3cs_line_scale,p3cs_line_scale]
      have hU : U z (G (oZ z) x) = omegaHaarCompletion_scale (oZ z) (-𝟙) (U z x) := by
          change p3selTransport (-TreeZ.oneZ) (oZ z) (G (oZ z) x) = _
          rw [h,p3sel_transport_scale]
      rw [hU,h]
      change p3cvT (oZ z) [lch,lch] (p3cvT (oZ z) [lch,lch,lch]
        (omegaHaarCompletion_scale (oZ z) (-𝟙) (U z x))) = _
      rw [ht,ht]

def ffCaptureSlot : Bool → TreeN
    | true => TreeN.zero
    | false => TreeN.one

theorem ff_capture_two_seed (z : TreeZ) (b : Bool) : ∃ s : Bool,
    ffCaptureTwo z (ffSharedMode (oZ z) b) = ffSigned (oZ z) s (r z (ffCaptureSlot b)) := by
    cases b
    · obtain ⟨s,h⟩ := ff_capture_route_left (oZ z)
      refine ⟨s,?_⟩
      change tC z (tD z (U z (p3exRunCuts (oZ z) (ffCaptureRoute (oZ z)) (e (oZ z) [lch])))) = _
      rw [h,ff_capture_tail_signed,ff_capture_lane_left]
      rfl
    · obtain ⟨s,h⟩ := ff_capture_route_right (oZ z)
      refine ⟨s,?_⟩
      change tC z (tD z (U z (p3exRunCuts (oZ z) (ffCaptureRoute (oZ z)) (e (oZ z) [rch])))) = _
      rw [h,ff_capture_tail_signed,ff_capture_lane_right]
      rfl

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_capture_route_count
#print axioms LocalStar.Rootless.ff_capture_two_pair
#print axioms LocalStar.Rootless.ff_capture_two_seed
