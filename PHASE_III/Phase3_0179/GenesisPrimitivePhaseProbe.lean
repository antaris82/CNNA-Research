import Phase3_0179.GenesisRegionalSeparation
import Phase3_0108.NestedTail
import Phase3_0152.StrongPrimitiveSeed

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "B" => omegaHaarCompletion_pair
local notation "R" => omegaHaarCompletion_reflection
local notation "S" => omegaHaarCompletion_scale
local notation "A" => omegaHaarCompletion_add
local notation "c" => p3daBinaryChild
local notation "e" => p3daBinaryMode
local notation "Q" => (fun (v : N) (w : R248Word o) => r249Deep v o TreeN.one (c::c::w))
local notation "F" => (fun (v : N) (w : R248Word o) => r249Profile v o TreeN.one (TreeN.zero_le _) (c::c::w))
local notation "h" => (ofQ (omegaNoteDecay (s o) TreeN.one))
local notation "k" => (ofQ (r248CEnergy o TreeN.one))

private theorem ffProbe_projection_pair (p : N) (a : OmegaHaarAnchorIndex) (x y : H p) :
    B p x (P p a y) = B p (P p a x) (P p a y) := by
  calc
    _ = B p x (P p a (P p a y)) := by rw [omegaHaarCompletion_reminimize_idem p a y]
    _ = _ := (omegaHaarCompletion_reminimize_selfAdjoint p a x (P p a y)).symm

theorem ff_probe_adjacent_projection (v : N) (w : R248Word o) :
    P v (Q v w) (e v w) = S v h (F v w) ∧
    P v (Q v w) (e v (c::w)) = F v w := by
  have ha := r249_Q_ancestor v o TreeN.one (TreeN.zero_le _) [c] c w
    (r249Amplitude o c) (r249_amp_balanced o c)
  have hb := r249_Q_ancestor v o TreeN.one (TreeN.zero_le _) [] c (c::w)
    (r249Amplitude o c) (r249_amp_balanced o c)
  change P v (Q v w) (e v w) = S v
    (ofQ (r249Amplitude o c p3daBinaryChild.idx * omegaNoteDecay (s o) TreeN.one)) (F v w) at ha
  change P v (Q v w) (e v (c::w)) = S v
    (ofQ (r249Amplitude o c p3daBinaryChild.idx * omegaNoteDecay (s o) o)) (F v w) at hb
  rw [r249_amp_selected,one_mul] at ha
  rw [r249_amp_selected,one_mul,omegaNoteDecay_zero,ofQ_one,omegaHaarCompletion_scale_one] at hb
  exact ⟨ha,hb⟩

theorem ff_probe_adjacent_gram (v : N) (w : R248Word o) :
    B v (e v w) (P v (Q v w) (e v w)) = h*(h*k) ∧
    B v (e v w) (P v (Q v w) (e v (c::w))) = h*k := by
  obtain ⟨ha,hb⟩ := ff_probe_adjacent_projection v w
  constructor
  · rw [ffProbe_projection_pair v (Q v w) (e v w) (e v w)]
    simp only [ha,omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,r249_profile_self]
  · rw [ffProbe_projection_pair,ha,hb,omegaHaarCompletion_pair_scale_left,r249_profile_self]

theorem ff_probe_adjacent_reflection_pair (v : N) (w : R248Word o) :
    B v (e v w) (R v (Q v w) (e v w)) = omegaRealTwo*(h*(h*k)) + -𝟙 ∧
    B v (e v w) (R v (Q v w) (e v (c::w))) = omegaRealTwo*(h*k) := by
  obtain ⟨ha,hb⟩ := ff_probe_adjacent_gram v w
  have hw : w ≠ c::w := by
    intro he
    have hd := congrArg Word.depth he
    change Word.depth w = s (Word.depth w) at hd
    exact TreeN.lt_irrefl (s (Word.depth w)) (hd ▸ TreeN.lt_succ_self (Word.depth w))
  constructor
  · rw [omegaHaarCompletion_pair_reflection_right,ha,p3da_binary_mode_unit]
  · rw [omegaHaarCompletion_pair_reflection_right,hb,p3da_binary_mode_orth v w (c::w) hw,
      neg_zero,add_zero]

def ffRegionalPrimitiveProbe (j : TreeN) : OmegaHaarAnchorIndex :=
  Q ffRegionalSeparationSite.node (ffBufferWord o ffRegionalSeparationSite.out j).tail

theorem ff_probe_actual_site_pair (p : N) (j : TreeN) :
    B p (ffLateralOut p ffRegionalSeparationSite j)
      (R p (ffRegionalPrimitiveProbe j) (ffLateralOut p ffRegionalSeparationSite j)) =
        omegaRealTwo*(h*(h*k)) + -𝟙 ∧
    B p (ffLateralOut p ffRegionalSeparationSite j)
      (R p (ffRegionalPrimitiveProbe j) (ffLateralOut p ffRegionalSeparationSite (s j))) =
        omegaRealTwo*(h*k) := by
  let v := ffRegionalSeparationSite.node
  let w := (ffBufferWord o ffRegionalSeparationSite.out j).tail
  have ha := ff_probe_adjacent_reflection_pair v w
  constructor
  · change B p (omegaHaarCompletion_rebase v p (e v w))
      (R p (Q v w) (omegaHaarCompletion_rebase v p (e v w))) = _
    rw [← omegaHaarCompletion_reflection_rebase,r252_rebase_pair]
    exact ha.1
  · change B p (omegaHaarCompletion_rebase v p (e v w))
      (R p (Q v w) (omegaHaarCompletion_rebase v p (e v (c::w)))) = _
    rw [← omegaHaarCompletion_reflection_rebase,r252_rebase_pair]
    exact ha.2

theorem ff_probe_delayed_read (p : N) (n j : TreeN) (t : TreeR QStar) :
    B p (ffLateralOut p ffRegionalSeparationSite j)
      (R p (ffRegionalPrimitiveProbe j)
        (cnnaMemory_iter p (ffLateralLimit p ffRegionalSeparationSite false)
          (s (s j)+n) (ffDelayedPhase p ffRegionalSeparationSite n t))) =
      (omegaRealTwo*(h*(h*k)) + -𝟙) + t*(omegaRealTwo*(h*k)) := by
  rw [ff_delay_joins_original_input p ffRegionalSeparationSite n (s (s j)) t,
    ff_phase_capture_packet p ffRegionalSeparationSite j t]
  unfold ffPersistentPhasePacket
  let g := ffRegionalSeparationSite
  let x := ffLateralOut p g j
  let y := ffLateralOut p g (s j)
  let q := ffRegionalPrimitiveProbe j
  change B p x (R p q (A p x (S p t y))) = _
  rw [← omegaHaarCompletion_reflection_selfAdjoint p q x (A p x (S p t y)),
    omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_reflection_selfAdjoint p q x x,
    omegaHaarCompletion_reflection_selfAdjoint p q x y]
  have hx : B p x (R p q x) = omegaRealTwo*(h*(h*k)) + -𝟙 :=
    (ff_probe_actual_site_pair p j).1
  have hy : B p x (R p q y) = omegaRealTwo*(h*k) :=
    (ff_probe_actual_site_pair p j).2
  rw [hx,hy]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_probe_adjacent_projection
#print axioms LocalStar.Rootless.ff_probe_adjacent_gram
#print axioms LocalStar.Rootless.ff_probe_adjacent_reflection_pair
#print axioms LocalStar.Rootless.ffRegionalPrimitiveProbe
#print axioms LocalStar.Rootless.ff_probe_actual_site_pair

#print axioms LocalStar.Rootless.ff_probe_delayed_read
