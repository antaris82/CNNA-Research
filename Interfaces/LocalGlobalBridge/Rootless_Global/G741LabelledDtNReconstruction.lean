import Rootless_Global.G740LabelledHullRealization
import LocalStar.TreeStars
import LocalStar.Embedding

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

def r197LabelDtN {ι : Type} (a : ι) (L : List ι) (ha : InL a L)
    (f : ι → OmegaNode TreeN.zero) (s t : ι) : QStar :=
  omegaFiniteDtNMatrix (f a) (mapL f L) (inL_mapL f ha) (f s) (f t)

def r197LabelGreen {ι : Type} (a : ι) (f : ι → OmegaNode TreeN.zero) (s t : ι) : QStar :=
  omegaGreenUnitColumn (f a) (f s) (f t)

private theorem r197Impulse_label {ι : Type} [DecidableEq ι]
    (f : ι → OmegaNode TreeN.zero) (hf : Function.Injective f) (s t : ι) :
    omegaTerminalImpulse (f s) (f t) = pt s t := by
  by_cases h : t = s
  · subst t
    rw [omegaTerminalImpulse_self, pt_self]
  · rw [omegaTerminalImpulse_other _ _ (fun e => h (hf e)), pt_ne h]

def r197TransportTrace {ι : Type} (L : List ι) (f : ι → OmegaNode TreeN.zero)
    (u : ι → QStar) (x : OmegaNode TreeN.zero) : QStar :=
  sumL L (fun j => u j * omegaTerminalImpulse (f j) x)

theorem r197TransportTrace_eval {ι : Type} [DecidableEq ι] (L : List ι) (hn : NodupL L)
    (f : ι → OmegaNode TreeN.zero) (hf : Function.Injective f) (u : ι → QStar)
    (i : ι) (hi : InL i L) : r197TransportTrace L f u (f i) = u i := by
  unfold r197TransportTrace
  calc
    sumL L (fun j => u j * omegaTerminalImpulse (f j) (f i)) =
        sumL L (fun j => u j * pt i j) := by
      apply sumL_congr
      intro j _
      rw [r197Impulse_label f hf j i, pt_comm j i]
    _ = u i := sumL_mul_pt hn hi u

theorem r197LabelDtN_symm {ι : Type} (a : ι) (L : List ι) (ha : InL a L)
    (f : ι → OmegaNode TreeN.zero) (s t : ι) (hs : InL s L) (ht : InL t L) :
    r197LabelDtN a L ha f s t = r197LabelDtN a L ha f t s :=
  omegaFiniteDtNMatrix_symmetric (f a) (mapL f L) (inL_mapL f ha) (f s) (f t)
    (inL_mapL f hs) (inL_mapL f ht)

theorem r197LabelGreen_action {ι : Type} [DecidableEq ι] (a : ι) (L : List ι)
    (ha : InL a L) (hn : NodupL L) (f : ι → OmegaNode TreeN.zero)
    (hf : Function.Injective f) (s t : ι) (hs : InL s L) (ht : t ≠ a) :
    sumL L (fun v => r197LabelGreen a f s v * r197LabelDtN a L ha f v t) = pt t s := by
  by_cases hsa : s = a
  · subst s
    rw [pt_ne (Ne.symm ht)]
    apply sumL_eq_zero
    intro v _
    unfold r197LabelGreen
    rw [omegaGreenUnitColumn_self_zero, zero_mul]
  · calc
      _ = sumL (mapL f L) (fun v => omegaGreenUnitColumn (f a) (f s) v *
          omegaFiniteDtNMatrix (f a) (mapL f L) (inL_mapL f ha) v (f t)) :=
        (FTree.sumL_mapL f L _).symm
      _ = omegaTerminalImpulse (f s) (f t) :=
        r190DtN_green_column_action (f a) (f s) (mapL f L) (inL_mapL f ha)
          (nodup_mapL_inj f (fun _ _ h => hf h) L hn) (inL_mapL f hs)
          (fun e => hsa (hf e.symm)) (f t) (fun e => ht (hf e))
      _ = pt t s := by rw [r197Impulse_label f hf s t, pt_comm s t]

theorem r197DtN_agreement_green {ι : Type} [DecidableEq ι] (a : ι) (L : List ι)
    (ha : InL a L) (hn : NodupL L) (f g : ι → OmegaNode TreeN.zero)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hD : ∀ s t, InL s L → InL t L → r197LabelDtN a L ha f s t = r197LabelDtN a L ha g s t)
    (s t : ι) (hs : InL s L) (ht : InL t L) : r197LabelGreen a f s t = r197LabelGreen a g s t := by
  by_cases hsa : s = a
  · subst s
    unfold r197LabelGreen
    rw [omegaGreenUnitColumn_self_zero, omegaGreenUnitColumn_self_zero]
  · let H := r197TransportTrace L g (r197LabelGreen a f s)
    have hH : ∀ i, InL i L → H (g i) = r197LabelGreen a f s i :=
      fun i hi => r197TransportTrace_eval L hn g hg _ i hi
    have hHa : H (g a) = 𝟘 := (hH a ha).trans (r190Green_anchor_zero (f a) (f s))
    have hmat : ∀ w, InL w (mapL g L) → w ≠ g a →
        sumL (mapL g L) (fun v => H v * omegaFiniteDtNMatrix (g a) (mapL g L)
          (inL_mapL g ha) v w) = omegaTerminalImpulse (g s) w := by
      intro w hw hwa
      obtain ⟨j,hj,he⟩ := inL_mapL_inv hw
      subst w
      have hja : j ≠ a := fun e => hwa (congrArg g e)
      calc
        _ = sumL L (fun v => H (g v) * r197LabelDtN a L ha g v j) :=
          FTree.sumL_mapL g L _
        _ = sumL L (fun v => r197LabelGreen a f s v * r197LabelDtN a L ha f v j) := by
          apply sumL_congr
          intro v hv
          rw [hH v hv, hD v j hv hj]
        _ = pt j s := r197LabelGreen_action a L ha hn f hf s j hs hja
        _ = omegaTerminalImpulse (g s) (g j) := by rw [r197Impulse_label g hg s j, pt_comm s j]
    have h := r190DtN_green_column_unique (g a) (g s) (mapL g L) (inL_mapL g ha)
      (nodup_mapL_inj g (fun _ _ e => hg e) L hn) (inL_mapL g hs)
      (fun e => hsa (hg e.symm)) H hHa hmat (g t) (inL_mapL g ht)
    exact (hH t ht).symm.trans h

theorem r197DtN_agreement_common_counts {ι : Type} [DecidableEq ι] (a : ι) (L : List ι)
    (ha : InL a L) (hn : NodupL L) (f g : ι → OmegaNode TreeN.zero)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hD : ∀ s t, InL s L → InL t L → r197LabelDtN a L ha f s t = r197LabelDtN a L ha g s t)
    (s t : ι) (hs : InL s L) (ht : InL t L) :
    r190CommonAnchorEdges (f a) (f s) (f t) = r190CommonAnchorEdges (g a) (g s) (g t) := by
  apply natCast_injective (K := QStar)
  rw [← r190Green_common_edge_count, ← r190Green_common_edge_count]
  exact r197DtN_agreement_green a L ha hn f g hf hg hD s t hs ht

private theorem r197NonanchorInverse_unique {ι : Type} [DecidableEq ι] (a : ι) (L : List ι)
    (hn : NodupL L) (A B C : ι → ι → QStar)
    (hAsym : ∀ s t, InL s L → InL t L → A s t = A t s)
    (hBsym : ∀ s t, InL s L → InL t L → B s t = B t s)
    (hB : ∀ s t, InL s L → InL t L → t ≠ a → sumL L (fun v => A s v * B v t) = pt t s)
    (hC : ∀ s t, InL s L → InL t L → t ≠ a → sumL L (fun v => A s v * C v t) = pt t s)
    (i j : ι) (hi : InL i L) (hj : InL j L) (hia : i ≠ a) (hja : j ≠ a) : B i j = C i j := by
  calc
    B i j = sumL L (fun u => B i u * pt j u) := (sumL_mul_pt hn hj (B i)).symm
    _ = sumL L (fun u => B i u * sumL L (fun v => A u v * C v j)) := by
      apply sumL_congr
      intro u hu
      rw [hC u j hu hj hja]
    _ = sumL L (fun u => sumL L (fun v => B i u * (A u v * C v j))) := by
      apply sumL_congr
      intro u _
      exact (sumL_mul_left L (B i u) _).symm
    _ = sumL L (fun v => sumL L (fun u => B i u * (A u v * C v j))) := sumL_swap L L _
    _ = sumL L (fun v => sumL L (fun u => A v u * B u i) * C v j) := by
      apply sumL_congr
      intro v hv
      calc
        _ = sumL L (fun u => (A v u * B u i) * C v j) := by
          apply sumL_congr
          intro u hu
          rw [← mul_assoc, hAsym u v hu hv, hBsym i u hi hu, mul_comm (B u i) (A v u)]
        _ = _ := sumL_mul_right L _ _
    _ = sumL L (fun v => pt i v * C v j) := by
      apply sumL_congr
      intro v hv
      rw [hB v i hv hi hia]
    _ = _ := sumL_pt_mem hn hi _

theorem r197LabelDtN_row_sum {ι : Type} (a : ι) (L : List ι) (ha : InL a L)
    (hn : NodupL L) (f : ι → OmegaNode TreeN.zero) (hf : Function.Injective f) (s : ι) :
    sumL L (r197LabelDtN a L ha f s) = 𝟘 := by
  calc
    _ = sumL (mapL f L) (fun v => omegaFiniteDtNMatrix (f a) (mapL f L)
        (inL_mapL f ha) (f s) v) := (FTree.sumL_mapL f L _).symm
    _ = 𝟘 := omegaCurrentValue_terminal_total_zero (f a) (mapL f L) (inL_mapL f ha)
      (nodup_mapL_inj f (fun _ _ e => hf e) L hn) (omegaTerminalImpulse (f s))

private theorem r197Sum_anchor_eq {ι : Type} [DecidableEq ι] (a : ι) (L : List ι)
    (ha : InL a L) (hn : NodupL L) (u v : ι → QStar)
    (hu : sumL L u = 𝟘) (hv : sumL L v = 𝟘)
    (h : ∀ i, InL i L → i ≠ a → u i = v i) : u a = v a := by
  have hz : sumL L (fun i => u i + -v i) = 𝟘 := by rw [sumL_sub, hu, hv, neg_zero, add_zero]
  have he : sumL L (fun i => u i + -v i) = sumL L (fun i => pt a i * (u a + -v a)) := by
    apply sumL_congr
    intro i hi
    by_cases hia : i = a
    · subst i
      rw [pt_self, one_mul]
    · rw [h i hi hia, add_neg_cancel, pt_ne hia, zero_mul]
  rw [he, sumL_pt_mem hn ha] at hz
  exact (sub_eq_zero_iff _ _).mp hz

theorem r197Green_agreement_DtN {ι : Type} [DecidableEq ι] (a : ι) (L : List ι)
    (ha : InL a L) (hn : NodupL L) (f g : ι → OmegaNode TreeN.zero)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hK : ∀ s t, InL s L → InL t L → r197LabelGreen a f s t = r197LabelGreen a g s t)
    (s t : ι) (hs : InL s L) (ht : InL t L) : r197LabelDtN a L ha f s t = r197LabelDtN a L ha g s t := by
  let B := r197LabelDtN a L ha f
  let C := r197LabelDtN a L ha g
  let A := r197LabelGreen a f
  have hnc : ∀ i j, InL i L → InL j L → i ≠ a → j ≠ a → B i j = C i j := by
    intro i j hi hj hia hja
    refine r197NonanchorInverse_unique a L hn A B C ?_ ?_ ?_ ?_ i j hi hj hia hja
    · intro i j _ _
      exact omegaGreenUnitColumn_symmetric_unconditional (f a) (f i) (f j)
    · exact r197LabelDtN_symm a L ha f
    · intro i j hi _ hja
      exact r197LabelGreen_action a L ha hn f hf i j hi hja
    · intro i j hi _ hja
      calc
        _ = sumL L (fun v => r197LabelGreen a g i v * C v j) := by
          apply sumL_congr
          intro v hv
          change r197LabelGreen a f i v * C v j = _
          rw [hK i v hi hv]
        _ = _ := r197LabelGreen_action a L ha hn g hg i j hi hja
  have hrow : ∀ i j, InL i L → InL j L → i ≠ a → B i j = C i j := by
    intro i j hi hj hia
    by_cases hja : j = a
    · subst j
      exact r197Sum_anchor_eq a L ha hn (B i) (C i)
        (r197LabelDtN_row_sum a L ha hn f hf i) (r197LabelDtN_row_sum a L ha hn g hg i)
        (fun v hv hva => hnc i v hi hv hia hva)
    · exact hnc i j hi hj hia hja
  by_cases hsa : s = a
  · subst s
    have han : ∀ j, InL j L → j ≠ a → B a j = C a j := by
      intro j hj hja
      exact (r197LabelDtN_symm a L ha f a j ha hj).trans
        ((hrow j a hj ha hja).trans (r197LabelDtN_symm a L ha g j a hj ha))
    by_cases hta : t = a
    · subst t
      exact r197Sum_anchor_eq a L ha hn (B a) (C a)
        (r197LabelDtN_row_sum a L ha hn f hf a) (r197LabelDtN_row_sum a L ha hn g hg a) han
    · exact han t ht hta
  · exact hrow s t hs ht hsa

theorem r197DtN_agreement_iff_terminal_distances {ι : Type} [DecidableEq ι] (a : ι) (L : List ι)
    (ha : InL a L) (hn : NodupL L) (f g : ι → OmegaNode TreeN.zero)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    (∀ s t, InL s L → InL t L → r197LabelDtN a L ha f s t = r197LabelDtN a L ha g s t) ↔
    (∀ s t, InL s L → InL t L → omegaComputedDistance (f s) (f t) = omegaComputedDistance (g s) (g t)) := by
  constructor
  · intro h s t hs ht
    have hK := r197DtN_agreement_green a L ha hn f g hf hg h
    apply natCast_injective (K := QStar)
    rw [omegaGreen_recovers_terminal_distance (f a), omegaGreen_recovers_terminal_distance (g a)]
    change (r197LabelGreen a f s s + r197LabelGreen a f t t) +
      -(r197LabelGreen a f s t + r197LabelGreen a f s t) =
      (r197LabelGreen a g s s + r197LabelGreen a g t t) +
      -(r197LabelGreen a g s t + r197LabelGreen a g s t)
    rw [hK s s hs hs, hK t t ht ht, hK s t hs ht]
  · intro h s t hs ht
    apply r197Green_agreement_DtN a L ha hn f g hf hg _ s t hs ht
    intro i j hi hj
    unfold r197LabelGreen
    rw [omegaGreen_three_distance (f a), omegaGreen_three_distance (g a),
      h a i ha hi, h a j ha hj, h i j hi hj]

theorem r197DtN_common_labelled_hull {ι : Type} [DecidableEq ι] (a : ι) (L : List ι)
    (ha : InL a L) (hn : NodupL L) (f g : ι → OmegaNode TreeN.zero)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hD : ∀ s t, InL s L → InL t L → r197LabelDtN a L ha f s t = r197LabelDtN a L ha g s t) :
    ∃ C : {i : ι // InL i L} → {i : ι // InL i L} → TreeN,
      (∀ s t, C s t = r190CommonAnchorEdges (f a) (f s.val) (f t.val)) ∧
      (∀ s t, C s t = r190CommonAnchorEdges (g a) (g s.val) (g t.val)) := by
  refine ⟨fun s t => r190CommonAnchorEdges (f a) (f s.val) (f t.val), fun _ _ => rfl, ?_⟩
  intro s t
  exact r197DtN_agreement_common_counts a L ha hn f g hf hg hD s.val t.val s.property t.property

end Rootless
end LocalStar
