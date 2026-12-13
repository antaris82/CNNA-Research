import Rootless_Global.G519HaarTransferVariational
import Rootless_Global.G484HaarRealSectorCompatibility

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

theorem omegaSelectedChildIndices_mem_iff (b c : TreeN) :
    InL c (omegaSelectedChildIndices b) ↔ TreeN.PathLT c (TreeN.succ b) := by
  constructor
  · intro h
    obtain ⟨d,_,he⟩ := inL_mapL_inv h
    rw [he]
    exact d.lt
  · intro h
    exact inL_mapL Child.idx (Child.mem_enum (TreeN.succ b) (⟨c,h⟩ : Child (TreeN.succ b)))

section
variable (b d : TreeN) (root : OmegaNode TreeN.zero)
variable (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
variable (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
variable (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
variable (x : Comp (omegaHaarFormNorm _ hq hp))
variable (i : Child (TreeN.succ (TreeN.succ b)) → Child (TreeN.succ (TreeN.succ d)))
variable (hi : ∀ c, (i c).idx = c.idx)
local notation "U" => omegaHaarRealLift b root hq hp z label hl x
local notation "E" => omegaHaarFormEnergyValue hq hp (omegaHaarFormBalanceProjection hq hp x)

include hi in
theorem omegaHaarRealLift_nestedKirchhoff (v : OmegaNode TreeN.zero) :
    omegaRealSelectedNodeKirchhoff U v (omegaSelectedChildIndices (TreeN.succ d)) := by
  have h := omegaHaarRealLift_selectedKirchhoff b root v hq hp z label hl x
  unfold omegaRealSelectedNodeKirchhoff at h ⊢
  have he : SComplex.sumRL (omegaSelectedChildIndices (TreeN.succ b)) (fun c => omegaRealEdgeDrop U (v,c)) =
      SComplex.sumRL (omegaSelectedChildIndices (TreeN.succ d)) (fun c => omegaRealEdgeDrop U (v,c)) := by
    apply SComplex.sumRL_sub_carrier (omegaSelectedChildIndices_nodup _) (omegaSelectedChildIndices_nodup _)
    · intro c hc
      let a : Child (TreeN.succ (TreeN.succ b)) := ⟨c,(omegaSelectedChildIndices_mem_iff _ _).mp hc⟩
      apply (omegaSelectedChildIndices_mem_iff _ _).mpr
      have hlt := (i a).lt
      rw [hi a] at hlt
      exact hlt
    · intro c _ hc
      have hlt : ¬ TreeN.PathLT c (TreeN.succ (TreeN.succ b)) := fun h' => hc ((omegaSelectedChildIndices_mem_iff _ _).mpr h')
      change U v + -U (omegaStep TreeN.zero v c) = 𝟘
      rw [omegaHaarRealLift_side_constant b root v hq hp z label hl x c hlt,add_neg_cancel]
  exact h.trans he

include hi in
theorem omegaHaarRealLift_nestedCut_converges :
    TreeR.ConvergesTo (fun n => omegaRealEnergyOn U (omegaSectorEdgeCut TreeN.zero root (TreeN.succ (TreeN.succ d)) n)) E := by
  intro k
  obtain ⟨N,hN⟩ := omegaHaarRealLift_cutEnergy_converges b root hq hp z label hl x k
  refine ⟨N,fun n hn => ⟨?_,?_⟩⟩
  · have h := TreeR.add_le_add_left E (TreeR.ofQ_le_ofQ (eps_nonneg (K := QStar) k))
    rw [TreeR.ofQ_zero,add_zero] at h
    exact TreeR.le_trans ((omegaHaarRealLift_energy_exact b root hq hp z label hl x).1 _
      ⟨omegaSectorEdgeCut TreeN.zero root (TreeN.succ (TreeN.succ d)) n,omegaSectorEdgeCut_nodup _ _ _ _,rfl⟩) h
  · exact TreeR.le_trans (hN n hn).2 (TreeR.add_le_add_right (TreeR.ofQ (eps (K := QStar) k))
      (omegaRealSectorEnergy_embedding root _ _ n i hi U))

end

theorem omegaHaarSectorTransfer_nested_preservesPotential (b d : TreeN) (root : OmegaNode TreeN.zero)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (hr : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ d)))
    (hs : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ d)) + -𝟙)
    (hposr : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ d)) + -𝟙)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero) (x : Comp (omegaHaarFormNorm _ hq hp))
    (i : Child (TreeN.succ (TreeN.succ b)) → Child (TreeN.succ (TreeN.succ d))) (hi : ∀ c, (i c).idx = c.idx) :
    omegaHaarRealLift d root hr hs z label hl (omegaHaarSectorTransfer b d root root hq hp hr hs hposr z label hl x) =
      omegaHaarRealLift b root hq hp z label hl x := by
  let y := omegaHaarSectorTransfer b d root root hq hp hr hs hposr z label hl x
  let U := omegaHaarRealLift b root hq hp z label hl x
  let W := omegaHaarRealLift d root hr hs z label hl y
  let E := omegaHaarFormEnergyValue hq hp (omegaHaarFormBalanceProjection hq hp x)
  let V := fun v => W v + -U v
  have hn : OmegaSelectedRealMeanSquareNull root (TreeN.succ (TreeN.succ d)) V :=
    omegaRealCylinderTrace_same_null hr root W U _
      (omegaHaarRealLift_trace_projected d root hr hs hposr z label hl y)
      (omegaHaarSectorTransfer_sameTrace b d root root hq hp hr hs hposr z label hl x)
  have he : (fun v => U v + V v) = W := by
    funext v
    dsimp only [V]
    rw [← add_assoc,add_comm (U v) (W v),add_assoc,add_neg_cancel,add_zero]
  have hM : ∀ F, NodupL F → omegaRealEnergyOn (fun v => U v + V v) F ≤ E := by
    rw [he]
    intro F hF
    exact TreeR.le_trans ((omegaHaarRealLift_energy_exact_balanced d root hr hs z label hl y
      (omegaHaarSectorTransfer_balanced b d root root hq hp hr hs hposr z label hl x)).1 _ ⟨F,hF,rfl⟩)
      (omegaHaarSectorTransfer_energy_le b d root root hq hp hr hs hposr z label hl x)
  have hz := omegaRealSectorDirichlet_unique (TreeN.succ d) root hr hposr U V E
    (fun F hF => (omegaHaarRealLift_energy_exact b root hq hp z label hl x).1 _ ⟨F,hF,rfl⟩)
    (omegaHaarRealLift_nestedCut_converges b d root hq hp z label hl x i hi)
    (omegaHaarRealLift_nestedKirchhoff b d root hq hp z label hl x i hi) hn hM
  funext v
  have h := congrArg (fun a : TreeR QStar => a + U v) (hz v)
  change (W v + -U v) + U v = 𝟘 + U v at h
  rw [add_assoc,neg_add_cancel,add_zero,zero_add] at h
  exact h

section
variable (b d : TreeN) (root : OmegaNode TreeN.zero)
variable (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
variable (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
variable (hr : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ d)))
variable (hs : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ d)) + -𝟙)
variable (hposr : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ d)) + -𝟙)
variable (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
variable (x : Comp (omegaHaarFormNorm _ hq hp))
local notation "y" => omegaHaarSectorTransfer b d root root hq hp hr hs hposr z label hl x

theorem omegaHaarSectorTransfer_nested_energy (i : Child (TreeN.succ (TreeN.succ b)) → Child (TreeN.succ (TreeN.succ d)))
    (hi : ∀ c, (i c).idx = c.idx) :
    omegaHaarFormEnergyValue hr hs y = omegaHaarFormEnergyValue hq hp (omegaHaarFormBalanceProjection hq hp x) :=
  (omegaHaarSectorTransfer_energy_eq_iff b d root root hq hp hr hs hposr z label hl x).mpr
    (omegaHaarSectorTransfer_nested_preservesPotential b d root hq hp hr hs hposr z label hl x i hi).symm

theorem omegaHaarSectorTransfer_nested_roundtrip (hpos : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (i : Child (TreeN.succ (TreeN.succ b)) → Child (TreeN.succ (TreeN.succ d))) (hi : ∀ c, (i c).idx = c.idx) :
    omegaHaarSectorTransfer d b root root hr hs hq hp hpos z label hl y = omegaHaarFormBalanceProjection hq hp x := by
  have h := omegaHaarSectorTransfer_trace d b root root hr hs hq hp hpos z label hl y
  rw [omegaHaarSectorTransfer_nested_preservesPotential b d root hq hp hr hs hposr z label hl x i hi] at h
  apply omegaHaarFormEmbed_injective hq hp
  exact omegaRealCylinderTrace_unique hq root _ _ _ h
    (omegaHaarRealLift_trace_projected b root hq hp hpos z label hl x)

end

end Rootless
end LocalStar
