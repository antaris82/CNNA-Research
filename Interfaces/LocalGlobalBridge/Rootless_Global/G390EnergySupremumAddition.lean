import Rootless_Global.G384CofinalProbeUpper

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

def OmegaRealSetSum (A B : TreeR QStar → Prop) (x : TreeR QStar) : Prop :=
  ∃ a b, A a ∧ B b ∧ x = a + b

theorem omegaReal_le_sub_of_add_le (x y z : TreeR QStar) (h : x + z ≤ y) :
    x ≤ y + -z := by
  have h' := TreeR.add_le_add_right (-z) h
  rw [add_assoc, add_neg_cancel, add_zero] at h'
  exact h'

theorem omegaReal_add_le_of_le_sub (x y z : TreeR QStar) (h : x ≤ y + -z) :
    x + z ≤ y := by
  have h' := TreeR.add_le_add_right z h
  rw [add_assoc, neg_add_cancel, add_zero] at h'
  exact h'

theorem omegaRealSetSum_isLUB (A B : TreeR QStar → Prop) (a b : TreeR QStar)
    (ha : TreeR.IsLUB A a) (hb : TreeR.IsLUB B b) :
    TreeR.IsLUB (OmegaRealSetSum A B) (a + b) := by
  constructor
  · intro x hx
    obtain ⟨u, v, hu, hv, rfl⟩ := hx
    exact TreeR.add_le_add (ha.1 u hu) (hb.1 v hv)
  · intro z hz
    apply omegaReal_add_le_of_le_sub
    apply ha.2
    intro u hu
    apply omegaReal_le_sub_of_add_le
    rw [add_comm u b]
    apply omegaReal_add_le_of_le_sub
    apply hb.2
    intro v hv
    apply omegaReal_le_sub_of_add_le
    rw [add_comm v u]
    exact hz _ ⟨u, v, hu, hv, rfl⟩

theorem omegaRealSetSum_right_isLUB (A B : TreeR QStar → Prop)
    (a e : TreeR QStar) (ha : TreeR.IsLUB A a)
    (he : TreeR.IsLUB (OmegaRealSetSum A B) e) :
    TreeR.IsLUB B (e + -a) := by
  constructor
  · intro v hv
    apply omegaReal_le_sub_of_add_le
    rw [add_comm v a]
    apply omegaReal_add_le_of_le_sub
    apply ha.2
    intro u hu
    apply omegaReal_le_sub_of_add_le
    exact he.1 _ ⟨u, v, hu, hv, rfl⟩
  · intro z hz
    have h := he.2 (a + z) (by
      intro x hx
      obtain ⟨u,v,hu,hv,rfl⟩ := hx
      exact TreeR.add_le_add (ha.1 u hu) (hz v hv))
    have h' := TreeR.add_le_add_right (-a) h
    rw [add_comm a z, add_assoc, add_neg_cancel, add_zero] at h'
    exact h'

theorem omegaRealPairEnergySamples_iff_setSum
    (U : OmegaNode TreeN.zero → QStar) (V : OmegaNode TreeN.zero → TreeR QStar)
    (x : TreeR QStar) :
    OmegaRealPairEnergySamples U V x ↔
      OmegaRealSetSum (OmegaRealSampleEnergySet (fun v => TreeR.ofQ (U v)))
        (OmegaRealSampleEnergySet V) x := by
  constructor
  · intro h
    obtain ⟨G,H,hG,hH,hx⟩ := h
    refine ⟨TreeR.ofQ (omegaEnergyOn TreeN.zero U G), omegaRealEnergyOn V H, ?_, ?_, hx⟩
    · refine ⟨G,hG,?_⟩
      exact (omegaRealEnergyOn_ofQ U G).symm
    · exact ⟨H,hH,rfl⟩
  · intro h
    obtain ⟨a,b,⟨G,hG,ha⟩,⟨H,hH,hb⟩,hx⟩ := h
    refine ⟨G,H,hG,hH,?_⟩
    rw [hx, ha, hb, omegaRealEnergyOn_ofQ]

theorem omegaRealDenseVariation_energy_isLUB_add
    (root : OmegaNode TreeN.zero) (cs : List TreeN)
    (U : OmegaNode TreeN.zero → QStar) (V : OmegaNode TreeN.zero → TreeR QStar)
    (M : QStar) (hM : omegaEnergyBound TreeN.zero U M)
    (hK : ∀ v, OmegaSelectedDescendant root cs v → omegaSelectedNodeKirchhoff U v cs)
    (hV : OmegaSelectedRealDense root cs V) (eU eV : TreeR QStar)
    (heU : TreeR.IsLUB (OmegaRealSampleEnergySet (fun v => TreeR.ofQ (U v))) eU)
    (heV : TreeR.IsLUB (OmegaRealSampleEnergySet V) eV) :
    TreeR.IsLUB (OmegaRealSampleEnergySet (fun v => TreeR.ofQ (U v) + V v)) (eU + eV) := by
  apply (omegaRealDenseVariation_lub_iff root cs U V M hM hK hV _).mpr
  have h := omegaRealSetSum_isLUB _ _ eU eV heU heV
  constructor
  · intro x hx
    exact h.1 x ((omegaRealPairEnergySamples_iff_setSum U V x).mp hx)
  · intro z hz
    apply h.2
    intro x hx
    exact hz x ((omegaRealPairEnergySamples_iff_setSum U V x).mpr hx)

theorem omegaRealDenseVariation_recover_energy_isLUB
    (root : OmegaNode TreeN.zero) (cs : List TreeN)
    (U : OmegaNode TreeN.zero → QStar) (V : OmegaNode TreeN.zero → TreeR QStar)
    (M : QStar) (hM : omegaEnergyBound TreeN.zero U M)
    (hK : ∀ v, OmegaSelectedDescendant root cs v → omegaSelectedNodeKirchhoff U v cs)
    (hV : OmegaSelectedRealDense root cs V) (eU eSum : TreeR QStar)
    (heU : TreeR.IsLUB (OmegaRealSampleEnergySet (fun v => TreeR.ofQ (U v))) eU)
    (heSum : TreeR.IsLUB (OmegaRealSampleEnergySet (fun v => TreeR.ofQ (U v) + V v)) eSum) :
    TreeR.IsLUB (OmegaRealSampleEnergySet V) (eSum + -eU) := by
  have hp := (omegaRealDenseVariation_lub_iff root cs U V M hM hK hV eSum).mp heSum
  have hs : TreeR.IsLUB (OmegaRealSetSum
      (OmegaRealSampleEnergySet (fun v => TreeR.ofQ (U v))) (OmegaRealSampleEnergySet V)) eSum := by
    constructor
    · intro x hx
      exact hp.1 x ((omegaRealPairEnergySamples_iff_setSum U V x).mpr hx)
    · intro z hz
      apply hp.2
      intro x hx
      exact hz x ((omegaRealPairEnergySamples_iff_setSum U V x).mp hx)
  exact omegaRealSetSum_right_isLUB _ _ eU eSum heU hs

theorem omegaRealDenseVariation_energy_exists_iff
    (root : OmegaNode TreeN.zero) (cs : List TreeN)
    (U : OmegaNode TreeN.zero → QStar) (V : OmegaNode TreeN.zero → TreeR QStar)
    (M : QStar) (hM : omegaEnergyBound TreeN.zero U M)
    (hK : ∀ v, OmegaSelectedDescendant root cs v → omegaSelectedNodeKirchhoff U v cs)
    (hV : OmegaSelectedRealDense root cs V) (eU : TreeR QStar)
    (heU : TreeR.IsLUB (OmegaRealSampleEnergySet (fun v => TreeR.ofQ (U v))) eU) :
    (∃ e, TreeR.IsLUB (OmegaRealSampleEnergySet V) e) ↔
      (∃ e, TreeR.IsLUB (OmegaRealSampleEnergySet (fun v => TreeR.ofQ (U v) + V v)) e) := by
  constructor
  · intro ⟨e, he⟩
    exact ⟨eU + e, omegaRealDenseVariation_energy_isLUB_add root cs U V M hM hK hV eU e heU he⟩
  · intro ⟨e, he⟩
    exact ⟨e + -eU, omegaRealDenseVariation_recover_energy_isLUB root cs U V M hM hK hV eU e heU he⟩

end Rootless
end LocalStar
