import Rootless_Global.G454TrackedHaarOperatorGraph

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

open Energy FTree Ground

theorem omegaHaarSpectralPot_neg {q : TreeN} (p : FinPot q) :
    FinPot.Eqv (omegaHaarSpectralPot p.neg) (omegaHaarSpectralPot p).neg := by
  intro w
  change omegaHaarWordRate q w * -p.fn w = -(omegaHaarWordRate q w * p.fn w)
  exact mul_neg _ _

theorem omegaHaarSpectralPot_sub {q : TreeN} (p r : FinPot q) :
    FinPot.Eqv (omegaHaarSpectralPot (p.sub r)) ((omegaHaarSpectralPot p).sub (omegaHaarSpectralPot r)) := by
  intro w
  change omegaHaarWordRate q w * (p.fn w + -r.fn w) =
    omegaHaarWordRate q w * p.fn w + -(omegaHaarWordRate q w * r.fn w)
  rw [left_distrib,mul_neg]

theorem omegaHaarFiniteEnergyPair_neg_left {q : TreeN} (p r : FinPot q) :
    omegaHaarFiniteEnergyPair p.neg r = -omegaHaarFiniteEnergyPair p r := by
  unfold omegaHaarFiniteEnergyPair
  rw [omegaHaarWeightedPair_congr (omegaHaarSpectralPot_neg p) (FinPot.Eqv.refl r),omegaHaarWeightedPair_neg_left]

theorem omegaHaarFiniteEnergyPair_nonneg {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (p : FinPot q) : 𝟘 ≤ omegaHaarFiniteEnergyPair p p := by
  unfold omegaHaarFiniteEnergyPair
  have h : VanishFrom (omegaHaarSpectralPot p).fn (TreeN.succ p.dep) := by
    intro w hw
    change omegaHaarWordRate q w * p.fn w = 𝟘
    rw [p.vanishFrom w hw,mul_zero]
  rw [omegaHaarWeightedPair_on _ p h]
  apply sumL_nonneg
  intro w _
  let W := omegaSectorCylinderWeight q (Word.depth w)
  let d := omegaHaarWordRate q w
  let a := p.fn w
  change (𝟘 : QStar) ≤ (W*(d*a))*a
  rw [mul_assoc W (d*a) a,mul_assoc d a a]
  have hd : 𝟘 ≤ d := by
    change 𝟘 ≤ omegaHaarWordRate q w
    rw [← omegaHaarDepthRate_word q w]
    exact omegaHaarDepthRate_nonneg q hq hp _
  exact mul_nonneg (omegaSectorCylinderWeight_nonneg q hq _) (mul_nonneg hd (mul_self_nonneg a))

def omegaHaarEnergyForm (q : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) : PosForm q where
  form := omegaHaarFiniteEnergyPair
  comm := omegaHaarFiniteEnergyPair_comm
  add_left := omegaHaarFiniteEnergyPair_add_left
  smul_left := omegaHaarFiniteEnergyPair_smul_left
  neg_left := omegaHaarFiniteEnergyPair_neg_left
  nonneg := omegaHaarFiniteEnergyPair_nonneg hq hp
  congr := fun hu hv => omegaHaarFiniteEnergyPair_congr hu hv

def omegaHaarFormNorm (q : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) : PosForm q :=
  PosForm.plus (omegaHaarWeightedForm q hq) (omegaHaarEnergyForm q hq hp)

theorem omegaHaarFormNorm_base_le {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (p : FinPot q) :
    (omegaHaarWeightedForm q hq).sq p ≤ (omegaHaarFormNorm q hq hp).sq p :=
  le_add_of_nonneg_right (omegaHaarFiniteEnergyPair_nonneg hq hp p)

theorem omegaHaarFormNorm_definite {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) : (omegaHaarFormNorm q hq hp).Definite := by
  intro p he
  have h := omegaHaarFormNorm_base_le hq hp p
  rw [he] at h
  exact (omegaHaarWeightedForm_definite q hq) p (le_antisymm h ((omegaHaarWeightedForm q hq).sq_nonneg p))

theorem omegaHaarFormNorm_pair_shift_right {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (p r : FinPot q) :
    (omegaHaarFormNorm q hq hp).form p r = (omegaHaarWeightedForm q hq).form p (r.add (omegaHaarSpectralPot r)) := by
  change omegaHaarWeightedPair p r + omegaHaarWeightedPair (omegaHaarSpectralPot p) r = _
  rw [omegaHaarSpectralPot_symmetric p r]
  exact ((omegaHaarWeightedForm q hq).add_right p r (omegaHaarSpectralPot r)).symm

theorem omegaHaarFormNorm_dom {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) : (omegaHaarWeightedForm q hq).Dom (omegaHaarFormNorm q hq hp) TreeN.zero := by
  apply dom_of_le one_le_twoPow_zero
  intro p
  rw [one_mul]
  exact omegaHaarFormNorm_base_le hq hp p

def omegaHaarFormEmbed {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) : Comp (omegaHaarFormNorm q hq hp) → OmegaHaarCompletion q hq :=
  Comp.transfer (omegaHaarFormNorm_dom hq hp)

theorem omegaHaarFormEmbed_pair {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (x : Comp (omegaHaarFormNorm q hq hp)) (p : FinPot q) :
    cpair x (Energy.embed (omegaHaarFormNorm q hq hp) p) =
      cpair (omegaHaarFormEmbed hq hp x) (Energy.embed (omegaHaarWeightedForm q hq) (p.add (omegaHaarSpectralPot p))) := by
  induction x using Quotient.ind with
  | _ X =>
    change TreeR.mkR (MC.pairCSeq X (MC.const (omegaHaarFormNorm q hq hp) p)) =
      TreeR.mkR (MC.pairCSeq (MC.transfer (omegaHaarFormNorm_dom hq hp) X)
        (MC.const (omegaHaarWeightedForm q hq) (p.add (omegaHaarSpectralPot p))))
    exact TreeR.mkR_sound (TOField.seqEquiv_of_eq (fun n => omegaHaarFormNorm_pair_shift_right hq hp (X.seq n) p))

theorem omegaHaarFormEmbed_injective {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) : Function.Injective (omegaHaarFormEmbed hq hp) := by
  intro x y he
  apply omegaCompletionFiniteTests_separate (omegaHaarFormNorm q hq hp) x y
  intro p
  rw [omegaHaarFormEmbed_pair hq hp x p,omegaHaarFormEmbed_pair hq hp y p,he]

def OmegaHaarTrackedFormDomain {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (x : OmegaHaarCompletion q hq) : Prop :=
  ∃ X : MC (omegaHaarFormNorm q hq hp), omegaHaarFormEmbed hq hp (cls X) = x ∧
    ∀ n, OmegaHaarFiniteBalanced (X.seq n)

theorem omegaHaarTrackedFormDomain_finite {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (p : FinPot q) (h : OmegaHaarFiniteBalanced p) :
    OmegaHaarTrackedFormDomain hq hp (Energy.embed (omegaHaarWeightedForm q hq) p) := by
  refine ⟨MC.const _ p,?_,fun _ => h⟩
  exact transfer_embed (omegaHaarFormNorm_dom hq hp) p

theorem omegaHaarTrackedFormDomain_boundary {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (x : OmegaHaarCompletion q hq)
    (h : OmegaHaarTrackedFormDomain hq hp x) : OmegaHaarTrackedBoundary q hq x := by
  obtain ⟨X,hX,hB⟩ := h
  apply (omegaHaarTrackedBoundary_iff_balanced q hq x).mpr
  exact ⟨MC.transfer (omegaHaarFormNorm_dom hq hp) X,hX,hB⟩

end Rootless
end LocalStar
