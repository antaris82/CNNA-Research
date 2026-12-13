import Rootless_Global.G289OneEdgeCompletion
import Rootless_Global.G314TrackedRepresentativeKernel
import Rootless_Global.G0j44GaugeTransport

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

def omegaScalarPotentialStage (U : OmegaNode TreeN.zero → QStar)
    (s : TOField.CSeq QStar) (n : TreeN) : OmegaNode TreeN.zero → QStar :=
  omegaScale TreeN.zero (s.seq n) U

def omegaScalarPotentialModulus (s : TOField.CSeq QStar) (B : QStar) (k : TreeN) : TreeN :=
  s.mod (k + TOField.archBound B)

theorem omegaScalarPotentialStage_cauchy
    (U : OmegaNode TreeN.zero → QStar) (B : QStar)
    (hU : omegaEnergyBound TreeN.zero U B) (s : TOField.CSeq QStar) :
    OmegaGeneralEnergyCauchy (omegaScalarPotentialStage U s) (omegaScalarPotentialModulus s B) := by
  have hBn : (𝟘 : QStar) ≤ B := by
    have h := hU [] (by trivial)
    change (𝟘 : QStar) ≤ B at h
    exact h
  intro k n m hn hm
  let j := TOField.archBound B
  let d := s.seq n + -s.seq m
  have hd : abs d ≤ eps (K := QStar) (k + j) := s.isMod (k + j) n m hn hm
  have hd1 : abs d ≤ (𝟙 : QStar) := le_trans hd (eps_le_one (k + j))
  have hsq : d * d ≤ eps (K := QStar) (k + j) := by
    have h := mul_le_mul_of_nonneg_left (abs_nonneg d) hd1
    rw [mul_one] at h
    have hh := le_trans h hd
    rw [← abs_mul, abs_of_zero_le (mul_self_nonneg d)] at hh
    exact hh
  have hb : B ≤ natCast (K := QStar) (twoPow j) :=
    le_trans (le_archBound B) (natCast_le (TreeN.le_of_lt (lt_twoPow j)))
  have hfinal : (d * d) * B ≤ eps (K := QStar) k := by
    have hmul := mul_le_mul_of_nonneg_right hBn hsq
    have hmul2 := mul_le_mul_of_nonneg_left (eps_nonneg (K := QStar) (k + j)) hb
    rw [mul_comm (eps (K := QStar) (k + j)) (natCast (K := QStar) (twoPow j)),
      natCast_twoPow_mul_eps_add] at hmul2
    exact le_trans hmul hmul2
  have hf : (fun v => omegaScalarPotentialStage U s n v +
      -omegaScalarPotentialStage U s m v) = omegaScale TreeN.zero d U := by
    funext v
    change s.seq n * U v + -(s.seq m * U v) = (s.seq n + -s.seq m) * U v
    rw [right_distrib, neg_mul]
  rw [hf]
  intro F hF
  have hbound := omegaEnergyBound_scale TreeN.zero d U B hU F hF
  exact le_trans hbound hfinal

def omegaScalarPotentialTracked
    (U : OmegaNode TreeN.zero → QStar) (B : QStar)
    (hU : omegaEnergyBound TreeN.zero U B) (s : TOField.CSeq QStar) :
    OmegaTrackedRationalEnergyData where
  potential := omegaScalarPotentialStage U s
  modulus := omegaScalarPotentialModulus s B
  cauchy := omegaScalarPotentialStage_cauchy U B hU s
  bounded := fun n => ⟨_, omegaEnergyBound_scale TreeN.zero (s.seq n) U B hU⟩

theorem omegaScalarPotentialStage_pointwise
    (U : OmegaNode TreeN.zero → QStar) (B : QStar)
    (hU : omegaEnergyBound TreeN.zero U B) (s : TOField.CSeq QStar)
    (a v : OmegaNode TreeN.zero) :
    TreeR.ConvergesTo
      (fun n => TreeR.ofQ (omegaScalarPotentialStage U s n v +
        -omegaScalarPotentialStage U s n a))
      ((omegaPinnedRealScale (TreeR.mkR s)
        (omegaPinnedRationalPotential a U ⟨B, hU⟩)).potential v) := by
  have hs := TreeR.ofQ_seq_converges s
  have hu := TreeR.ofQ_seq_converges (TOField.constSeq (U v + -U a))
  have hp := TreeR.converges_mul hs hu
  have hf : (fun n => TreeR.ofQ (omegaScalarPotentialStage U s n v +
      -omegaScalarPotentialStage U s n a)) =
      (fun n => TreeR.ofQ (s.seq n) * TreeR.ofQ (U v + -U a)) := by
    funext n
    change TreeR.ofQ (s.seq n * U v + -(s.seq n * U a)) = _
    rw [← CRing.mul_sub, TreeR.ofQ_mul]
  rw [hf]
  change TreeR.ConvergesTo _ (TreeR.mkR s * (TreeR.ofQ (U v) + -TreeR.ofQ (U a)))
  rw [← TreeR.ofQ_neg, ← TreeR.ofQ_add]
  exact hp

theorem omegaScalarPotentialTracked_limit
    (U : OmegaNode TreeN.zero → QStar) (B : QStar)
    (hU : omegaEnergyBound TreeN.zero U B) (s : TOField.CSeq QStar)
    (a : OmegaNode TreeN.zero) :
    omegaTrackedRationalLimit (omegaScalarPotentialTracked U B hU s) a =
      omegaPinnedRealScale (TreeR.mkR s) (omegaPinnedRationalPotential a U ⟨B, hU⟩) := by
  apply omegaPinnedReal_ext
  intro v
  have h := TreeR.limit_unique
    (omegaGeneralLimitPotential_converges (omegaScalarPotentialStage U s)
      (omegaScalarPotentialModulus s B) (omegaScalarPotentialStage_cauchy U B hU s) a v)
    (omegaScalarPotentialStage_pointwise U B hU s a v)
  exact h

theorem omegaRealScaleRational_tracked_surjective
    (U : OmegaNode TreeN.zero → QStar) (B : QStar)
    (hU : omegaEnergyBound TreeN.zero U B) (α : TreeR QStar)
    (a : OmegaNode TreeN.zero) :
    ∃ x : OmegaTrackedEnergyQuotient a,
      omegaTrackedEnergyQuotientLimit a x =
        omegaPinnedRealScale α (omegaPinnedRationalPotential a U ⟨B, hU⟩) := by
  induction α using TreeR.ind_mkR with
  | _ s =>
    refine ⟨Quot.mk _ (omegaScalarPotentialTracked U B hU s), ?_⟩
    exact omegaScalarPotentialTracked_limit U B hU s a

end Rootless
end LocalStar
