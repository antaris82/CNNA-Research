import Rootless_Global.G288SqrtFiveEnergyCauchy

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

def omegaOneEdgeCSeqStage (v : OmegaNode TreeN.zero) (c : TreeN)
    (s : TOField.CSeq QStar) (n : TreeN) : OmegaNode TreeN.zero → QStar :=
  omegaScale TreeN.zero (s.seq n) (omegaOneEdgeUnit v c)

theorem omegaOneEdgeCSeqStage_bounded (v : OmegaNode TreeN.zero) (c : TreeN)
    (s : TOField.CSeq QStar) (n : TreeN) :
    omegaBoundedEnergy TreeN.zero (omegaOneEdgeCSeqStage v c s n) := by
  exact ⟨_, omegaEnergyBound_scale TreeN.zero (s.seq n) (omegaOneEdgeUnit v c)
    𝟙 (omegaOneEdgeUnit_energy_one v c)⟩

theorem omegaOneEdgeCSeqStage_cauchy (v : OmegaNode TreeN.zero) (c : TreeN)
    (s : TOField.CSeq QStar) :
    OmegaGeneralEnergyCauchy (omegaOneEdgeCSeqStage v c s) s.mod := by
  intro k n m hn hm
  let d := s.seq n + -s.seq m
  have hd : abs d ≤ eps (K := QStar) k := s.isMod k n m hn hm
  have hd1 : abs d ≤ (𝟙 : QStar) := le_trans hd (eps_le_one k)
  have habs : abs d * abs d ≤ eps (K := QStar) k := by
    have h := mul_le_mul_of_nonneg_left (abs_nonneg d) hd1
    rw [mul_one] at h
    exact le_trans h hd
  have hsq : d * d ≤ eps (K := QStar) k := by
    rw [← abs_mul, abs_of_zero_le (mul_self_nonneg d)] at habs
    exact habs
  have hf : (fun w => omegaOneEdgeCSeqStage v c s n w +
      -omegaOneEdgeCSeqStage v c s m w) =
      omegaScale TreeN.zero d (omegaOneEdgeUnit v c) := by
    funext w
    change s.seq n * omegaOneEdgeUnit v c w +
      -(s.seq m * omegaOneEdgeUnit v c w) =
      (s.seq n + -s.seq m) * omegaOneEdgeUnit v c w
    rw [right_distrib, neg_mul]
  rw [hf]
  have hb := omegaEnergyBound_scale TreeN.zero d (omegaOneEdgeUnit v c) 𝟙
    (omegaOneEdgeUnit_energy_one v c)
  rw [mul_one] at hb
  intro F hF
  exact le_trans (hb F hF) hsq

def omegaOneEdgeCSeqTracked (v : OmegaNode TreeN.zero) (c : TreeN)
    (s : TOField.CSeq QStar) : OmegaTrackedRationalEnergyData where
  potential := omegaOneEdgeCSeqStage v c s
  modulus := s.mod
  cauchy := omegaOneEdgeCSeqStage_cauchy v c s
  bounded := omegaOneEdgeCSeqStage_bounded v c s

theorem omegaOneEdgeCSeqStage_pointwise (v w : OmegaNode TreeN.zero)
    (c : TreeN) (s : TOField.CSeq QStar) :
    TreeR.ConvergesTo
      (fun n => TreeR.ofQ (omegaOneEdgeCSeqStage v c s n w +
        -omegaOneEdgeCSeqStage v c s n v))
      ((omegaOneEdgeReal v c (TreeR.mkR s)).potential w) := by
  have hs : TreeR.ConvergesTo (fun n => TreeR.ofQ (s.seq n)) (TreeR.mkR s) :=
    TreeR.ofQ_seq_converges s
  have hu := TreeR.ofQ_seq_converges (TOField.constSeq (omegaOneEdgeUnit v c w))
  have hp := TreeR.converges_mul hs hu
  have hf : (fun n => TreeR.ofQ (omegaOneEdgeCSeqStage v c s n w +
      -omegaOneEdgeCSeqStage v c s n v)) =
      (fun n => TreeR.ofQ (s.seq n) * TreeR.ofQ (omegaOneEdgeUnit v c w)) := by
    funext n
    change TreeR.ofQ (s.seq n * omegaOneEdgeUnit v c w +
      -(s.seq n * omegaOneEdgeUnit v c v)) = _
    rw [omegaOneEdgeUnit_parent, mul_zero, neg_zero, add_zero]
    exact TreeR.ofQ_mul _ _
  rw [hf]
  change TreeR.ConvergesTo _
    (TreeR.mkR s * (TreeR.ofQ (omegaOneEdgeUnit v c w) +
      -TreeR.ofQ (omegaOneEdgeUnit v c v)))
  rw [omegaOneEdgeUnit_parent, TreeR.ofQ_zero, neg_zero, add_zero]
  exact hp

theorem omegaOneEdgeCSeqTracked_limit (v : OmegaNode TreeN.zero) (c : TreeN)
    (s : TOField.CSeq QStar) :
    omegaTrackedRationalLimit (omegaOneEdgeCSeqTracked v c s) v =
      omegaOneEdgeReal v c (TreeR.mkR s) := by
  cases h : omegaTrackedRationalLimit (omegaOneEdgeCSeqTracked v c s) v with
  | mk f hf he =>
    cases h' : omegaOneEdgeReal v c (TreeR.mkR s) with
    | mk g hg hge =>
      have hfg : f = g := by
        funext w
        have ht := TreeR.limit_unique
          (omegaGeneralLimitPotential_converges (omegaOneEdgeCSeqStage v c s)
            s.mod (omegaOneEdgeCSeqStage_cauchy v c s) v w)
          (omegaOneEdgeCSeqStage_pointwise v w c s)
        change (omegaTrackedRationalLimit (omegaOneEdgeCSeqTracked v c s) v).potential w =
          (omegaOneEdgeReal v c (TreeR.mkR s)).potential w at ht
        rw [h, h'] at ht
        exact ht
      cases hfg
      rfl

theorem omegaOneEdgeCSeqTracked_strong (v : OmegaNode TreeN.zero) (c : TreeN)
    (s : TOField.CSeq QStar) :
    OmegaPinnedRealStrongConverges
      (omegaTrackedRationalStage (omegaOneEdgeCSeqTracked v c s) v)
      (omegaOneEdgeReal v c (TreeR.mkR s)) := by
  rw [← omegaOneEdgeCSeqTracked_limit v c s]
  exact omegaTrackedRationalLimit_strongConverges (omegaOneEdgeCSeqTracked v c s) v

theorem omegaOneEdgeReal_tracked_approximation (v : OmegaNode TreeN.zero)
    (c : TreeN) (α : TreeR QStar) :
    ∃ T : OmegaTrackedRationalEnergyData,
      omegaTrackedRationalLimit T v = omegaOneEdgeReal v c α ∧
      OmegaPinnedRealStrongConverges (omegaTrackedRationalStage T v)
        (omegaOneEdgeReal v c α) := by
  induction α using TreeR.ind_mkR with
  | _ s =>
    exact ⟨omegaOneEdgeCSeqTracked v c s,
      omegaOneEdgeCSeqTracked_limit v c s,
      omegaOneEdgeCSeqTracked_strong v c s⟩

theorem omegaOneEdgeCSeqTracked_representative_independent
    (v : OmegaNode TreeN.zero) (c : TreeN) (s t : TOField.CSeq QStar)
    (h : TreeR.mkR s = TreeR.mkR t) :
    omegaTrackedRationalLimit (omegaOneEdgeCSeqTracked v c s) v =
      omegaTrackedRationalLimit (omegaOneEdgeCSeqTracked v c t) v := by
  rw [omegaOneEdgeCSeqTracked_limit, omegaOneEdgeCSeqTracked_limit, h]

end Rootless
end LocalStar
