import Rootless_Global.G457HaarCommonCutDtN
import RESEARCH_R228_P55_CLASSIFICATION.R228_SectorFiniteDensity
import RESEARCH_R228_P55_CLASSIFICATION.R228_FiniteBlocks
import RESEARCH_R248_GENERAL_ARITY.R248_AncestorInput
import RESEARCH_R248_GENERAL_ARITY.R248_ProfileTruncation

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground PolyId

abbrev r249P (b : TreeN) : QStar := natCast (r248Arity b)
abbrev r249M (b : TreeN) : QStar := natCast (TreeN.succ b)
abbrev r249Base (o : OmegaNode TreeN.zero) (b : TreeN) : OmegaHaarAnchorIndex := ⟨o,b⟩
abbrev r249Block (o : OmegaNode TreeN.zero) (b : TreeN) (w : R248Word b) (A : TreeN → QStar) : R174Vector o :=
  r228Block o (r249Base o b) w A

theorem r249_finite_energy (o : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (f : FinPot (r248Arity a.b)) (hf : OmegaHaarFiniteBalanced f) :
    omegaHaarCompletion_energy o (r228Finite o a f hf) = TreeR.ofQ (omegaHaarFiniteEnergyPair f f) := by
  unfold r228Finite
  rw [r228_includeNamed_eq_union,omegaHaarCompletion_energy_includeUnion]
  let hq : (𝟘 : QStar) < natCast (r248Arity a.b) := natCast_pos (TreeN.zero_lt_succ _)
  let hp := le_of_lt (omegaHaarBranching_sub_one_pos a.b)
  change cnorm2 (Comp.transfer (omegaHaarEnergyForm_dom_form hq hp)
    (Energy.embed (omegaHaarStageForm a.b) f)) = _
  erw [transfer_embed]
  unfold cnorm2
  exact cpair_embed _ _

theorem r249_finite_pair (o : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (f g : FinPot (r248Arity a.b)) (hf : OmegaHaarFiniteBalanced f) (hg : OmegaHaarFiniteBalanced g) :
    omegaHaarCompletion_pair o (r228Finite o a f hf) (r228Finite o a g hg) =
      TreeR.ofQ (omegaHaarFiniteEnergyPair f g) := by
  unfold omegaHaarCompletion_pair
  rw [← r228_finite_add o a f g hf hg,r249_finite_energy,r249_finite_energy,r249_finite_energy,
    ← TreeR.ofQ_neg,← TreeR.ofQ_add,← TreeR.ofQ_neg,← TreeR.ofQ_add,← TreeR.ofQ_mul,
    omegaHaarFiniteEnergyPair_polarize]

theorem r249_block_pair_same (o : OmegaNode TreeN.zero) (b : TreeN) (w : R248Word b) (A B : TreeN → QStar)
    (hA : FinSum.sumC (r248Arity b) (fun c => A c.idx) = 𝟘)
    (hB : FinSum.sumC (r248Arity b) (fun c => B c.idx) = 𝟘) :
    omegaHaarCompletion_pair o (r249Block o b w A) (r249Block o b w B) =
      TreeR.ofQ ((𝟙 + -inv (r249P b))*FinSum.sumC (r248Arity b) (fun c => A c.idx*B c.idx)) := by
  unfold r249Block r228Block
  refine (r249_finite_pair o (r249Base o b) (r228BlockPot b w A) (r228BlockPot b w B) (omegaHaarWordPot_balanced _) (omegaHaarWordPot_balanced _)).trans ?_
  apply congrArg TreeR.ofQ
  let hq : (𝟘 : QStar) < natCast (r248Arity b) := natCast_pos (TreeN.zero_lt_succ _)
  change omegaHaarFiniteEnergyPair (omegaCylinderCodePot hq (omegaHaarBlockCode w A))
    (omegaCylinderCodePot hq (omegaHaarBlockCode w B)) = _
  rw [omegaHaarFiniteEnergyPair_block_test hq w A hA,omegaHaarWeightedPair_block_test hq w A hA,
    ← mul_assoc,omegaHaarEnergyRate_weight _ _ hq]
  apply congrArg (fun x : QStar => (𝟙 + -inv (r249P b))*x)
  apply FinSum.sumC_congr
  intro c
  rw [omegaHaarBlockCodePot_values hq w B hB,omegaHaarBlockValue_child]

theorem r249_block_pair_distinct (o : OmegaNode TreeN.zero) (b : TreeN) (u v : R248Word b) (A B : TreeN → QStar)
    (hA : FinSum.sumC (r248Arity b) (fun c => A c.idx) = 𝟘)
    (hB : FinSum.sumC (r248Arity b) (fun c => B c.idx) = 𝟘) (hne : u ≠ v) :
    omegaHaarCompletion_pair o (r249Block o b u A) (r249Block o b v B) = 𝟘 := by
  unfold r249Block r228Block
  refine (r249_finite_pair o (r249Base o b) (r228BlockPot b u A) (r228BlockPot b v B) (omegaHaarWordPot_balanced _) (omegaHaarWordPot_balanced _)).trans ?_
  rw [← TreeR.ofQ_zero]
  apply congrArg TreeR.ofQ
  let hq : (𝟘 : QStar) < natCast (r248Arity b) := natCast_pos (TreeN.zero_lt_succ _)
  change omegaHaarFiniteEnergyPair (omegaCylinderCodePot hq (omegaHaarBlockCode u A))
    (omegaCylinderCodePot hq (omegaHaarBlockCode v B)) = _
  rw [omegaHaarFiniteEnergyPair_block_test hq u A hA,omegaHaarWeightedPair_block_test hq u A hA]
  have hz : FinSum.sumC (r248Arity b) (fun c => A c.idx*(omegaCylinderCodePot hq (omegaHaarBlockCode v B)).fn (c::u)) = 𝟘 := by
    apply LocalStar.sumC_eq_zero
    intro c
    rw [omegaHaarBlockCodePot_values hq v B hB]
    change A c.idx * (if u = v then B c.idx else 𝟘) = 𝟘
    rw [ite_eq_right hne,mul_zero]
  rw [hz,mul_zero,mul_zero]

def r249Table (b : TreeN) (c : Child (r248Arity b)) : OmegaFiniteSectorAmplitude b :=
  fun j => inv (r249M b)*(r249P b*FinSum.delta c 𝟙 j + -𝟙)

def r249Amplitude (b : TreeN) (c : Child (r248Arity b)) : TreeN → QStar :=
  omegaFiniteSectorAmplitudeExtend b (r249Table b c)

theorem r249_p_minus_one (b : TreeN) : r249P b + -𝟙 = r249M b := by
  change (𝟙 + r249M b) + -𝟙 = r249M b
  rw [add_comm (𝟙 : QStar) (r249M b),CRing.add_sub_cancel_right]

theorem r249_table_balanced (b : TreeN) (c : Child (r248Arity b)) :
    FinSum.sumC (r248Arity b) (r249Table b c) = 𝟘 := by
  unfold r249Table
  rw [FinSum.sumC_mul_left,FinSum.sumC_add,FinSum.sumC_mul_left,FinSum.sumC_delta,LocalStar.sumC_const,
    mul_one,mul_neg,mul_one,add_neg_cancel,mul_zero]

theorem r249_amp_at (b : TreeN) (c j : Child (r248Arity b)) : r249Amplitude b c j.idx = r249Table b c j :=
  congrFun (omegaFiniteSectorAmplitudeTable_extend b (r249Table b c)) j

theorem r249_amp_balanced (b : TreeN) (c : Child (r248Arity b)) :
    FinSum.sumC (r248Arity b) (fun j => r249Amplitude b c j.idx) = 𝟘 :=
  (FinSum.sumC_congr (r249_amp_at b c)).trans (r249_table_balanced b c)

theorem r249_amp_selected (b : TreeN) (c : Child (r248Arity b)) : r249Amplitude b c c.idx = 𝟙 := by
  rw [r249_amp_at]
  unfold r249Table
  rw [FinSum.delta_self,mul_one,r249_p_minus_one,inv_mul_cancel' (TField.natCast_succ_ne_zero (K := QStar) b)]

theorem r249_amp_other (b : TreeN) (c j : Child (r248Arity b)) (hne : j ≠ c) :
    r249Amplitude b c j.idx = -inv (r249M b) := by
  rw [r249_amp_at]
  unfold r249Table
  rw [FinSum.delta_ne 𝟙 hne,mul_zero,zero_add,mul_neg,mul_one]

theorem r249_table_pair (b : TreeN) (c : Child (r248Arity b)) (A : TreeN → QStar)
    (hA : FinSum.sumC (r248Arity b) (fun j => A j.idx) = 𝟘) :
    (𝟙 + -inv (r249P b))*FinSum.sumC (r248Arity b) (fun j => A j.idx*r249Amplitude b c j.idx) = A c.idx := by
  have hsum : FinSum.sumC (r248Arity b) (fun j => A j.idx*r249Amplitude b c j.idx) =
      inv (r249M b)*(r249P b*A c.idx) := by
    calc
      _ = FinSum.sumC (r248Arity b) (fun j => inv (r249M b)*(r249P b*(A j.idx*FinSum.delta c 𝟙 j) + -A j.idx)) := by
        apply FinSum.sumC_congr
        intro j
        rw [r249_amp_at]
        unfold r249Table
        rw [mul_left_comm (A j.idx) (inv (r249M b)),left_distrib (A j.idx),mul_neg,mul_one,
          mul_left_comm (A j.idx) (r249P b)]
      _ = _ := by
        rw [FinSum.sumC_mul_left,FinSum.sumC_add,FinSum.sumC_mul_left,LocalStar.sumC_mul_delta,
          FinSum.sumC_neg,hA,neg_zero,add_zero]
  have hp : r249P b ≠ 𝟘 := omegaNoteArity_ne_zero (TreeN.succ b)
  have hm : r249M b ≠ 𝟘 := TField.natCast_succ_ne_zero (K := QStar) b
  have he : (𝟙 + -inv (r249P b))*r249P b = r249M b := by
    rw [right_distrib,one_mul,neg_mul,inv_mul_cancel' hp,r249_p_minus_one]
  rw [hsum,mul_left_comm (𝟙 + -inv (r249P b)) (inv (r249M b)),
    ← mul_assoc (𝟙 + -inv (r249P b)) (r249P b),he,LocalStar.inv_mul_mul_self hm]

def r249Eval (o : OmegaNode TreeN.zero) (b : TreeN) (w : R248Word b) (c : Child (r248Arity b)) : R174Vector o :=
  r249Block o b w (r249Amplitude b c)

theorem r249_eval_pair (o : OmegaNode TreeN.zero) (b : TreeN) (w : R248Word b) (c : Child (r248Arity b))
    (A : TreeN → QStar) (hA : FinSum.sumC (r248Arity b) (fun j => A j.idx) = 𝟘) :
    omegaHaarCompletion_pair o (r249Block o b w A) (r249Eval o b w c) = TreeR.ofQ (A c.idx) := by
  unfold r249Eval
  rw [r249_block_pair_same o b w A _ hA (r249_amp_balanced b c),r249_table_pair b c A hA]

theorem r249_eval_unit (o : OmegaNode TreeN.zero) (b : TreeN) (w : R248Word b) (c : Child (r248Arity b)) :
    omegaHaarCompletion_pair o (r249Eval o b w c) (r249Eval o b w c) = 𝟙 := by
  change omegaHaarCompletion_pair o (r249Block o b w (r249Amplitude b c)) (r249Eval o b w c) = _
  rw [r249_eval_pair o b w c _ (r249_amp_balanced b c),r249_amp_selected,TreeR.ofQ_one]

theorem r249_eval_fixed (o : OmegaNode TreeN.zero) (b : TreeN) (w : R248Word b) (c : Child (r248Arity b)) :
    omegaHaarCompletion_reminimize o (r249Base o b) (r249Eval o b w c) = r249Eval o b w c :=
  r228_block_fixed o (r249Base o b) w _

end LocalStar.Rootless
