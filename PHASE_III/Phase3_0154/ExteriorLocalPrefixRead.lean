import Phase3_0154.ExteriorFixedSibling
import Phase3_0154.ExteriorWordBridge
import Phase3_0154.ExteriorEdgeDecoding
import Phase3_0154.ExteriorPacketExample

open CSR CRing TField TreeR ListOps
namespace LocalStar.Rootless
open Energy FTree Ground

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "W" => R248Word TreeN.zero
local notation "e" => p3daBinaryMode
local notation "c₀" => p3daBinaryChild
local notation "c₁" => cnnaBinaryOne
local notation "sixQ" => (((𝟙+𝟙)+𝟙)*(𝟙+𝟙) : QStar)
local notation "q4" => TreeN.two

def ffExtraLabel : Child (r248Arity q4) :=
    ⟨TreeN.two, by decide +kernel⟩

theorem ff_extra_label_large : ¬ TreeN.PathLT ffExtraLabel.idx (r248Arity TreeN.zero) := by
    decide +kernel

def ffPrefixAnchor (side : Bool) : W := [c₀,if side then c₁ else c₀]

private theorem ff_left_prefix_sep :
    ¬ ∃ s, ffPrefixAnchor false = appL s (ffPrefixAnchor true) :=
    ff_no_suffix_by_reverse _ _ (by decide +kernel)

private theorem ff_right_prefix_sep :
    ¬ ∃ s, ffPrefixAnchor true = appL s (ffPrefixAnchor false) :=
    ff_no_suffix_by_reverse _ _ (by decide +kernel)

theorem ff_eval_read (o : N) (s : P3exQ) (side : Bool) :
    ffReadExtra o TreeN.zero q4 (ffPrefixAnchor side) ffExtraLabel.idx (p3exEvalQ o s) =
      TreeR.ofQ (if side then s.2.2.2.2 else s.2.2.2.1) := by
    obtain ⟨a,b,c,u,v⟩ := s
    have hz (w : W) (sg : Bool) :
        ffReadExtra o TreeN.zero q4 (ffPrefixAnchor sg) ffExtraLabel.idx (e o w)=𝟘 :=
      ff_read_extra_fixed_zero o _ _ _ _ ff_extra_label_large _ (p3da_binary_mode_fixed o w)
    have h₀ := ff_read_extra_own o TreeN.zero q4 (TreeN.zero_le _) c₀ [c₀] ffExtraLabel ff_extra_label_large
    have h₁ := ff_read_extra_own o TreeN.zero q4 (TreeN.zero_le _) c₀ [c₁] ffExtraLabel ff_extra_label_large
    have h₂ := ff_read_extra_other o TreeN.zero q4 (TreeN.zero_le _) (ffPrefixAnchor false)
      (ffPrefixAnchor true) ffExtraLabel.idx ff_left_prefix_sep
    have h₃ := ff_read_extra_other o TreeN.zero q4 (TreeN.zero_le _) (ffPrefixAnchor true)
      (ffPrefixAnchor false) ffExtraLabel.idx ff_right_prefix_sep
    change ffReadExtra o TreeN.zero q4 (ffPrefixAnchor false) ffExtraLabel.idx
      (r249Profile o TreeN.zero q4 (TreeN.zero_le _) [c₀,c₁]) = 𝟘 at h₂
    change ffReadExtra o TreeN.zero q4 (ffPrefixAnchor true) ffExtraLabel.idx
      (r249Profile o TreeN.zero q4 (TreeN.zero_le _) [c₀,c₀]) = 𝟘 at h₃
    cases side
    · simp only [p3exEvalQ,ff_read_extra_add,ff_read_extra_scale,hz,mul_zero,zero_add]
      change TreeR.ofQ u * (ffReadExtra o _ _ (ffPrefixAnchor false) _ _) +
          TreeR.ofQ v * (ffReadExtra o _ _ (ffPrefixAnchor false) _ _) = TreeR.ofQ u
      rw [h₂]
      change TreeR.ofQ u * (ffReadExtra o _ _ [c₀,c₀] _ _) + TreeR.ofQ v * 𝟘 = _
      rw [h₀,mul_zero,add_zero,mul_one]
    · simp only [p3exEvalQ,ff_read_extra_add,ff_read_extra_scale,hz,mul_zero,zero_add]
      change TreeR.ofQ u * (ffReadExtra o _ _ (ffPrefixAnchor true) _ _) +
          TreeR.ofQ v * (ffReadExtra o _ _ (ffPrefixAnchor true) _ _) = TreeR.ofQ v
      rw [h₃]
      change TreeR.ofQ u * 𝟘 + TreeR.ofQ v * (ffReadExtra o _ _ [c₀,c₁] _ _) = _
      rw [h₁,mul_zero,zero_add,mul_one]

local notation "nineQ" => ((TreeQ.ofZ (TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.two)))))))))) : QStar)

private theorem ff_native_nonzero (z : TreeZ) (h : z ≠ 𝟘) : (TreeQ.ofZ z : QStar) ≠ 𝟘 :=
    fun hz => h (TreeQ.ofZ_injective (show TreeQ.ofZ z = TreeQ.ofZ (𝟘 : TreeZ) from hz))

private theorem ff_ofQ_nonzero (z : QStar) (hz : z ≠ 𝟘) : TreeR.ofQ z ≠ 𝟘 :=
    fun h => hz (TreeR.ofQ_injective (h.trans TreeR.ofQ_zero.symm))

def ffLocalRun (o : N) (gs : List CNNAExterior.Letter) : H o :=
    p3exRunCuts o (gs.map (p3exCut o)) (e o [c₀])

private theorem ff_local_run_eval (o : N) (gs : List CNNAExterior.Letter) :
    ffLocalRun o gs = p3exEvalQ o (gs.foldl p3exStepQ (𝟘,𝟙,𝟘,𝟘,𝟘)) := by
    have h := p3ex_actual_fold o gs (𝟘,𝟙,𝟘,𝟘,𝟘)
    have hinput : p3exEvalQ o (𝟘,𝟙,𝟘,𝟘,𝟘) = e o [c₀] := by
        simp only [p3exEvalQ,TreeR.ofQ_zero,TreeR.ofQ_one,omegaHaarCompletion_scale_zero,
          omegaHaarCompletion_scale_one,omegaHaarCompletion_add_zero,omegaHaarCompletion_zero_add]
    rw [hinput,p3ex_actual_word_existing] at h
    exact h

def ffSiblingOutside (n : TreeN) (side : Bool) : TreeZ :=
    if side then (ffSiblingState n).2.2.2.2 else (ffSiblingState n).2.2.2.1

theorem ff_local_scaled_read (o : N) (n : TreeN) (side : Bool) :
    TreeR.ofQ nineQ * ffReadExtra o TreeN.zero q4 (ffPrefixAnchor side) ffExtraLabel.idx
      (ffLocalRun o (WordPre.takeT n CNNAExterior.word)) =
        TreeR.ofQ (TreeQ.ofZ (ffSiblingOutside n side)) := by
    rw [ff_local_run_eval,ff_eval_read]
    have h := ff_sibling_scaled_prefix n
    cases side
    · have h₀ := congrArg (fun x : P3exQ => x.2.2.2.1) h
      rw [← TreeR.ofQ_mul]
      exact congrArg TreeR.ofQ h₀
    · have h₁ := congrArg (fun x : P3exQ => x.2.2.2.2) h
      rw [← TreeR.ofQ_mul]
      exact congrArg TreeR.ofQ h₁

theorem ff_local_read_nonzero (o : N) (n : TreeN) (side : Bool)
    (hs : ffSiblingOutside n side ≠ 𝟘) :
    ffReadExtra o TreeN.zero q4 (ffPrefixAnchor side) ffExtraLabel.idx
      (ffLocalRun o (WordPre.takeT n CNNAExterior.word)) ≠ 𝟘 := by
    intro hz
    have he := ff_local_scaled_read o n side
    rw [hz,mul_zero] at he
    exact ff_ofQ_nonzero _ (ff_native_nonzero _ hs) he.symm

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_eval_read
#print axioms LocalStar.Rootless.ff_extra_label_large
#print axioms LocalStar.Rootless.ff_local_read_nonzero
#print axioms LocalStar.Rootless.ff_local_scaled_read
