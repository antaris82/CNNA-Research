import Phase3_0198.GenesisDRPRecordLogic

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless

namespace CNNA.SharedRecordCost.Calibrated

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "E" => omegaHaarCompletion_energy
variable (p : N) (g : FFLateralSite) (h : g.arity = o)
variable (f : TreeN) (hf : TreeN.PathLE g.arity f)
local notation "S" => ffDRPSourceOnly p g f
local notation "L" => fun a b n => ffDRPRecordE p g f a b n false
local notation "R" => fun a b n => ffDRPRecordE p g f a b n true
local notation "K" => ffDRPRecordGain g f
include h hf
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

theorem actual_scores (a b : F) (n : TreeN) :
    L a b n = K*(a*a) ∧ R a b n = K*(b*b) :=
    ff_drp_source_calibrated_register_energy p g h f hf a b n

theorem common_budget (a b : F) (n m : TreeN) :
    L a b n + R a b m = E p (S a b) := by
    rw [(actual_scores p g h f hf a b n).1,(actual_scores p g h f hf a b m).2,
        ff_drp_calibrated_source_energy p g h f hf]

theorem exclusion (a b q : F) (n m : TreeN) (hq : E p (S a b) < q+q) :
    ¬ (q ≤ L a b n ∧ q ≤ R a b m) := by
    intro ht
    have hb := TreeR.add_le_add ht.1 ht.2
    rw [common_budget p g h f hf a b n m] at hb
    exact TreeR.not_lt_of_le hb hq

theorem persistent_left (a b q : F) (n m : TreeN) (hq : q ≤ L a b n) :
    q ≤ L a b m := by
    rw [(actual_scores p g h f hf a b n).1] at hq
    rw [(actual_scores p g h f hf a b m).1]
    exact hq

theorem persistent_right (a b q : F) (n m : TreeN) (hq : q ≤ R a b n) :
    q ≤ R a b m := by
    rw [(actual_scores p g h f hf a b n).2] at hq
    rw [(actual_scores p g h f hf a b m).2]
    exact hq

theorem balanced_no_majority (a q : F) (n m : TreeN) (hq : E p (S a a) < q+q) :
    ¬ q ≤ L a a n ∧ ¬ q ≤ R a a m := by
    have he : L a a n = R a a m := by
        rw [(actual_scores p g h f hf a a n).1,(actual_scores p g h f hf a a m).2]
    have hn := exclusion p g h f hf a a q n m hq
    constructor
    · intro hl
      exact hn ⟨hl,by rw [← he]; exact hl⟩
    · intro hr
      exact hn ⟨by rw [he]; exact hr,hr⟩

omit hf in
theorem balanced_full_source (n m : TreeN) :
    let k := ffDRPRecordGain g TreeN.one
    let x := ffDRPSourceOnly p g TreeN.one 𝟙 𝟙
    𝟘 < k ∧ E p x = k+k ∧
        ffDRPRecordE p g TreeN.one 𝟙 𝟙 n false = k ∧
        ffDRPRecordE p g TreeN.one 𝟙 𝟙 m true = k ∧
        ∀ q : F, E p x < q+q →
            (¬ q ≤ ffDRPRecordE p g TreeN.one 𝟙 𝟙 n false) ∧
            ¬ q ≤ ffDRPRecordE p g TreeN.one 𝟙 𝟙 m true := by
    have hh : TreeN.PathLE g.arity TreeN.one := by rw [h]; exact TreeN.zero_le _
    dsimp only
    obtain ⟨hl,_⟩ := actual_scores p g h TreeN.one hh 𝟙 𝟙 n
    obtain ⟨_,hr⟩ := actual_scores p g h TreeN.one hh 𝟙 𝟙 m
    simp only [mul_one] at hl hr
    have he := common_budget p g h TreeN.one hh 𝟙 𝟙 n m
    change ffDRPRecordE p g TreeN.one 𝟙 𝟙 n false + ffDRPRecordE p g TreeN.one 𝟙 𝟙 m true = _ at he
    rw [hl,hr] at he
    exact ⟨ff_logic_gain_positive p g h,he.symm,hl,hr,
        fun q hq => balanced_no_majority p g h TreeN.one hh 𝟙 q n m hq⟩

omit hf in
theorem asymmetric_full_source (n m : TreeN) :
    let k := ffDRPRecordGain g TreeN.one
    let x := ffDRPSourceOnly p g TreeN.one 𝟙 𝟘
    𝟘 < k ∧ E p x < k+k ∧
        k ≤ ffDRPRecordE p g TreeN.one 𝟙 𝟘 n false ∧
        ¬ k ≤ ffDRPRecordE p g TreeN.one 𝟙 𝟘 m true := by
    have hh : TreeN.PathLE g.arity TreeN.one := by rw [h];exact TreeN.zero_le _
    dsimp only
    let k := ffDRPRecordGain g TreeN.one
    have hk : 𝟘 < k := ff_logic_gain_positive p g h
    obtain ⟨hl,_⟩ := actual_scores p g h TreeN.one hh 𝟙 𝟘 n
    obtain ⟨_,hr⟩ := actual_scores p g h TreeN.one hh 𝟙 𝟘 m
    simp only [mul_one,mul_zero] at hl hr
    have he := common_budget p g h TreeN.one hh 𝟙 𝟘 n m
    change ffDRPRecordE p g TreeN.one 𝟙 𝟘 n false + ffDRPRecordE p g TreeN.one 𝟙 𝟘 m true = _ at he
    rw [hl,hr,add_zero] at he
    have hb := TreeR.add_lt_add_right k hk
    rw [zero_add] at hb
    change ffDRPRecordGain g TreeN.one < ffDRPRecordGain g TreeN.one+ffDRPRecordGain g TreeN.one at hb
    have hB : E p (ffDRPSourceOnly p g TreeN.one 𝟙 𝟘) < k+k := by
        rw [← he]
        exact hb
    have hq : k ≤ ffDRPRecordE p g TreeN.one 𝟙 𝟘 n false := by rw [hl];exact TreeR.le_refl _
    exact ⟨hk,hB,hq,fun ht => exclusion p g h TreeN.one hh 𝟙 𝟘 k n m hB ⟨hq,ht⟩⟩

omit hf in
theorem asymmetric_initial_dark_then_majority :
    let x := ffDRPSourceOnly p g TreeN.one 𝟙 𝟘
    let k := ffDRPRecordGain g TreeN.one
    (∀ lane : Bool, omegaHaarCompletion_reminimize p (ffDRPRegisterCut g lane) x =
        omegaHaarCompletion_zero p) ∧ E p x < k+k ∧
    ∀ n : TreeN, k ≤ ffDRPRecordE p g TreeN.one 𝟙 𝟘 n false ∧
        ¬ k ≤ ffDRPRecordE p g TreeN.one 𝟙 𝟘 n true := by
    refine ⟨fun lane => ff_drp_source_initial_register_dark p g h TreeN.one 𝟙 𝟘 lane,
        (asymmetric_full_source p g h o o).2.1,?_⟩
    intro n
    exact (asymmetric_full_source p g h n n).2.2

end CNNA.SharedRecordCost.Calibrated
