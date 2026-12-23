import Action13Scale

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
namespace CNNA.PaperEAction
local notation "F" => TreeR QStar
local notation "num" => (TreeR.natR : TreeN → F)

/-- When a receiver step is assigned duration σ and propagation speed v,
    one-way distances are v times elapsed receiver time. -/
def length (v σ : F) (d : TreeN) := v*(σ*num d)

/-- The receiver duration does not enter the pilot calibration. There is
    no implication that a receiver step and a turn have the same duration. -/
theorem separate {ε τ α : F} (hm : Matching ε τ α) (v σ γ : F) (d : TreeN) :
    Matching ε τ α ∧ length v (γ*σ) d = γ*length v σ d := by
  refine ⟨hm,?_⟩
  rw [length,length,mul_assoc γ,mul_left_comm v γ]

/-- At fixed ratio of time units and fixed propagation speed, a common
    dilation preserves both the action and energy times distance. -/
theorem dilation {ε τ α γ η : F} (hm : Matching ε τ α) (hi : η*γ = 𝟙)
    (v σ : F) (d : TreeN) :
    Matching (η*ε) (γ*τ) α ∧
    (γ*σ)*τ = σ*(γ*τ) ∧
    length v (γ*σ) d = γ*length v σ d ∧
    (η*ε)*length v (γ*σ) d = ε*length v σ d := by
  have he := (separate hm v σ γ d).2
  refine ⟨change_scale hm hi,?_,he,?_⟩
  · rw [mul_assoc,mul_left_comm γ σ]
  rw [he,mul_mul_mul_comm,hi,one_mul]

/-- Two valid calibrations need not give the same physical receiver
    length. Positive reference length is essential to this test. -/
theorem distinct {ε τ α v σ γ : F} (hm : Matching ε τ α) (d : TreeN)
    (hl : 𝟘 < length v σ d) (hg : 𝟙 < γ) :
    length v σ d < length v (γ*σ) d := by
  have he := TreeR.mul_lt_mul_of_pos_left hl hg
  rw [mul_one,mul_comm _ γ] at he
  rw [(separate hm v σ γ d).2]
  exact he

end CNNA.PaperEAction
