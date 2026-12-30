import SignLogic
import Phase3_0209.PairLLPO

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
namespace CNNA.WordPolar

/-- The two formulations of pair-LLPO agree. -/
theorem disjointTests_iff_pairLLPO : DisjointTests ↔ CL43PairLLPO := by
  constructor
  · intro h p q hn
    rcases h p q (fun m n hm hq => hn ⟨⟨m,hm⟩,⟨n,hq⟩⟩) with hp | hq
    · exact Or.inl (fun ⟨i,hi⟩ => Bool.noConfusion ((hp i).symm.trans hi))
    · exact Or.inr (fun ⟨i,hi⟩ => Bool.noConfusion ((hq i).symm.trans hi))
  · intro h p q hn
    rcases h p q (fun ⟨⟨m,hm⟩,⟨n,hq⟩⟩ => hn m n hm hq) with hp | hq
    · exact Or.inl (fun m => bool_false_of_ne_true (fun hm => hp ⟨m,hm⟩))
    · exact Or.inr (fun n => bool_false_of_ne_true (fun hq' => hq ⟨n,hq'⟩))

/-- Deciding a weak sign of the discriminant has exactly the strength of the project's pair-LLPO. -/
theorem weak_sign_iff_pairLLPO :
    (∀ c : R, 𝟘 ≤ disc (𝟙:R) 𝟘 c ∨ disc (𝟙:R) 𝟘 c ≤ 𝟘) ↔ CL43PairLLPO :=
  weak_sign_iff_disjoint.trans disjointTests_iff_pairLLPO

/-- Naming the root in a vanishing product has the same strength. -/
theorem factor_membership_iff_pairLLPO : RealFactorMembership ↔ CL43PairLLPO :=
  factor_membership_iff_disjoint.trans disjointTests_iff_pairLLPO

end CNNA.WordPolar
