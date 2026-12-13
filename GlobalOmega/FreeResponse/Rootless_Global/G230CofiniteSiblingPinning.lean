import Rootless_Global.G219InfiniteSiblingPinning

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

def omegaFreshChildFamily (xs : List TreeN) : TreeN → List TreeN
  | [] => []
  | _ :: n =>
      let rest := omegaFreshChildFamily xs n
      omegaFreshChildLabel (appL xs rest) :: rest

theorem omegaFreshChildFamily_count (xs : List TreeN) :
    ∀ n, countL (omegaFreshChildFamily xs n) = n
  | [] => rfl
  | c :: n => by
      change TreeN.succ (countL (omegaFreshChildFamily xs n)) = c :: n
      rw [omegaFreshChildFamily_count xs n, UnaryPath.cons_eq_extend c n]

theorem omegaFreshChildFamily_nodup (xs : List TreeN) :
    ∀ n, NodupL (omegaFreshChildFamily xs n)
  | [] => trivial
  | _ :: n => by
      change ¬ InL (omegaFreshChildLabel (appL xs (omegaFreshChildFamily xs n)))
        (omegaFreshChildFamily xs n) ∧ NodupL (omegaFreshChildFamily xs n)
      constructor
      · intro hm
        exact omegaFreshChildLabel_not_mem (appL xs (omegaFreshChildFamily xs n))
          (inL_appL_right xs hm)
      · exact omegaFreshChildFamily_nodup xs n

theorem omegaFreshChildFamily_disjoint (xs : List TreeN) :
    ∀ n k, InL k (omegaFreshChildFamily xs n) → ¬ InL k xs
  | [], _, hm => False.elim hm
  | _ :: n, k, hm => by
      change k = omegaFreshChildLabel (appL xs (omegaFreshChildFamily xs n)) ∨
        InL k (omegaFreshChildFamily xs n) at hm
      cases hm with
      | inl he =>
          subst k
          intro hx
          exact omegaFreshChildLabel_not_mem (appL xs (omegaFreshChildFamily xs n))
            (inL_appL_left (omegaFreshChildFamily xs n) hx)
      | inr ht => exact omegaFreshChildFamily_disjoint xs n k ht

theorem omegaCofiniteChildrenEqual_forces_parent
    (v : OmegaNode TreeN.zero) (xs : List TreeN)
    (U : OmegaNode TreeN.zero → QStar) (c E : QStar)
    (hc : ∀ k : TreeN, ¬ InL k xs → U (omegaStep TreeN.zero v k) = c)
    (hE : omegaEnergyBound TreeN.zero U E) :
    U v = c := by
  let s : QStar := (U v + -c) * (U v + -c)
  have hs0 : 𝟘 ≤ s := LocalStar.mul_self_nonneg _
  have hnot : ¬ (𝟘 < s) := by
    intro hpos
    have hsne : s ≠ 𝟘 := (TOField.ne_of_lt hpos).symm
    let A : TreeN := archBound (inv s * E)
    let N : TreeN := TreeN.succ A
    have hne : ∃ k, InL k (omegaFreshChildFamily xs N) := by
      refine ⟨omegaFreshChildLabel (appL xs (omegaFreshChildFamily xs A)), ?_⟩
      exact Or.inl rfl
    have hb := omegaEqualChildFamily_energy_bound v (omegaFreshChildFamily xs N)
      hne (omegaFreshChildFamily_nodup xs N) U c E
      (fun k hk => hc k (omegaFreshChildFamily_disjoint xs N k hk)) hE
    rw [omegaFreshChildFamily_count xs N] at hb
    have h1 := TOField.mul_le_mul_of_nonneg_left
      (TOField.le_of_lt (TOField.inv_pos hpos)) hb
    change inv s * (natCast N * s) ≤ inv s * E at h1
    rw [mul_comm (natCast N) s, ← mul_assoc, LocalStar.inv_mul_self hsne,
      one_mul] at h1
    have h2 : (natCast N : QStar) ≤ natCast A :=
      TOField.le_trans h1 (TOField.le_archBound (inv s * E))
    exact TOField.not_lt_of_le h2 (TOField.natCast_lt (TreeN.lt_succ_self A))
  have hzero : s = 𝟘 :=
    TOField.le_antisymm (TOField.le_of_not_lt hnot) hs0
  have hd : U v + -c = 𝟘 := LocalStar.eq_zero_of_mul_self_eq_zero hzero
  calc
    U v = (U v + -c) + c := (LocalStar.sub_add_cancel' (U v) c).symm
    _ = 𝟘 + c := by rw [hd]
    _ = c := zero_add c

end Rootless
end LocalStar
