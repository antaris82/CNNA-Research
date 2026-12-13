import Rootless_Global.G217InfiniteEqualChildEnergy

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- The explicit duplicate-free list of all child labels below `n`. -/
def omegaChildPrefix : TreeN → List TreeN
  | [] => []
  | _ :: n => n :: omegaChildPrefix n

theorem omegaChildPrefix_lt :
    ∀ (n k : TreeN), InL k (omegaChildPrefix n) → TreeN.PathLT k n
  | [], _, h => h.elim
  | c :: n, k, h => by
      rw [UnaryPath.cons_eq_extend c n]
      cases h with
      | inl he =>
          rw [he]
          exact TreeN.lt_succ_self n
      | inr hr =>
          exact TreeN.lt_trans (omegaChildPrefix_lt n k hr) (TreeN.lt_succ_self n)

theorem omegaChildPrefix_nodup : ∀ n : TreeN, NodupL (omegaChildPrefix n)
  | [] => trivial
  | _ :: n =>
      ⟨fun h => TreeN.lt_irrefl n (omegaChildPrefix_lt n n h),
        omegaChildPrefix_nodup n⟩

theorem omegaChildPrefix_count : ∀ n : TreeN, countL (omegaChildPrefix n) = n
  | [] => rfl
  | c :: n => by
      change TreeN.succ (countL (omegaChildPrefix n)) = c :: n
      rw [omegaChildPrefix_count n, UnaryPath.cons_eq_extend c n]

/-- **Infinite sibling pinning.** If ALL Ω-children of `v` carry the value
    `c` and the primitive energy of `U` is bounded, then `U v = c`. -/
theorem omegaAllChildrenEqual_forces_parent
    (v : OmegaNode TreeN.zero)
    (U : OmegaNode TreeN.zero → QStar) (c E : QStar)
    (hc : ∀ k : TreeN, U (omegaStep TreeN.zero v k) = c)
    (hE : omegaEnergyBound TreeN.zero U E) :
    U v = c := by
  let s : QStar := (U v + -c) * (U v + -c)
  have hs0 : 𝟘 ≤ s := LocalStar.mul_self_nonneg _
  have hnot : ¬ (𝟘 < s) := by
    intro hpos
    have hsne : s ≠ 𝟘 := (TOField.ne_of_lt hpos).symm
    let A : TreeN := archBound (inv s * E)
    let N : TreeN := TreeN.succ A
    have hne : ∃ k, InL k (omegaChildPrefix N) := ⟨A, Or.inl rfl⟩
    have hb := omegaAllChildrenEqual_finite_energy_bound v U c E hc hE
      (omegaChildPrefix N) hne (omegaChildPrefix_nodup N)
    rw [omegaChildPrefix_count N] at hb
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

