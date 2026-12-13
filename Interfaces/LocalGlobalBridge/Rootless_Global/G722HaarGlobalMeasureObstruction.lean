import Rootless_Global.G711HaarSectorMeasureCompatibility

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

theorem r186UniformMass_no_positive (m M : TreeR QStar) (h : ∀ n : TreeN, TreeR.natR n * m ≤ M)
    (hm : 𝟘 < m) (r : TreeR QStar) (hr : r*m = 𝟙) : False := by
  obtain ⟨n,hn⟩ := TreeR.archimedean (r*M)
  have hh := TreeR.mul_lt_mul_of_pos_left hm hn
  rw [← mul_assoc, mul_comm m r,hr,one_mul,mul_comm m (TreeR.natR n)] at hh
  exact TreeR.not_lt_of_le (h n) hh

theorem r186UniformRationalMass_zero (m M : QStar) (hm : 𝟘 ≤ m)
    (h : ∀ n : TreeN, natCast n*m ≤ M) : m = 𝟘 := by
  apply le_antisymm _ hm
  apply TOField.le_of_not_lt
  intro hp
  have hi : TreeR.ofQ (inv m) * TreeR.ofQ m = 𝟙 := by
    rw [← TreeR.ofQ_mul,LocalStar.inv_mul_self (ne_zero_of_pos hp),TreeR.ofQ_one]
  apply r186UniformMass_no_positive (TreeR.ofQ m) (TreeR.ofQ M) _ (TreeR.ofQ_lt_ofQ hp) (TreeR.ofQ (inv m)) hi
  intro n
  unfold TreeR.natR
  rw [← TreeR.ofQ_mul]
  exact TreeR.ofQ_le_ofQ (h n)

theorem r186UniformRationalChildMass_bound (m M : QStar) (hm : 𝟘 ≤ m)
    (h : ∀ q : TreeN, FinSum.sumC q (fun _ : Child q => m) ≤ M) : m = 𝟘 := by
  apply r186UniformRationalMass_zero m M hm
  intro n
  have he := h n
  rw [LocalStar.sumC_const] at he
  exact he

end Rootless
end LocalStar
