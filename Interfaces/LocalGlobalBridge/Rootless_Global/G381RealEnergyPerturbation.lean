import Rootless_Global.G379RealFiniteProbePolarization

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

theorem omegaRealSquare_upper_budget (r s a d : TreeR QStar) (hr : 𝟘 ≤ r)
    (hrs : r * s = 𝟙) :
    (a + d) * (a + d) ≤ a * a + (r * (a * a) + (𝟙 + s) * (d * d)) := by
  have h := omegaRealYoung_lower r s a (-d) hr hrs
  rw [neg_mul_neg, mul_neg, mul_neg] at h
  have hc := TreeR.add_le_add_right (omegaRealTwo * (a * d)) h
  rw [zero_add, add_assoc, neg_add_cancel, add_zero] at hc
  have ht := TreeR.add_le_add_left (a * a) (TreeR.add_le_add_right (d * d) hc)
  have hleft : a * a + (omegaRealTwo * (a * d) + d * d) = (a + d) * (a + d) := by
    unfold omegaRealTwo
    rw [add_mul_self, add_assoc]
  have hright : a * a + (r * (a * a) + s * (d * d) + d * d) =
      a * a + (r * (a * a) + (𝟙 + s) * (d * d)) := by
    rw [right_distrib, one_mul, add_assoc (r * (a * a)), add_comm (d * d)]
  rw [hleft, hright] at ht
  exact ht

theorem omegaRealSumSquare_upper_budget {α : Type} (L : List α)
    (a d : α → TreeR QStar) (r s : TreeR QStar) (hr : 𝟘 ≤ r) (hrs : r * s = 𝟙) :
    SComplex.sumRL L (fun x => (a x + d x) * (a x + d x)) ≤
      SComplex.sumRL L (fun x => a x * a x) +
      (r * SComplex.sumRL L (fun x => a x * a x) +
        (𝟙 + s) * SComplex.sumRL L (fun x => d x * d x)) := by
  have h := SComplex.sumRL_le L (fun x _ => omegaRealSquare_upper_budget r s (a x) (d x) hr hrs)
  rw [SComplex.sumRL_add, SComplex.sumRL_add, SComplex.sumRL_mul_left, SComplex.sumRL_mul_left] at h
  exact h

theorem omegaRealSumSquare_budget_uniform (M : QStar) (hM : 𝟘 ≤ M) (k : TreeN) :
    ∃ j : TreeN, ∀ {α : Type} (L : List α) (a d : α → TreeR QStar),
      SComplex.sumRL L (fun x => a x * a x) ≤ TreeR.ofQ M →
      SComplex.sumRL L (fun x => d x * d x) ≤ TreeR.ofQ (eps (K := QStar) j) →
      SComplex.sumRL L (fun x => (a x + d x) * (a x + d x)) ≤
        SComplex.sumRL L (fun x => a x * a x) + TreeR.ofQ (eps (K := QStar) k) := by
  let l := TreeN.succ k
  obtain ⟨i,hi⟩ := omegaRational_scaled_eps M hM l
  let r : QStar := eps i
  let s : QStar := inv r
  have hr : 𝟘 < r := eps_pos i
  have hs : 𝟘 ≤ s := le_of_lt (inv_pos hr)
  have h1s : 𝟘 ≤ (𝟙 : QStar) + s := by
    have h := add_le_add (zero_le_one (K := QStar)) hs
    rw [add_zero] at h
    exact h
  obtain ⟨j,hj⟩ := omegaRational_scaled_eps (𝟙+s) h1s l
  refine ⟨j,?_⟩
  intro α L a d ha hd
  have ht := omegaRealSumSquare_upper_budget L a d (TreeR.ofQ r) (TreeR.ofQ s)
    (TreeR.ofQ_le_ofQ (le_of_lt hr)) (by rw [← TreeR.ofQ_mul, mul_inv_self (ne_zero_of_pos hr), TreeR.ofQ_one])
  have hb₁ := TreeR.mul_le_mul_of_nonneg_left (TreeR.ofQ_le_ofQ (le_of_lt hr)) ha
  rw [← TreeR.ofQ_mul] at hb₁
  have hb₂ := TreeR.mul_le_mul_of_nonneg_left (TreeR.ofQ_le_ofQ h1s) hd
  rw [← TreeR.ofQ_mul] at hb₂
  have hu₁ : TreeR.ofQ (r * M) ≤ TreeR.ofQ (eps (K := QStar) l) := TreeR.ofQ_le_ofQ (by rw [mul_comm]; exact hi)
  have hu₂ : TreeR.ofQ ((𝟙 + s) * eps j) ≤ TreeR.ofQ (eps (K := QStar) l) := TreeR.ofQ_le_ofQ hj
  have hb := TreeR.add_le_add (TreeR.le_trans hb₁ hu₁) (TreeR.le_trans hb₂ hu₂)
  rw [TreeR.ofQ_add (𝟙 : QStar) s, TreeR.ofQ_one,
    ← TreeR.ofQ_add (eps (K := QStar) l) (eps l), eps_succ_add] at hb
  exact TreeR.le_trans ht (TreeR.add_le_add_left _ hb)

theorem omegaRealEnergyOn_perturbation_uniform (M : QStar) (hM : 𝟘 ≤ M) (k : TreeN) :
    ∃ j : TreeN, ∀ (A B : OmegaNode TreeN.zero → TreeR QStar)
      (F : List (OmegaOrientedEdge TreeN.zero)),
      omegaRealEnergyOn B F ≤ TreeR.ofQ M →
      omegaRealEnergyOn (fun v => A v + -B v) F ≤ TreeR.ofQ (eps (K := QStar) j) →
      omegaRealEnergyOn A F ≤ omegaRealEnergyOn B F + TreeR.ofQ (eps (K := QStar) k) := by
  obtain ⟨j,hj⟩ := omegaRealSumSquare_budget_uniform M hM k
  refine ⟨j,?_⟩
  intro A B F hB hD
  let D := fun v => A v + -B v
  have h := hj F (omegaRealEdgeDrop B) (omegaRealEdgeDrop D) hB hD
  have he : SComplex.sumRL F (fun e => (omegaRealEdgeDrop B e + omegaRealEdgeDrop D e) *
      (omegaRealEdgeDrop B e + omegaRealEdgeDrop D e)) = omegaRealEnergyOn A F := by
    unfold omegaRealEnergyOn
    apply SComplex.sumRL_congr F
    intro e _
    unfold omegaRealEdgeCost
    change (omegaRealEdgeDrop B e + omegaRealEdgeDrop (fun v => A v + -B v) e) *
      (omegaRealEdgeDrop B e + omegaRealEdgeDrop (fun v => A v + -B v) e) =
        omegaRealEdgeDrop A e * omegaRealEdgeDrop A e
    rw [omegaRealEdgeDrop_sub, add_comm (omegaRealEdgeDrop B e), LocalStar.sub_add_cancel']
  rw [he] at h
  exact h

theorem omegaRealClose_residual_square (a b : TreeR QStar) (i : TreeN)
    (h : TreeR.RClose a b (eps (K := QStar) (TreeN.succ i))) :
    (a + -b) * (a + -b) ≤ TreeR.ofQ (eps (K := QStar) (i+i)) := by
  let d := eps (K := QStar) (TreeN.succ i)
  have hd := eps_nonneg (K := QStar) (TreeN.succ i)
  have h0 : omegaRealClip d hd (𝟘 : TreeR QStar) = 𝟘 := by
    apply omegaRealClip_eq
    · have hn := TOField.neg_le_neg hd
      rw [neg_zero] at hn
      exact TreeR.ofQ_le_ofQ hn
    · exact TreeR.ofQ_le_ofQ hd
  have ht := omegaRealClip_square_small d hd (a + -b) 𝟘
  rw [omegaRealClose_residual_clip a b d hd h, h0, neg_zero, add_zero, eps_succ_add, ← eps_add] at ht
  exact ht

theorem omegaRealSquare_approx_from_close (a : TreeR QStar) (k : TreeN) :
    ∃ i : TreeN, ∀ b : TreeR QStar, TreeR.RClose a b (eps (K := QStar) i) →
      a * a ≤ b * b + TreeR.ofQ (eps (K := QStar) k) := by
  obtain ⟨N,hN⟩ := TreeR.archimedean (a*a)
  let B : QStar := natCast N
  let M := omegaGeneralTwo * B + omegaGeneralTwo
  have hB : a*a ≤ TreeR.ofQ B := TreeR.le_of_lt hN
  have hM : 𝟘 ≤ M := by
    have h := add_le_add (mul_nonneg omegaGeneralTwo_nonneg (natCast_nonneg (K := QStar) N)) omegaGeneralTwo_nonneg
    rw [add_zero] at h
    exact h
  obtain ⟨j,hj⟩ := omegaRealSumSquare_budget_uniform M hM k
  refine ⟨TreeN.succ j,?_⟩
  intro b hb
  have hres := omegaRealClose_residual_square a b j hb
  have hjj : TreeN.PathLE j (j+j) := TreeN.le_add j j
  have hsmall := TreeR.le_trans hres (TreeR.ofQ_le_ofQ (eps_le_eps hjj))
  have hres1 := TreeR.le_trans hsmall (TreeR.ofQ_le_ofQ (eps_le_one (K := QStar) j))
  have ht := omegaReal_square_triangle a (-(a + -b))
  have he : a + -(a + -b) = b := by
    rw [neg_add, neg_neg, ← add_assoc, add_neg_cancel, zero_add]
  rw [he, neg_mul_neg] at ht
  have hbnd := TreeR.add_le_add (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg hB)
    (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg hres1)
  have hMdef : TreeR.ofQ M = omegaRealTwo * TreeR.ofQ B + omegaRealTwo * 𝟙 := by
    dsimp only [M]
    rw [TreeR.ofQ_add, TreeR.ofQ_mul]
    unfold omegaGeneralTwo omegaRealTwo
    rw [TreeR.ofQ_add, TreeR.ofQ_one, mul_one]
  have hbb : b*b ≤ TreeR.ofQ M := by
    rw [hMdef]
    exact TreeR.le_trans ht hbnd
  have h := hj [()] (fun _ : Unit => b) (fun _ => a + -b)
    (by rw [SComplex.sumRL_single]; exact hbb)
    (by rw [SComplex.sumRL_single]; exact hsmall)
  simp only [SComplex.sumRL_single, add_comm b (a + -b), LocalStar.sub_add_cancel'] at h
  exact h

end Rootless
end LocalStar
