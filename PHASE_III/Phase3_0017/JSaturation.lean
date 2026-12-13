import Phase3_0016.CutSaturation
import Phase3_0013.OrderedPair
import Phase3_0015.PrefixSelection
import Phase3_0011.MatrixUnits
import Foundation.RealListSums

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

def p3qPartner (i : TreeN) : TreeN :=
  p3iAddressIndex ((p3gPairAddress i).1, !((p3gPairAddress i).2))

theorem p3q_partner_even (n : TreeN) : p3qPartner (p3gTwice n) = TreeN.succ (p3gTwice n) := by
  unfold p3qPartner
  rw [p3g_address_even] <;> rfl

theorem p3q_partner_odd (n : TreeN) : p3qPartner (TreeN.succ (p3gTwice n)) = p3gTwice n := by
  unfold p3qPartner
  rw [p3g_address_odd] <;> rfl

theorem p3q_partner_le_succ (i : TreeN) : TreeN.PathLE (p3qPartner i) (TreeN.succ i) := by
  rcases p3i_index_cases i with ⟨n,rfl⟩ | ⟨n,rfl⟩
  · rw [p3q_partner_even]; exact TreeN.le_refl _
  · rw [p3q_partner_odd]; exact TreeN.le_trans (TreeN.le_succ _) (TreeN.le_succ _)

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "J" => p3hPairJ o b x ρ
local notation "u" => p3iPairUnit o b x ρ
local notation "c" => p3iPairCoefficient o b x ρ
local notation "t" => p3pTransfer o b x ρ J
local notation "S" => SComplex.sumRL
local notation "P" => p3gPrefix
local notation "H" => p3pRectangle o b x ρ J

theorem p3q_J_partner_transfer (i : TreeN) : t i (p3qPartner i) = 𝟙 := by
  rcases p3i_index_cases i with ⟨n,rfl⟩ | ⟨n,rfl⟩
  · rw [p3q_partner_even]; unfold p3pTransfer
    rw [p3i_pair_unit_J_odd,p3k_unit_coefficient_self,one_mul]
  · rw [p3q_partner_odd]; unfold p3pTransfer
    rw [p3m_unit_J_reverse,p3i_coeff_neg,p3k_unit_coefficient_self,neg_mul_neg,one_mul]

theorem p3q_J_transfer_off (i j : TreeN) (h : j ≠ p3qPartner i) : t i j = 𝟘 := by
  rcases p3i_index_cases i with ⟨n,rfl⟩ | ⟨n,rfl⟩
  · rw [p3q_partner_even] at h
    unfold p3pTransfer
    rw [p3i_pair_unit_J_odd,p3j_unit_offdiag o b x ρ _ _ h,zero_mul]
  · rw [p3q_partner_odd] at h
    unfold p3pTransfer
    rw [p3m_unit_J_reverse,p3i_coeff_neg,p3j_unit_offdiag o b x ρ _ _ h,neg_zero,zero_mul]

theorem p3q_J_column_hit (K : List TreeN) (hk : NodupL K) (i : TreeN) (h : InL (p3qPartner i) K) : S K (t i) = 𝟙 := by
  calc
    _ = S [p3qPartner i] (t i) := (SComplex.sumRL_sub_carrier (show NodupL [p3qPartner i] from ⟨fun h => h.elim,True.intro⟩) hk
      (fun j hj => by
        rcases hj with hj | hj
        · rw [hj]; exact h
        · exact False.elim hj)
      (f := t i) (fun j _ hj => p3q_J_transfer_off o b x ρ i j (fun he => hj (Or.inl he)))).symm
    _ = _ := by rw [SComplex.sumRL_single,p3q_J_partner_transfer]

theorem p3q_J_column_miss (K : List TreeN) (i : TreeN) (h : ¬ InL (p3qPartner i) K) : S K (t i) = 𝟘 := by
  apply SComplex.sumRL_eq_zero
  intro j hj
  exact p3q_J_transfer_off o b x ρ i j (fun he => h (he ▸ hj))

theorem p3q_J_rectangle_lt (r s : TreeN) (h : TreeN.PathLT r s) : H (P r) (P s) = S (P r) (fun _ => 𝟙) := by
  unfold p3pRectangle
  apply SComplex.sumRL_congr
  intro i hi
  apply p3q_J_column_hit o b x ρ _ (p3g_prefix_nodup s)
  apply (p3g_prefix_mem s _).2
  exact TreeN.lt_of_le_of_lt (TreeN.le_trans (p3q_partner_le_succ i) (TreeN.succ_le_of_lt ((p3g_prefix_mem r i).1 hi))) h

theorem p3q_J_rectangle_gt (r s : TreeN) (h : TreeN.PathLT s r) : H (P r) (P s) = S (P s) (fun _ => 𝟙) := by
  rw [p3p_rectangle_swap o b x ρ J (p3h_pair_J_skew o b x ρ)]
  exact p3q_J_rectangle_lt o b x ρ s r h

theorem p3q_partner_even_prefix (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b) (n i : TreeN) (hi : TreeN.PathLT i (p3gTwice n)) : TreeN.PathLT (p3qPartner i) (p3gTwice n) := by
  by_cases h : TreeN.PathLT (p3qPartner i) (p3gTwice n)
  · exact h
  · have hz := p3o_cut_cross_zero o b x ρ (p3hPairJ o b x ρ) (p3o_J_even_cut o b x ρ) n i (p3qPartner i) hi h
    have he := p3q_J_partner_transfer o b x ρ i
    unfold p3pTransfer at he
    rw [hz,zero_mul] at he
    exact False.elim (TreeR.zero_ne_one he)

theorem p3q_J_rectangle_even (n : TreeN) : H (P (p3gTwice n)) (P (p3gTwice n)) = S (P (p3gTwice n)) (fun _ => 𝟙) := by
  unfold p3pRectangle
  apply SComplex.sumRL_congr
  intro i hi
  exact p3q_J_column_hit o b x ρ _ (p3g_prefix_nodup _) i ((p3g_prefix_mem _ _).2 (p3q_partner_even_prefix o b x ρ n i ((p3g_prefix_mem _ _).1 hi)))

theorem p3q_J_rectangle_odd (n : TreeN) : H (P (TreeN.succ (p3gTwice n))) (P (TreeN.succ (p3gTwice n))) = S (P (p3gTwice n)) (fun _ => 𝟙) := by
  unfold p3pRectangle
  change S (P (TreeN.succ (p3gTwice n))) (t (p3gTwice n)) +
    S (P (p3gTwice n)) (fun i => S (P (TreeN.succ (p3gTwice n))) (t i)) = _
  have hz : S (P (TreeN.succ (p3gTwice n))) (t (p3gTwice n)) = 𝟘 := by
    apply p3q_J_column_miss
    rw [p3q_partner_even]
    intro h
    exact TreeN.lt_irrefl _ ((p3g_prefix_mem _ _).1 h)
  rw [hz,zero_add]
  apply SComplex.sumRL_congr
  intro i hi
  apply p3q_J_column_hit o b x ρ _ (p3g_prefix_nodup _)
  exact (p3g_prefix_mem _ _).2 (TreeN.lt_trans (p3q_partner_even_prefix o b x ρ n i ((p3g_prefix_mem _ _).1 hi)) (TreeN.lt_succ_self _))

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3qPartner
#print axioms LocalStar.Rootless.p3q_partner_even
#print axioms LocalStar.Rootless.p3q_partner_odd
#print axioms LocalStar.Rootless.p3q_partner_le_succ
#print axioms LocalStar.Rootless.p3q_J_partner_transfer
#print axioms LocalStar.Rootless.p3q_J_transfer_off
#print axioms LocalStar.Rootless.p3q_J_column_hit
#print axioms LocalStar.Rootless.p3q_J_column_miss
#print axioms LocalStar.Rootless.p3q_J_rectangle_lt
#print axioms LocalStar.Rootless.p3q_J_rectangle_gt
#print axioms LocalStar.Rootless.p3q_partner_even_prefix
#print axioms LocalStar.Rootless.p3q_J_rectangle_even
#print axioms LocalStar.Rootless.p3q_J_rectangle_odd
