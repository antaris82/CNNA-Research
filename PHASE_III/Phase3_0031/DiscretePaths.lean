import Phase3_0031.PathRigidity
import Phase3_0025.SignGeometry

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "R" => p3hPairRealize o b x ρ
local notation "E" => p3hPairE o b x ρ
local notation "u" => p3iPairUnit o b x ρ
local notation "Jσ" => p3vSignedJ o b x ρ
local notation "δ" => r73HaarSqDist o
local notation "ev" => p3gTwice
local notation "four" => (omegaRealTwo*omegaRealTwo)

theorem p3ae_signed_near_bit (σ τ : TreeN → Bool) (i : TreeN)
    (h : δ (R (Jσ σ (u (ev i)))) (R (Jσ τ (u (ev i)))) ≤ 𝟙) : σ i = τ i := by
  by_cases he : σ i = τ i
  · exact he
  · rw [p3v_signed_reversal_gap o b x ρ σ τ i he] at h
    exact False.elim (TreeR.not_lt_of_le h p3y_gap_gt_one)

theorem p3ae_signed_chain_gap (σ : TreeN → TreeN → Bool) (N i : TreeN)
    (h : σ TreeN.zero i ≠ σ N i) :
    ∃ n, TreeN.PathLT n N ∧ δ (R (Jσ (σ n) (u (ev i)))) (R (Jσ (σ (TreeN.succ n)) (u (ev i)))) = four := by
  induction N with
  | nil => exact False.elim (h rfl)
  | cons a N ih =>
    cases a
    change σ TreeN.zero i ≠ σ (TreeN.succ N) i at h
    by_cases he : σ TreeN.zero i = σ N i
    · have hn : σ N i ≠ σ (TreeN.succ N) i := fun hz => h (he.trans hz)
      exact ⟨N,TreeN.lt_succ_self N,p3v_signed_reversal_gap o b x ρ (σ N) (σ (TreeN.succ N)) i hn⟩
    · obtain ⟨n,hn,hgap⟩ := ih he
      exact ⟨n,TreeN.lt_trans hn (TreeN.lt_succ_self N),hgap⟩

theorem p3ae_signed_chain_constant (σ : TreeN → TreeN → Bool) (N : TreeN)
    (h : ∀ n, TreeN.PathLT n N → ∀ i, δ (R (Jσ (σ n) (u (ev i)))) (R (Jσ (σ (TreeN.succ n)) (u (ev i)))) ≤ 𝟙) : σ N = σ TreeN.zero := by
  funext i
  by_cases he : σ TreeN.zero i = σ N i
  · exact he.symm
  · obtain ⟨n,hn,hgap⟩ := p3ae_signed_chain_gap o b x ρ σ N i he
    have hb := h n hn i
    rw [hgap] at hb
    exact False.elim (TreeR.not_lt_of_le hb p3y_gap_gt_one)

theorem p3ae_optimal_chain_constant (T : TreeN → V → V) (N : TreeN)
    (hs : ∀ n A B, E (T n A) B = -E A (T n B))
    (hi : ∀ n A, E (T n A) (T n A) ≤ E A A)
    (ho : ∀ n, p3tCofinalOptimal o b x ρ (T n))
    (h : ∀ n, TreeN.PathLT n N → ∀ i, δ (R (T n (u (ev i)))) (R (T (TreeN.succ n) (u (ev i)))) ≤ 𝟙) : T N = T TreeN.zero := by
  let σ : TreeN → TreeN → Bool := fun n => p3xCofinalBits o b x ρ (T n) (hs n) (hi n) (ho n)
  have he : ∀ n A, T n A = Jσ (σ n) A := fun n => p3x_cofinal_classification o b x ρ (T n) (hs n) (hi n) (ho n)
  have hb : ∀ n, TreeN.PathLT n N → ∀ i, δ (R (Jσ (σ n) (u (ev i)))) (R (Jσ (σ (TreeN.succ n)) (u (ev i)))) ≤ 𝟙 := by
    intro n hn i
    rw [← he n (u (ev i)),← he (TreeN.succ n) (u (ev i))]
    exact h n hn i
  have hc := p3ae_signed_chain_constant o b x ρ σ N hb
  funext A
  rw [he N A,he TreeN.zero A,hc]

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3ae_signed_near_bit
#print axioms LocalStar.Rootless.p3ae_signed_chain_gap
#print axioms LocalStar.Rootless.p3ae_signed_chain_constant
#print axioms LocalStar.Rootless.p3ae_optimal_chain_constant
