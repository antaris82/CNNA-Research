import RESEARCH_R228_P55_CLASSIFICATION.R228_SectorFiniteDensity
import RESEARCH_R228_P55_CLASSIFICATION.R228_FiniteBlocks
import RESEARCH_R242_BINARY_RETURN.R242_AncestorInput
import RESEARCH_R247_GLOBAL_ORDER.R247_CompressionAlgebra
import RESEARCH_R247_GLOBAL_ORDER.R247C_PathProjectors
import RESEARCH_R248_GENERAL_ARITY.R248_AncestorInput
import RESEARCH_R248_GENERAL_ARITY.R248_ProfileTruncation
import RESEARCH_R248_GENERAL_ARITY.R248C_FormTailLift
import RESEARCH_R249_GENERAL_BLOCKS.R249_BlockPairing
import RESEARCH_R249_GENERAL_BLOCKS.R249_BlockDensity
import RESEARCH_R249_GENERAL_BLOCKS.R249_AncestorMatrix
import RESEARCH_R249_GENERAL_BLOCKS.R249_AncestorInvariance
import RESEARCH_R249_GENERAL_BLOCKS.R249_AncestorSpectrum

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar.Rootless

open Energy FTree Ground PolyId

/-! # R249C – Projektorzerlegung für allgemeine Aritäten `p < q`

`p = b+2`, `q = d+2`. Basisanker `a = ⟨o,b⟩`, tiefer Anker `⟨node π,d⟩`, `k = |π|`.
`Λ_k = r249NormSq b k`, `e = E(Z) = r248CEnergy b d`, `λ = Λ_k e`.
* Arithmetik: `0 ≤ Λ_k ≤ 4/3`, `Λ_{k+1} ≥ 1`, `0 < e ≤ 1/2` (für `p < q`), `0 < λ < 1`,
  geschlossene Form `(p+1)(q−1)λ = (q−p)(1−p^{−2k})`; Diagonalfall `p = q`: `e = λ = 0`.
* Normierung `n(1−λ)λ = 1`, `κΛ_k = 1`.
* Blockwirkung über `r249_trichotomy`; **Rang-eins-Mittelform** `E_mid X = Λ_k⁻¹E(X,η)η` über `r249_zero_of_block_orth`.
* Spektralform `A X = e·E(X,η)η + E₁X`; Sammelsatz der Dreiprojektorzerlegung.
* Unabhängigkeit aller drei Projektoren von `q` bei festem `p` und Pfad, für alle `q, q' > p`.
* Nichtnullheit der drei Projektoren.
Keine Wahl. -/

/-! ## Arithmetik der Norm `Λ_k` -/

theorem r249C_iP_pos (b : TreeN) : (𝟘 : QStar) < inv (r249P b) := inv_pos (natCast_pos (TreeN.zero_lt_succ _))

theorem r249C_iP_le_half (b : TreeN) : inv (r249P b) ≤ r242HalfQ := by
  have h2 : (𝟙+(𝟙+𝟘) : QStar) ≤ r249P b := by
    change (𝟙+(𝟙+𝟘) : QStar) ≤ 𝟙+(𝟙+natCast b)
    exact TOField.add_le_add_left 𝟙 (TOField.add_le_add_left 𝟙 (TOField.natCast_nonneg b))
  have h0 : (𝟘 : QStar) < 𝟙+(𝟙+𝟘) := natCast_pos (K := QStar) (TreeN.zero_lt_succ (TreeN.succ TreeN.zero))
  exact TOField.inv_le_inv h0 h2

def r249CFourThirds : QStar := 𝟙 + inv (𝟙+(𝟙+𝟙))

theorem r249C_norm_nonneg (b k : TreeN) : (𝟘 : QStar) ≤ r249NormSq b k := by
  induction k with
  | nil => exact TOField.le_refl _
  | cons u k ih =>
    cases u
    change (𝟘 : QStar) ≤ (inv (r249P b)*inv (r249P b))*r249NormSq b k + 𝟙
    exact TOField.le_trans (TOField.mul_nonneg (TOField.mul_nonneg (le_of_lt (r249C_iP_pos b))
      (le_of_lt (r249C_iP_pos b))) ih) (TOField.le_add_of_nonneg_right TOField.zero_le_one)

theorem r249C_norm_succ_ge_one (b k : TreeN) : (𝟙 : QStar) ≤ r249NormSq b (TreeN.succ k) := by
  change (𝟙 : QStar) ≤ (inv (r249P b)*inv (r249P b))*r249NormSq b k + 𝟙
  have h := TOField.le_add_of_nonneg_right (x := (𝟙 : QStar))
    (TOField.mul_nonneg (TOField.mul_nonneg (le_of_lt (r249C_iP_pos b)) (le_of_lt (r249C_iP_pos b)))
      (r249C_norm_nonneg b k))
  rw [add_comm] at h
  exact h

theorem r249C_norm_le (b k : TreeN) : r249NormSq b k ≤ r249CFourThirds := by
  have hsq : inv (r249P b)*inv (r249P b) ≤ r242HalfQ*r242HalfQ :=
    TOField.mul_le_mul (le_of_lt (r249C_iP_pos b)) (r249C_iP_le_half b) (le_of_lt (r249C_iP_pos b)) (r249C_iP_le_half b)
  induction k with
  | nil =>
    change (𝟘 : QStar) ≤ r249CFourThirds
    decide +kernel
  | cons u k ih =>
    cases u
    change (inv (r249P b)*inv (r249P b))*r249NormSq b k + 𝟙 ≤ r249CFourThirds
    have h1 : (inv (r249P b)*inv (r249P b))*r249NormSq b k ≤ (r242HalfQ*r242HalfQ)*r249CFourThirds :=
      TOField.mul_le_mul (TOField.mul_nonneg (le_of_lt (r249C_iP_pos b)) (le_of_lt (r249C_iP_pos b))) hsq
        (r249C_norm_nonneg b k) ih
    have h2 : (r242HalfQ*r242HalfQ)*r249CFourThirds + 𝟙 ≤ r249CFourThirds := by decide +kernel
    exact TOField.le_trans (TOField.add_le_add_right 𝟙 h1) h2

theorem r249C_norm_pos (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b) :
    (𝟘 : QStar) < r249NormSq b (Word.depth (x :: ρ)) :=
  TOField.lt_of_lt_of_le TOField.zero_lt_one (r249C_norm_succ_ge_one b (Word.depth ρ))

/-! ## Arithmetik der Profilenergie -/

-- iP,m,X,ie
private theorem r249C_cert_ereg : polyCheck
    (((PE.var TreeN.zero)*(PE.var TreeN.zero))*((PE.var (TreeN.succ TreeN.zero))*((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))
    ((PE.var TreeN.zero)*(((PE.var (TreeN.succ TreeN.zero))*(PE.var TreeN.zero))*((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))) = true := by
  decide +kernel

theorem r249C_energy_regroup (b d : TreeN) :
    r248CEnergy b d = inv (r249P b)*((r249M b*inv (r249P b))*
      ((natCast (r248Arity d)+-natCast (r248Arity b))*inv (natCast (TreeN.succ d)))) :=
  polyCheck_sound (ρ := lookup [inv (natCast (K := QStar) (r248Arity b)),natCast (K := QStar) (TreeN.succ b),
    natCast (K := QStar) (r248Arity d)+-natCast (r248Arity b),inv (natCast (K := QStar) (TreeN.succ d))]) r249C_cert_ereg

-- x,t
private theorem r249C_cert_qmp : polyCheck
    ((PE.one+(PE.one+((PE.var TreeN.zero)+(PE.one+(PE.var (TreeN.succ TreeN.zero))))))+(-(PE.one+(PE.one+(PE.var TreeN.zero)))))
    (PE.one+(PE.var (TreeN.succ TreeN.zero))) = true := by
  decide +kernel

/-- Für `p < q` ist `q − p = 1 + t > 0`. -/
theorem r249C_QmP_pos (b d : TreeN) (hlt : TreeN.PathLT b d) :
    (𝟘 : QStar) < natCast (r248Arity d)+-natCast (r248Arity b) := by
  obtain ⟨t,ht⟩ := TreeN.exists_of_lt hlt
  subst ht
  have he : natCast (K := QStar) (r248Arity (b + TreeN.succ t))+-natCast (r248Arity b) = 𝟙+natCast t := by
    change (𝟙+(𝟙+natCast (b + TreeN.succ t)))+-(𝟙+(𝟙+natCast b)) = (𝟙 : QStar)+natCast t
    rw [TOField.natCast_add]
    exact polyCheck_sound (ρ := lookup [natCast (K := QStar) b,natCast (K := QStar) t]) r249C_cert_qmp
  rw [he]
  exact TOField.lt_of_lt_of_le TOField.zero_lt_one (TOField.le_add_of_nonneg_right (TOField.natCast_nonneg t))

/-- `e > 0` für `p < q`. -/
theorem r249C_energy_pos (b d : TreeN) (hlt : TreeN.PathLT b d) : (𝟘 : QStar) < r248CEnergy b d := by
  rw [r249C_energy_regroup]
  have hm : (𝟘 : QStar) < r249M b := natCast_pos (TreeN.zero_lt_succ _)
  have he : (𝟘 : QStar) < inv (natCast (TreeN.succ d)) := inv_pos (natCast_pos (TreeN.zero_lt_succ _))
  exact TOField.mul_pos (r249C_iP_pos b) (TOField.mul_pos (TOField.mul_pos hm (r249C_iP_pos b))
    (TOField.mul_pos (r249C_QmP_pos b d hlt) he))

/-- `e ≤ 1/2` für `p ≤ q`. -/
theorem r249C_energy_le_half (b d : TreeN) (h : TreeN.PathLE b d) : r248CEnergy b d ≤ r242HalfQ := by
  obtain ⟨hE0,_⟩ := r248C_energy_bounds b d h
  rw [r249C_energy_regroup]
  rw [r249C_energy_regroup] at hE0
  have hP : (𝟘 : QStar) < natCast (r248Arity b) := natCast_pos (TreeN.zero_lt_succ _)
  have hep : (𝟘 : QStar) < natCast (TreeN.succ d) := natCast_pos (TreeN.zero_lt_succ _)
  have hm0 : (𝟘 : QStar) ≤ r249M b := TOField.natCast_nonneg _
  have hiP0 := le_of_lt (r249C_iP_pos b)
  have hie0 := le_of_lt (inv_pos hep)
  have hQP := (r248C_core b d h).2
  have hmP : r249M b*inv (r249P b) ≤ 𝟙 := by
    have hle : r249M b ≤ r249P b := by
      change natCast (K := QStar) (TreeN.succ b) ≤ 𝟙+natCast (TreeN.succ b)
      have h' := TOField.le_add_of_nonneg_right (x := natCast (K := QStar) (TreeN.succ b)) (TOField.zero_le_one (K := QStar))
      rw [add_comm] at h'
      exact h'
    have h' := TOField.mul_le_mul_of_nonneg_right hiP0 hle
    rw [mul_inv_cancel' (LocalStar.ne_zero_of_pos hP)] at h'
    exact h'
  have hqe : (natCast (r248Arity d)+-natCast (r248Arity b))*inv (natCast (K := QStar) (TreeN.succ d)) ≤ 𝟙 := by
    have hle : natCast (K := QStar) (r248Arity d)+-natCast (r248Arity b) ≤ natCast (TreeN.succ d) := by
      rw [show natCast (K := QStar) (r248Arity d)+-natCast (r248Arity b) =
          natCast (TreeN.succ d)+-natCast (TreeN.succ b) from
        polyCheck_sound (ρ := lookup [natCast (K := QStar) (TreeN.succ b),natCast (K := QStar) (TreeN.succ d)]) r248C_cert_qmp2]
      have h' := TOField.add_le_add_left (natCast (K := QStar) (TreeN.succ d)) (TOField.neg_le_neg hm0)
      rw [neg_zero,add_zero] at h'
      exact h'
    have h' := TOField.mul_le_mul_of_nonneg_right hie0 hle
    rw [mul_inv_cancel' (LocalStar.ne_zero_of_pos hep)] at h'
    exact h'
  have hmP0 := TOField.mul_nonneg hm0 hiP0
  have hqe0 := TOField.mul_nonneg hQP hie0
  have h2 := TOField.mul_le_mul hmP0 hmP hqe0 hqe
  rw [one_mul] at h2
  have h3 := TOField.mul_le_mul hiP0 (r249C_iP_le_half b) (TOField.mul_nonneg hmP0 hqe0) h2
  rw [mul_one] at h3
  exact h3

/-! ## Mittlerer Eigenwert `λ = Λ_k e` -/

theorem r249C_lambda_nonneg (b d : TreeN) (h : TreeN.PathLE b d) (k : TreeN) : (𝟘 : QStar) ≤ r249Lambda b d k :=
  TOField.mul_nonneg (r249C_norm_nonneg b k) (r248C_energy_bounds b d h).1

/-- `0 < λ` für `p < q` und nichtleere Pfade. -/
theorem r249C_lambda_pos (b d : TreeN) (hlt : TreeN.PathLT b d) (x : Child (r248Arity b)) (ρ : R248Word b) :
    (𝟘 : QStar) < r249Lambda b d (Word.depth (x :: ρ)) :=
  TOField.mul_pos (r249C_norm_pos b x ρ) (r249C_energy_pos b d hlt)

/-- `λ ≤ (4/3)·(1/2) < 1` für `p ≤ q`. -/
theorem r249C_lambda_lt_one (b d : TreeN) (h : TreeN.PathLE b d) (k : TreeN) : r249Lambda b d k < 𝟙 := by
  have h1 : r249Lambda b d k ≤ r249CFourThirds*r242HalfQ :=
    TOField.mul_le_mul (r249C_norm_nonneg b k) (r249C_norm_le b k) (r248C_energy_bounds b d h).1
      (r249C_energy_le_half b d h)
  have h2 : r249CFourThirds*r242HalfQ < (𝟙 : QStar) := by decide +kernel
  exact TOField.lt_of_le_of_lt h1 h2

/-- Diagonalfall `p = q`: `λ = 0`. -/
theorem r249C_lambda_diag (b k : TreeN) : r249Lambda b b k = 𝟘 := by
  change r249NormSq b k*r248CEnergy b b = 𝟘
  rw [r248C_energy_diag,mul_zero]

-- m,E,iP,ie,L,dd
private theorem r249C_cert_lclosed : polyCheck
    ((((PE.one+(PE.var TreeN.zero))+PE.one)*((PE.one+(PE.var (TreeN.succ TreeN.zero)))+(-PE.one)))*((PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))*(((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*((PE.var TreeN.zero)*(((PE.one+(PE.var (TreeN.succ TreeN.zero)))+(-(PE.one+(PE.var TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))))
    ((((((PE.one+(PE.var (TreeN.succ TreeN.zero)))+(-(PE.one+(PE.var TreeN.zero))))*(PE.one+(-((PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))))))+(((PE.one+(-((PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))))*(((PE.one+(PE.var (TreeN.succ TreeN.zero)))+(-(PE.one+(PE.var TreeN.zero))))*((PE.one+((PE.one+(PE.var TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))))*((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))))*(((PE.one+(PE.var TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))+(-PE.one))))+(((PE.one+(-((PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))))*((PE.one+(PE.var (TreeN.succ TreeN.zero)))+(-(PE.one+(PE.var TreeN.zero)))))*(((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))+(-PE.one))))+((((PE.one+(PE.var (TreeN.succ TreeN.zero)))+(-(PE.one+(PE.var TreeN.zero))))*(((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))*(((((PE.one+(PE.var TreeN.zero))*(PE.one+(PE.var TreeN.zero)))+(-PE.one))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))+(-(((PE.one+(PE.var TreeN.zero))*(PE.one+(PE.var TreeN.zero)))*(PE.one+(-((PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))))))))) = true := by
  decide +kernel

/-- **Geschlossene Winkelformel** `(p+1)(q−1)·λ = (q−p)(1 − p^{−2k})`. -/
theorem r249C_lambda_closed (b d k : TreeN) :
    ((r249P b + 𝟙)*(natCast (r248Arity d) + -𝟙))*r249Lambda b d k =
      (natCast (r248Arity d) + -r249P b)*(𝟙 + -(omegaNoteDecay (TreeN.succ b) k*omegaNoteDecay (TreeN.succ b) k)) := by
  have hP : (natCast (r248Arity b) : QStar) ≠ 𝟘 := omegaNoteArity_ne_zero (TreeN.succ b)
  have he : (natCast (TreeN.succ d) : QStar) ≠ 𝟘 := TField.natCast_succ_ne_zero (K := QStar) d
  have h1 : ((𝟙+(natCast (K := QStar) (TreeN.succ b)))*(inv (natCast (K := QStar) (r248Arity b)))) = 𝟙 := mul_inv_cancel' hP
  have h2 : ((natCast (K := QStar) (TreeN.succ d))*(inv (natCast (K := QStar) (TreeN.succ d)))) = 𝟙 := mul_inv_cancel' he
  have h3 : ((((𝟙+(natCast (K := QStar) (TreeN.succ b)))*(𝟙+(natCast (K := QStar) (TreeN.succ b))))+-𝟙)*(r249NormSq b k)) = (((𝟙+(natCast (K := QStar) (TreeN.succ b)))*(𝟙+(natCast (K := QStar) (TreeN.succ b))))*(𝟙+-((omegaNoteDecay (TreeN.succ b) k)*(omegaNoteDecay (TreeN.succ b) k)))) := r249_norm_closed b k
  have hc : ((((𝟙+(natCast (K := QStar) (TreeN.succ b)))+𝟙)*((𝟙+(natCast (K := QStar) (TreeN.succ d)))+-𝟙))*((r249NormSq b k)*(((inv (natCast (K := QStar) (r248Arity b)))*(inv (natCast (K := QStar) (r248Arity b))))*((natCast (K := QStar) (TreeN.succ b))*(((𝟙+(natCast (K := QStar) (TreeN.succ d)))+-(𝟙+(natCast (K := QStar) (TreeN.succ b))))*(inv (natCast (K := QStar) (TreeN.succ d)))))))) = ((((((𝟙+(natCast (K := QStar) (TreeN.succ d)))+-(𝟙+(natCast (K := QStar) (TreeN.succ b))))*(𝟙+-((omegaNoteDecay (TreeN.succ b) k)*(omegaNoteDecay (TreeN.succ b) k))))+(((𝟙+-((omegaNoteDecay (TreeN.succ b) k)*(omegaNoteDecay (TreeN.succ b) k)))*(((𝟙+(natCast (K := QStar) (TreeN.succ d)))+-(𝟙+(natCast (K := QStar) (TreeN.succ b))))*((𝟙+((𝟙+(natCast (K := QStar) (TreeN.succ b)))*(inv (natCast (K := QStar) (r248Arity b)))))*((natCast (K := QStar) (TreeN.succ d))*(inv (natCast (K := QStar) (TreeN.succ d)))))))*(((𝟙+(natCast (K := QStar) (TreeN.succ b)))*(inv (natCast (K := QStar) (r248Arity b))))+-𝟙)))+(((𝟙+-((omegaNoteDecay (TreeN.succ b) k)*(omegaNoteDecay (TreeN.succ b) k)))*((𝟙+(natCast (K := QStar) (TreeN.succ d)))+-(𝟙+(natCast (K := QStar) (TreeN.succ b)))))*(((natCast (K := QStar) (TreeN.succ d))*(inv (natCast (K := QStar) (TreeN.succ d))))+-𝟙)))+((((𝟙+(natCast (K := QStar) (TreeN.succ d)))+-(𝟙+(natCast (K := QStar) (TreeN.succ b))))*(((inv (natCast (K := QStar) (r248Arity b)))*(inv (natCast (K := QStar) (r248Arity b))))*((natCast (K := QStar) (TreeN.succ d))*(inv (natCast (K := QStar) (TreeN.succ d))))))*(((((𝟙+(natCast (K := QStar) (TreeN.succ b)))*(𝟙+(natCast (K := QStar) (TreeN.succ b))))+-𝟙)*(r249NormSq b k))+-(((𝟙+(natCast (K := QStar) (TreeN.succ b)))*(𝟙+(natCast (K := QStar) (TreeN.succ b))))*(𝟙+-((omegaNoteDecay (TreeN.succ b) k)*(omegaNoteDecay (TreeN.succ b) k))))))) := polyCheck_sound (ρ := lookup [natCast (K := QStar) (TreeN.succ b),
    natCast (K := QStar) (TreeN.succ d),inv (natCast (K := QStar) (r248Arity b)),inv (natCast (K := QStar) (TreeN.succ d)),
    r249NormSq b k,omegaNoteDecay (TreeN.succ b) k]) r249C_cert_lclosed
  rw [h1,h2,h3] at hc
  simp only [add_neg_cancel,mul_zero,add_zero] at hc
  exact hc

/-! ## Pfadparameter und Normierung -/

abbrev r249CL (b d : TreeN) (π : R248Word b) : TreeR QStar := TreeR.ofQ (r249Lambda b d (Word.depth π))
abbrev r249CN (b d : TreeN) (π : R248Word b) : TreeR QStar :=
  TreeR.ofQ (inv ((𝟙 + -r249Lambda b d (Word.depth π))*r249Lambda b d (Word.depth π)))
/-- `κ_π = Λ_k⁻¹`. -/
abbrev r249CK (b : TreeN) (π : R248Word b) : TreeR QStar := TreeR.ofQ (inv (r249NormSq b (Word.depth π)))

theorem r249C_factor_pos (b d : TreeN) (hlt : TreeN.PathLT b d) (x : Child (r248Arity b)) (ρ : R248Word b) :
    (𝟘 : QStar) < (𝟙 + -r249Lambda b d (Word.depth (x :: ρ)))*r249Lambda b d (Word.depth (x :: ρ)) := by
  have hp := TOField.add_lt_add_right (-r249Lambda b d (Word.depth (x :: ρ)))
    (r249C_lambda_lt_one b d (TreeN.le_of_lt hlt) (Word.depth (x :: ρ)))
  rw [add_neg_cancel] at hp
  exact TOField.mul_pos hp (r249C_lambda_pos b d hlt x ρ)

theorem r249C_normalizes (b d : TreeN) (hlt : TreeN.PathLT b d) (x : Child (r248Arity b)) (ρ : R248Word b) :
    r249CN b d (x :: ρ)*((𝟙 + -r249CL b d (x :: ρ))*r249CL b d (x :: ρ)) = 𝟙 := by
  have hf : (𝟙 + -r249CL b d (x :: ρ))*r249CL b d (x :: ρ) =
      TreeR.ofQ ((𝟙 + -r249Lambda b d (Word.depth (x :: ρ)))*r249Lambda b d (Word.depth (x :: ρ))) := by
    rw [TreeR.ofQ_mul,TreeR.ofQ_add,TreeR.ofQ_neg,TreeR.ofQ_one]
  rw [hf]
  change TreeR.ofQ (inv ((𝟙 + -r249Lambda b d (Word.depth (x :: ρ)))*r249Lambda b d (Word.depth (x :: ρ))))*
    TreeR.ofQ ((𝟙 + -r249Lambda b d (Word.depth (x :: ρ)))*r249Lambda b d (Word.depth (x :: ρ))) = 𝟙
  rw [← TreeR.ofQ_mul,inv_mul_cancel' (LocalStar.ne_zero_of_pos (r249C_factor_pos b d hlt x ρ)),TreeR.ofQ_one]

theorem r249C_kappa (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b) :
    r249CK b (x :: ρ)*TreeR.ofQ (r249NormSq b (Word.depth (x :: ρ))) = 𝟙 := by
  change TreeR.ofQ (inv (r249NormSq b (Word.depth (x :: ρ))))*TreeR.ofQ (r249NormSq b (Word.depth (x :: ρ))) = 𝟙
  rw [← TreeR.ofQ_mul,inv_mul_cancel' (LocalStar.ne_zero_of_pos (r249C_norm_pos b x ρ)),TreeR.ofQ_one]

theorem r249C_path_poly (o : OmegaNode TreeN.zero) (b d : TreeN) (h : TreeN.PathLE b d)
    (x : Child (r248Arity b)) (ρ : R248Word b) :
    ∀ X : R174Vector o, r228AnglePoly o (r249Base o b) (r249Deep o b d (x :: ρ)) (r249CL b d (x :: ρ)) X =
      omegaHaarCompletion_zero o :=
  fun X => r249_annihilating_polynomial o b d h [] x ρ X

/-! ## Blockwirkung relativ zum Pfad -/

theorem r249C_block_fixed (o : OmegaNode TreeN.zero) (b : TreeN) (w : R248Word b) (A : TreeN → QStar) :
    omegaHaarCompletion_reminimize o (r249Base o b) (r249Block o b w A) = r249Block o b w A :=
  r228_block_fixed o (r249Base o b) w A

theorem r249C_block_below (o : OmegaNode TreeN.zero) (b d : TreeN) (h : TreeN.PathLE b d) (π u : R248Word b)
    (A : TreeN → QStar) (hA : FinSum.sumC (r248Arity b) (fun c => A c.idx) = 𝟘) :
    omegaHaarAngle o (r249Base o b) (r249Deep o b d π) (r249Block o b (appL u π) A) =
        omegaHaarCompletion_scale o 𝟙 (r249Block o b (appL u π) A) ∧
      omegaHaarCompletion_pair o (r249Block o b (appL u π) A) (r249Eta o b π) = 𝟘 := by
  constructor
  · unfold omegaHaarAngle
    rw [r249C_block_fixed,r249_block_below_fixed o b d h π u A hA,r249C_block_fixed,omegaHaarCompletion_scale_one]
  · rw [omegaHaarCompletion_pair_comm]
    exact r249_eta_pair_off o b π (appL u π) A hA (fun ⟨s,c,hh⟩ => r249_ne_ext b π s c u hh.symm)

theorem r249C_block_disjoint (o : OmegaNode TreeN.zero) (b d : TreeN) (π wb : R248Word b)
    (A : TreeN → QStar) (hA : FinSum.sumC (r248Arity b) (fun c => A c.idx) = 𝟘)
    (hd : ∀ v, OmegaInCone TreeN.zero (omegaSelectedWordNode TreeN.zero o π) v →
      ¬ OmegaInCone TreeN.zero (omegaSelectedWordNode TreeN.zero o wb) v) :
    omegaHaarAngle o (r249Base o b) (r249Deep o b d π) (r249Block o b wb A) =
        omegaHaarCompletion_scale o 𝟘 (r249Block o b wb A) ∧
      omegaHaarCompletion_pair o (r249Block o b wb A) (r249Eta o b π) = 𝟘 := by
  constructor
  · unfold omegaHaarAngle
    rw [r249C_block_fixed,r249_block_disjoint_zero o b d π wb A hA hd,omegaHaarCompletion_reminimize_zero,
      omegaHaarCompletion_scale_zero]
  · rw [omegaHaarCompletion_pair_comm]
    refine r249_eta_pair_off o b π wb A hA ?_
    intro ⟨s,c,hh⟩
    exact hd (omegaSelectedWordNode TreeN.zero o π)
      ((omegaSelectedCone_iff_suffix TreeN.zero o π π).mpr ⟨[],rfl⟩)
      ((omegaSelectedCone_iff_suffix TreeN.zero o wb π).mpr ⟨appL s [c],hh⟩)

theorem r249C_block_ancestor (o : OmegaNode TreeN.zero) (b d : TreeN) (h : TreeN.PathLE b d)
    (s : R248Word b) (c : Child (r248Arity b)) (wb : R248Word b)
    (A : TreeN → QStar) (hA : FinSum.sumC (r248Arity b) (fun c => A c.idx) = 𝟘) :
    omegaHaarAngle o (r249Base o b) (r249Deep o b d (appL (appL s [c]) wb)) (r249Block o b wb A) =
        omegaHaarCompletion_scale o (TreeR.ofQ (r249Coeff b A c s)*TreeR.ofQ (r248CEnergy b d))
          (r249Eta o b (appL (appL s [c]) wb)) ∧
      omegaHaarCompletion_pair o (r249Block o b wb A) (r249Eta o b (appL (appL s [c]) wb)) =
        TreeR.ofQ (r249Coeff b A c s) :=
  ⟨r249_ancestor_action o b d h s c wb A hA,
    (omegaHaarCompletion_pair_comm o _ _).trans (r249_eta_pair_anc o b s c wb A hA)⟩

-- N,L,m,K,a
private theorem r249C_cert_anc : polyCheck
    ((PE.var TreeN.zero)*((PE.one+(-((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))))*((PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))))
    ((((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))+(((PE.var TreeN.zero)*((PE.one+(-((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))))*((PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))))*(PE.one+(-((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ TreeN.zero)))))))+(((PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))*(((PE.var TreeN.zero)*((PE.one+(-((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))))*((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))))+(-PE.one)))) = true := by
  decide +kernel

theorem r249C_anc_scalar (N l L m K a : TreeR QStar) (hl : l = L*m) (h1 : N*((𝟙 + -l)*l) = 𝟙) (h2 : K*L = 𝟙) :
    N*((𝟙 + -l)*(a*m)) = K*a := by
  subst hl
  calc _ = K*a+(N*((𝟙+-(L*m))*(a*m)))*(𝟙+-(K*L))+(a*K)*(N*((𝟙+-(L*m))*(L*m))+-𝟙) :=
        polyCheck_sound (ρ := lookup [N,L,m,K,a]) r249C_cert_anc
    _ = _ := by simp only [h1,h2,add_neg_cancel,mul_zero,add_zero]

/-- Rang-eins-Form auf jedem balancierten p-Block. -/
theorem r249C_Emid_block (o : OmegaNode TreeN.zero) (b d : TreeN) (h : TreeN.PathLE b d) (π : R248Word b)
    (hn : r249CN b d π*((𝟙 + -r249CL b d π)*r249CL b d π) = 𝟙)
    (hk : r249CK b π*TreeR.ofQ (r249NormSq b (Word.depth π)) = 𝟙)
    (wb : R248Word b) (A : TreeN → QStar) (hA : FinSum.sumC (r248Arity b) (fun c => A c.idx) = 𝟘) :
    r247Emid o (r249Base o b) (r249Deep o b d π) (r249CL b d π) (r249CN b d π) (r249Block o b wb A) =
      omegaHaarCompletion_scale o (r249CK b π*omegaHaarCompletion_pair o (r249Block o b wb A) (r249Eta o b π))
        (r249Eta o b π) := by
  rcases r249_trichotomy o b π wb with ⟨u,hu⟩ | ⟨s,c,hs⟩ | hd
  · subst hu
    obtain ⟨h1,h2⟩ := r249C_block_below o b d h π u A hA
    rw [r247C_Emid_on_one o _ _ _ _ _ h1,h2,mul_zero,omegaHaarCompletion_scale_zero]
  · subst hs
    obtain ⟨h1,h2⟩ := r249C_block_ancestor o b d h s c wb A hA
    rw [r247C_Emid_on_feed o _ _ _ _ _ _ _ h1 (r249_eta_eigen o b d h _),h2]
    exact congrArg (fun r => omegaHaarCompletion_scale o r (r249Eta o b (appL (appL s [c]) wb)))
      (r249C_anc_scalar _ _ _ _ _ _ (TreeR.ofQ_mul _ _) hn hk)
  · obtain ⟨h1,h2⟩ := r249C_block_disjoint o b d π wb A hA hd
    rw [r247C_Emid_on_zero o _ _ _ _ _ h1,h2,mul_zero,omegaHaarCompletion_scale_zero]

-- K,v,x
private theorem r249C_cert_orth : polyCheck
    ((((PE.var TreeN.zero)*(PE.var (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))+(-(((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ TreeN.zero)))))
    PE.zero = true := by
  decide +kernel

/-- **Rang-eins-Mittelform** auf dem ganzen Träger. -/
theorem r249C_Emid_rank_one (o : OmegaNode TreeN.zero) (b d : TreeN) (h : TreeN.PathLE b d) (π : R248Word b)
    (hn : r249CN b d π*((𝟙 + -r249CL b d π)*r249CL b d π) = 𝟙)
    (hk : r249CK b π*TreeR.ofQ (r249NormSq b (Word.depth π)) = 𝟙) (X : R174Vector o) :
    r247Emid o (r249Base o b) (r249Deep o b d π) (r249CL b d π) (r249CN b d π) X =
      omegaHaarCompletion_scale o (r249CK b π*omegaHaarCompletion_pair o X (r249Eta o b π)) (r249Eta o b π) := by
  apply (omegaHaarCompletion_difference_zero_iff o _ _).mp
  apply r249_zero_of_block_orth o b
  · rw [omegaHaarCompletion_reminimize_difference,r247C_Emid_fixed,omegaHaarCompletion_reminimize_scale,
      r249_eta_fixed]
  · intro w A hA
    rw [omegaHaarCompletion_pair_difference_left,r247C_Emid_selfAdjoint]
    change omegaHaarCompletion_pair o X (r247Emid o (r249Base o b) (r249Deep o b d π) (r249CL b d π)
        (r249CN b d π) (r249Block o b w A)) +
      -omegaHaarCompletion_pair o (omegaHaarCompletion_scale o (r249CK b π*omegaHaarCompletion_pair o X (r249Eta o b π))
        (r249Eta o b π)) (r249Block o b w A) = 𝟘
    rw [r249C_Emid_block o b d h π hn hk w A hA,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_left,
      omegaHaarCompletion_pair_comm o (r249Eta o b π) (r249Block o b w A)]
    exact polyCheck_sound (ρ := lookup [r249CK b π,omegaHaarCompletion_pair o (r249Block o b w A) (r249Eta o b π),
      omegaHaarCompletion_pair o X (r249Eta o b π)]) r249C_cert_orth

/-! ## Pfadinstanz `π = x :: ρ`, `p < q` -/

theorem r249C_path_rank_one (o : OmegaNode TreeN.zero) (b d : TreeN) (hlt : TreeN.PathLT b d)
    (x : Child (r248Arity b)) (ρ : R248Word b) (X : R174Vector o) :
    r247Emid o (r249Base o b) (r249Deep o b d (x :: ρ)) (r249CL b d (x :: ρ)) (r249CN b d (x :: ρ)) X =
      omegaHaarCompletion_scale o (r249CK b (x :: ρ)*omegaHaarCompletion_pair o X (r249Eta o b (x :: ρ)))
        (r249Eta o b (x :: ρ)) :=
  r249C_Emid_rank_one o b d (TreeN.le_of_lt hlt) (x :: ρ) (r249C_normalizes b d hlt x ρ) (r249C_kappa b x ρ) X

/-- Sammelsatz der Dreiprojektorzerlegung. -/
theorem r249C_path_decomposition (o : OmegaNode TreeN.zero) (b d : TreeN) (hlt : TreeN.PathLT b d)
    (x : Child (r248Arity b)) (ρ : R248Word b) (U V : R174Vector o) :
    let a := r249Base o b
    let dd := r249Deep o b d (x :: ρ)
    let l := r249CL b d (x :: ρ)
    let n := r249CN b d (x :: ρ)
    omegaHaarAngle o a dd (r247E0 o a dd l n U) = omegaHaarCompletion_scale o 𝟘 (r247E0 o a dd l n U) ∧
    omegaHaarAngle o a dd (r247Emid o a dd l n U) = omegaHaarCompletion_scale o l (r247Emid o a dd l n U) ∧
    omegaHaarAngle o a dd (r247E1 o a dd l n U) = omegaHaarCompletion_scale o 𝟙 (r247E1 o a dd l n U) ∧
    omegaHaarCompletion_add o (r247E0 o a dd l n U) (omegaHaarCompletion_add o (r247Emid o a dd l n U) (r247E1 o a dd l n U)) = U ∧
    omegaHaarCompletion_add o (omegaHaarCompletion_scale o l (r247Emid o a dd l n U)) (r247E1 o a dd l n U) =
      omegaHaarAngle o a dd U ∧
    r247E0 o a dd l n (r247E0 o a dd l n U) = r247E0 o a dd l n U ∧
    r247Emid o a dd l n (r247Emid o a dd l n U) = r247Emid o a dd l n U ∧
    r247E1 o a dd l n (r247E1 o a dd l n U) = r247E1 o a dd l n U ∧
    omegaHaarCompletion_pair o (r247E0 o a dd l n U) V = omegaHaarCompletion_pair o U (r247E0 o a dd l n V) ∧
    omegaHaarCompletion_pair o (r247Emid o a dd l n U) V = omegaHaarCompletion_pair o U (r247Emid o a dd l n V) ∧
    omegaHaarCompletion_pair o (r247E1 o a dd l n U) V = omegaHaarCompletion_pair o U (r247E1 o a dd l n V) ∧
    omegaHaarCompletion_pair o (r247E0 o a dd l n U) (r247Emid o a dd l n V) = 𝟘 ∧
    omegaHaarCompletion_pair o (r247E0 o a dd l n U) (r247E1 o a dd l n V) = 𝟘 ∧
    omegaHaarCompletion_pair o (r247Emid o a dd l n U) (r247E1 o a dd l n V) = 𝟘 := by
  intro a dd l n
  have hp := r249C_path_poly o b d (TreeN.le_of_lt hlt) x ρ
  have hn := r249C_normalizes b d hlt x ρ
  exact ⟨r247_E_zero_eigen o a dd l n hp hn U,r247_E_middle_eigen o a dd l n hp U,r247_E_one_eigen o a dd l n hp U,
    r247_E_sum o a dd l n U,r247_A_reconstruct o a dd l n hn U,
    r247C_E0_idem o a dd l n hp hn U,r247C_Emid_idem o a dd l n hp hn U,r247C_E1_idem o a dd l n hp hn U,
    r247C_E0_selfAdjoint o a dd l n U V,r247C_Emid_selfAdjoint o a dd l n U V,r247C_E1_selfAdjoint o a dd l n U V,
    r247C_E0_Emid_orthogonal o a dd l n hp hn U V,r247C_E0_E1_orthogonal o a dd l n hp hn U V,
    r247C_Emid_E1_orthogonal o a dd l n hp U V⟩

theorem r249C_path_eigen_iff (o : OmegaNode TreeN.zero) (b d : TreeN) (hlt : TreeN.PathLT b d)
    (x : Child (r248Arity b)) (ρ : R248Word b) (U : R174Vector o) :
    let a := r249Base o b
    let dd := r249Deep o b d (x :: ρ)
    let l := r249CL b d (x :: ρ)
    let n := r249CN b d (x :: ρ)
    (omegaHaarAngle o a dd U = omegaHaarCompletion_scale o 𝟘 U ↔ r247E0 o a dd l n U = U) ∧
    (omegaHaarAngle o a dd U = omegaHaarCompletion_scale o l U ↔ r247Emid o a dd l n U = U) ∧
    (omegaHaarAngle o a dd U = omegaHaarCompletion_scale o 𝟙 U ↔ r247E1 o a dd l n U = U) := by
  intro a dd l n
  have hp := r249C_path_poly o b d (TreeN.le_of_lt hlt) x ρ
  have hn := r249C_normalizes b d hlt x ρ
  exact ⟨r247C_eigen_zero_iff o a dd l n hp hn U,r247C_eigen_middle_iff o a dd l n hp hn U,
    r247C_eigen_one_iff o a dd l n hp hn U⟩

-- L,m,K,e
private theorem r249C_cert_spec : polyCheck
    (((PE.var TreeN.zero)*(PE.var (TreeN.succ TreeN.zero)))*((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))
    (((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))+(((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))*(((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(PE.var TreeN.zero))+(-PE.one)))) = true := by
  decide +kernel

/-- Spektralform `A X = e·E(X,η)η + E₁X`. -/
theorem r249C_path_spectral (o : OmegaNode TreeN.zero) (b d : TreeN) (hlt : TreeN.PathLT b d)
    (x : Child (r248Arity b)) (ρ : R248Word b) (X : R174Vector o) :
    omegaHaarAngle o (r249Base o b) (r249Deep o b d (x :: ρ)) X =
      omegaHaarCompletion_add o
        (omegaHaarCompletion_scale o (TreeR.ofQ (r248CEnergy b d)*omegaHaarCompletion_pair o X (r249Eta o b (x :: ρ)))
          (r249Eta o b (x :: ρ)))
        (r247E1 o (r249Base o b) (r249Deep o b d (x :: ρ)) (r249CL b d (x :: ρ)) (r249CN b d (x :: ρ)) X) := by
  rw [← r247_A_reconstruct o _ _ _ _ (r249C_normalizes b d hlt x ρ) X,r249C_path_rank_one o b d hlt,
    omegaHaarCompletion_scale_mul]
  have hk := r249C_kappa b x ρ
  have hs : r249CL b d (x :: ρ)*(r249CK b (x :: ρ)*omegaHaarCompletion_pair o X (r249Eta o b (x :: ρ))) =
      TreeR.ofQ (r248CEnergy b d)*omegaHaarCompletion_pair o X (r249Eta o b (x :: ρ)) := by
    change TreeR.ofQ (r249NormSq b (Word.depth (x :: ρ))*r248CEnergy b d)*
      (r249CK b (x :: ρ)*omegaHaarCompletion_pair o X (r249Eta o b (x :: ρ))) = _
    rw [TreeR.ofQ_mul]
    calc _ = TreeR.ofQ (r248CEnergy b d)*omegaHaarCompletion_pair o X (r249Eta o b (x :: ρ)) +
          (TreeR.ofQ (r248CEnergy b d)*omegaHaarCompletion_pair o X (r249Eta o b (x :: ρ)))*
            (r249CK b (x :: ρ)*TreeR.ofQ (r249NormSq b (Word.depth (x :: ρ))) + -𝟙) :=
          polyCheck_sound (ρ := lookup [TreeR.ofQ (r249NormSq b (Word.depth (x :: ρ))),TreeR.ofQ (r248CEnergy b d),
            r249CK b (x :: ρ),omegaHaarCompletion_pair o X (r249Eta o b (x :: ρ))]) r249C_cert_spec
      _ = _ := by rw [hk,add_neg_cancel,mul_zero,add_zero]
  rw [hs]

/-! ## Unabhängigkeit von `q` bei festem `p` und Pfad (`q, q' > p`) -/

theorem r249C_Emid_q_independent (o : OmegaNode TreeN.zero) (b d d' : TreeN)
    (hlt : TreeN.PathLT b d) (hlt' : TreeN.PathLT b d') (x : Child (r248Arity b)) (ρ : R248Word b) (X : R174Vector o) :
    r247Emid o (r249Base o b) (r249Deep o b d (x :: ρ)) (r249CL b d (x :: ρ)) (r249CN b d (x :: ρ)) X =
      r247Emid o (r249Base o b) (r249Deep o b d' (x :: ρ)) (r249CL b d' (x :: ρ)) (r249CN b d' (x :: ρ)) X := by
  rw [r249C_path_rank_one o b d hlt,r249C_path_rank_one o b d' hlt']

theorem r249C_E1_block_q (o : OmegaNode TreeN.zero) (b d d' : TreeN) (h : TreeN.PathLE b d) (h' : TreeN.PathLE b d')
    (π : R248Word b)
    (hn : r249CN b d π*((𝟙 + -r249CL b d π)*r249CL b d π) = 𝟙)
    (hn' : r249CN b d' π*((𝟙 + -r249CL b d' π)*r249CL b d' π) = 𝟙)
    (wb : R248Word b) (A : TreeN → QStar) (hA : FinSum.sumC (r248Arity b) (fun c => A c.idx) = 𝟘) :
    r247E1 o (r249Base o b) (r249Deep o b d π) (r249CL b d π) (r249CN b d π) (r249Block o b wb A) =
      r247E1 o (r249Base o b) (r249Deep o b d' π) (r249CL b d' π) (r249CN b d' π) (r249Block o b wb A) := by
  rcases r249_trichotomy o b π wb with ⟨u,hu⟩ | ⟨s,c,hs⟩ | hd
  · subst hu
    exact (r247C_E1_on_one o _ _ _ _ hn _ (r249C_block_below o b d h π u A hA).1).trans
      (r247C_E1_on_one o _ _ _ _ hn' _ (r249C_block_below o b d' h' π u A hA).1).symm
  · subst hs
    exact (r247C_E1_on_feed o _ _ _ _ _ _ _ (r249C_block_ancestor o b d h s c wb A hA).1 (r249_eta_eigen o b d h _)).trans
      (r247C_E1_on_feed o _ _ _ _ _ _ _ (r249C_block_ancestor o b d' h' s c wb A hA).1 (r249_eta_eigen o b d' h' _)).symm
  · exact (r247C_E1_on_zero o _ _ _ _ _ (r249C_block_disjoint o b d π wb A hA hd).1).trans
      (r247C_E1_on_zero o _ _ _ _ _ (r249C_block_disjoint o b d' π wb A hA hd).1).symm

theorem r249C_E1_q_independent (o : OmegaNode TreeN.zero) (b d d' : TreeN)
    (hlt : TreeN.PathLT b d) (hlt' : TreeN.PathLT b d') (x : Child (r248Arity b)) (ρ : R248Word b) (X : R174Vector o) :
    r247E1 o (r249Base o b) (r249Deep o b d (x :: ρ)) (r249CL b d (x :: ρ)) (r249CN b d (x :: ρ)) X =
      r247E1 o (r249Base o b) (r249Deep o b d' (x :: ρ)) (r249CL b d' (x :: ρ)) (r249CN b d' (x :: ρ)) X := by
  apply (omegaHaarCompletion_difference_zero_iff o _ _).mp
  apply r249_zero_of_block_orth o b
  · rw [omegaHaarCompletion_reminimize_difference,r247C_E1_fixed,r247C_E1_fixed]
  · intro w A hA
    rw [omegaHaarCompletion_pair_difference_left,r247C_E1_selfAdjoint,
      r247C_E1_selfAdjoint o _ (r249Deep o b d' (x :: ρ))]
    change omegaHaarCompletion_pair o X (r247E1 o _ (r249Deep o b d (x :: ρ)) (r249CL b d (x :: ρ))
        (r249CN b d (x :: ρ)) (r249Block o b w A)) +
      -omegaHaarCompletion_pair o X (r247E1 o _ (r249Deep o b d' (x :: ρ)) (r249CL b d' (x :: ρ))
        (r249CN b d' (x :: ρ)) (r249Block o b w A)) = 𝟘
    rw [r249C_E1_block_q o b d d' (TreeN.le_of_lt hlt) (TreeN.le_of_lt hlt') (x :: ρ)
      (r249C_normalizes b d hlt x ρ) (r249C_normalizes b d' hlt' x ρ) w A hA,add_neg_cancel]

theorem r249C_E0_q_independent (o : OmegaNode TreeN.zero) (b d d' : TreeN)
    (hlt : TreeN.PathLT b d) (hlt' : TreeN.PathLT b d') (x : Child (r248Arity b)) (ρ : R248Word b) (X : R174Vector o) :
    r247E0 o (r249Base o b) (r249Deep o b d (x :: ρ)) (r249CL b d (x :: ρ)) (r249CN b d (x :: ρ)) X =
      r247E0 o (r249Base o b) (r249Deep o b d' (x :: ρ)) (r249CL b d' (x :: ρ)) (r249CN b d' (x :: ρ)) X := by
  rw [r247C_E0_form,r247C_E0_form o _ (r249Deep o b d' (x :: ρ)),r249C_Emid_q_independent o b d d' hlt hlt',
    r249C_E1_q_independent o b d d' hlt hlt']

/-! ## Nichtnullheit -/

theorem r249C_eval_ne_zero (o : OmegaNode TreeN.zero) (b : TreeN) (w : R248Word b) (c : Child (r248Arity b)) :
    r249Eval o b w c ≠ omegaHaarCompletion_zero o := by
  intro hz
  have e := r249_eval_unit o b w c
  rw [hz,omegaHaarCompletion_pair_zero_left] at e
  exact TreeR.zero_ne_one e

theorem r249C_Emid_nonzero (o : OmegaNode TreeN.zero) (b d : TreeN) (hlt : TreeN.PathLT b d)
    (x : Child (r248Arity b)) (ρ : R248Word b) :
    r247Emid o (r249Base o b) (r249Deep o b d (x :: ρ)) (r249CL b d (x :: ρ)) (r249CN b d (x :: ρ))
      (r249Eta o b (x :: ρ)) ≠ omegaHaarCompletion_zero o := by
  rw [r247C_Emid_on_middle o _ _ _ _ (r249C_normalizes b d hlt x ρ) _ (r249_eta_eigen o b d (TreeN.le_of_lt hlt) (x :: ρ))]
  exact r249_eta_nonzero o b x ρ

theorem r249C_E1_nonzero (o : OmegaNode TreeN.zero) (b d : TreeN) (hlt : TreeN.PathLT b d)
    (x : Child (r248Arity b)) (ρ : R248Word b) (c : Child (r248Arity b)) :
    r247E1 o (r249Base o b) (r249Deep o b d (x :: ρ)) (r249CL b d (x :: ρ)) (r249CN b d (x :: ρ))
      (r249Eval o b (x :: ρ) c) ≠ omegaHaarCompletion_zero o := by
  have h1 : omegaHaarAngle o (r249Base o b) (r249Deep o b d (x :: ρ)) (r249Eval o b (x :: ρ) c) =
      omegaHaarCompletion_scale o 𝟙 (r249Eval o b (x :: ρ) c) :=
    (r249C_block_below o b d (TreeN.le_of_lt hlt) (x :: ρ) [] (r249Amplitude b c) (r249_amp_balanced b c)).1
  rw [r247C_E1_on_one o _ _ _ _ (r249C_normalizes b d hlt x ρ) _ h1]
  exact r249C_eval_ne_zero o b (x :: ρ) c

theorem r249C_sibling_disjoint (o : OmegaNode TreeN.zero) (b : TreeN) (x y : Child (r248Arity b)) (ρ : R248Word b)
    (hxy : x ≠ y) :
    ∀ v, OmegaInCone TreeN.zero (omegaSelectedWordNode TreeN.zero o (x :: ρ)) v →
      ¬ OmegaInCone TreeN.zero (omegaSelectedWordNode TreeN.zero o (y :: ρ)) v := by
  intro v hx hy
  rcases omegaSelectedCone_overlap_comparable TreeN.zero o (x :: ρ) (y :: ρ) v hx hy with ⟨t,ht⟩ | ⟨t,ht⟩
  · have h2 : appL [x] ρ = appL (appL t [y]) ρ := by rw [appL_assoc]; exact ht
    have h3 := WordAlg.appL_right_cancel h2
    cases t with
    | nil => injection h3 with h4; exact hxy h4
    | cons z t =>
      injection h3 with _ h5
      cases t with
      | nil => cases h5
      | cons _ _ => cases h5
  · have h2 : appL [y] ρ = appL (appL t [x]) ρ := by rw [appL_assoc]; exact ht
    have h3 := WordAlg.appL_right_cancel h2
    cases t with
    | nil => injection h3 with h4; exact hxy h4.symm
    | cons z t =>
      injection h3 with _ h5
      cases t with
      | nil => cases h5
      | cons _ _ => cases h5

theorem r249C_E0_nonzero_sibling (o : OmegaNode TreeN.zero) (b d : TreeN)
    (x y : Child (r248Arity b)) (ρ : R248Word b) (c : Child (r248Arity b)) (hxy : x ≠ y) :
    r247E0 o (r249Base o b) (r249Deep o b d (x :: ρ)) (r249CL b d (x :: ρ)) (r249CN b d (x :: ρ))
      (r249Eval o b (y :: ρ) c) ≠ omegaHaarCompletion_zero o := by
  have h1 : omegaHaarAngle o (r249Base o b) (r249Deep o b d (x :: ρ)) (r249Eval o b (y :: ρ) c) =
      omegaHaarCompletion_scale o 𝟘 (r249Eval o b (y :: ρ) c) :=
    (r249C_block_disjoint o b d (x :: ρ) (y :: ρ) (r249Amplitude b c) (r249_amp_balanced b c)
      (r249C_sibling_disjoint o b x y ρ hxy)).1
  rw [r247C_E0_on_zero o _ _ _ _ _ h1]
  exact r249C_eval_ne_zero o b (y :: ρ) c

theorem r249C_E0_nonzero (o : OmegaNode TreeN.zero) (b d : TreeN)
    (x : Child (r248Arity b)) (ρ : R248Word b) :
    ∃ V : R174Vector o,
      r247E0 o (r249Base o b) (r249Deep o b d (x :: ρ)) (r249CL b d (x :: ρ)) (r249CN b d (x :: ρ)) V ≠
        omegaHaarCompletion_zero o := by
  let c0 : Child (r248Arity b) := Child.first (TreeN.zero_lt_succ _)
  let c1 : Child (r248Arity b) := Child.second (TreeN.lt_succ_of_le (TreeN.succ_le_of_lt (TreeN.zero_lt_succ b)))
  cases Child.decEq x c0 with
  | isTrue hx =>
    refine ⟨r249Eval o b (c1 :: ρ) c0,r249C_E0_nonzero_sibling o b d x c1 ρ c0 ?_⟩
    rw [hx]
    exact Child.first_ne_second _ _
  | isFalse hx =>
    exact ⟨r249Eval o b (c0 :: ρ) c0,r249C_E0_nonzero_sibling o b d x c0 ρ c0 hx⟩

/-! ## Diagonalfall `p = q` -/

/-- Für `p = q` verschwindet die Profilprojektion: `PZ = 0`. -/
theorem r249C_profile_projection_diag (o : OmegaNode TreeN.zero) (b : TreeN)
    (s0 : R248Word b) (c0 : Child (r248Arity b)) (w0 : R248Word b) :
    omegaHaarCompletion_reminimize o (r249Base o b) (r249Profile o b b (TreeN.le_refl b) (appL (appL s0 [c0]) w0)) =
      omegaHaarCompletion_zero o := by
  rw [r249_profile_projection,r248C_energy_diag,TreeR.ofQ_zero,omegaHaarCompletion_scale_zero]

/-- Für `p = q` annulliert `A` jeden echten Ahnenblock. -/
theorem r249C_ancestor_action_diag (o : OmegaNode TreeN.zero) (b : TreeN)
    (s : R248Word b) (c : Child (r248Arity b)) (w : R248Word b) (A : TreeN → QStar)
    (hA : FinSum.sumC (r248Arity b) (fun j => A j.idx) = 𝟘) :
    omegaHaarAngle o (r249Base o b) (r249Deep o b b (appL (appL s [c]) w)) (r249Block o b w A) =
      omegaHaarCompletion_zero o := by
  rw [r249_ancestor_action o b b (TreeN.le_refl b) s c w A hA,r248C_energy_diag,TreeR.ofQ_zero,mul_zero,
    omegaHaarCompletion_scale_zero]

end LocalStar.Rootless
