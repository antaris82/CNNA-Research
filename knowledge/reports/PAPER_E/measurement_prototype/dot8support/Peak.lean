import CL287Orientation

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex ListOps CNNA.PaperFNativeSampling
open CNNA.TwinMirror CNNA.MirrorVisibility CNNA.MirrorReadout CNNA.Recombination CNNA.MirrorOverlap CNNA.MaskError CNNA.ReadError
namespace CNNA.Peak

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "D" => r173RotationNorm
local notation "M" => r173RotationMul
local notation "I" => r173RotationInv
local notation "U" => r173RotationOne
local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "Δ" => omegaHaarCompletion_difference

theorem phase_upper (k q : C) (hq : r173RotationUnit q) : (M q k).1 ≤ r84C_sqrtR (D k) := by
    have hu : D (M q k) = D k := by
        change D q = 𝟙 at hq
        rw [r173Rotation_norm_mul,hq,one_mul]
    have h := TreeR.add_le_add_right ((M q k).1*(M q k).1) (c109_mul_self_nonneg (M q k).2)
    rw [zero_add,add_comm ((M q k).2*(M q k).2)] at h
    change (M q k).1*(M q k).1 ≤ D (M q k) at h
    have hk : 𝟘 ≤ D k := c109_add_nonneg (c109_mul_self_nonneg k.1) (c109_mul_self_nonneg k.2)
    rw [hu,← r84C_sqrtR_square (D k) hk] at h
    exact r67C_le_of_sq_le _ _ (r84C_sqrtR_nonneg _) h

theorem phase_attained (k : C) (h : 𝟘 < D k) :
        ∃ q : C, r173RotationUnit q ∧ (M q k).1 = r84C_sqrtR (D k) := by
    let a := r84C_sqrtR (D k)
    have ha := r84C_sqrtR_nonneg (D k)
    have he := r84C_sqrtR_square _ (TreeR.le_of_lt h)
    have hp : 𝟘 < a := by
        have hh : 𝟘 < a*a := by rw [he]; exact h
        have h₁ := TreeR.add_le_add_right a (TreeR.le_of_lt (TreeR.zero_lt_one (K := QStar)))
        rw [zero_add] at h₁
        have h₂ := TreeR.mul_le_mul_of_nonneg_left ha h₁
        have h₃ := TreeR.add_lt_add_right a (TreeR.zero_lt_one (K := QStar))
        rw [zero_add] at h₃
        exact c109_pos_of_mul_pos (TreeR.lt_of_le_of_lt ha h₃) (TreeR.lt_of_lt_of_le hh h₂)
    obtain ⟨i,hi⟩ := TreeR.exists_inv_of_apart (Or.inr hp)
    let q := M (creal i) (I k)
    have hi' : i*a = 𝟙 := by rw [mul_comm,hi]
    have hk : D (I k) = D k := by
        unfold r173RotationNorm r173RotationInv
        dsimp only
        rw [r67C_id7]
    have hq : r173RotationUnit q := by
        change D q = 𝟙
        unfold q
        rw [r173Rotation_norm_mul,hk]
        change D (i,𝟘)*D k = 𝟙
        rw [c106_scalar_norm]
        rw [← he,mul_mul_mul_comm i i a a,hi',one_mul]
    have hM : M (I k) k = creal (D k) := by
        unfold r173RotationMul r173RotationInv creal r173RotationNorm
        dsimp only
        rw [neg_mul,neg_neg,neg_mul,mul_comm k.2 k.1,add_comm (-(k.1*k.2)),add_neg_cancel]
    refine ⟨q,hq,?_⟩
    unfold q
    rw [r173Rotation_mul_assoc,hM,← creal_mul]
    change i*D k = a
    rw [← he,← mul_assoc,hi',one_mul]

variable (p : N)

def rawOverlap {n : TreeN} (L : List (Slot n)) (x : H p) :=
    csum L (fun j => mirror (left p j x) (right p j x))

theorem raw_contrast {n : TreeN} (L : List (Slot n)) (x : H p) (q : C)
        (hq : r173RotationUnit q) (hd : L.Pairwise (fun i j => age i ≠ age j)) :
        maskContrast p L (maskGate p q x L) = (M q (rawOverlap p L x)).1+(M q (rawOverlap p L x)).1 := by
    rw [obs_contrast,rawOverlap,← csum_mul_left]
    change sumRL L _ = sumRL L _ + sumRL L _
    rw [← sumRL_add]
    apply sumRL_congr
    intro j hj
    obtain ⟨hl,hr⟩ := mask_on p q hq x j L hd (mem_of_InL hj)
    rw [hl,hr,mix_contrast,mirror_rotate]

theorem raw_total {n : TreeN} (L : List (Slot n)) (x : H p) (q : C)
        (hq : r173RotationUnit q) (hd : L.Pairwise (fun i j => age i ≠ age j)) :
        maskEnergy p L (maskGate p q x L) = maskEnergy p L x := by
    rw [obs_energy,obs_energy]
    apply sumRL_congr
    intro j hj
    obtain ⟨hl,hr⟩ := mask_on p q hq x j L hd (mem_of_InL hj)
    rw [hl,hr,unit_sum _ _ _ hq]

def PeakWitness (f : C → F) (v : F) : Prop :=
    (∀ q, r173RotationUnit q → f q ≤ v) ∧ ∃ q, r173RotationUnit q ∧ f q = v

theorem peak_error (f g : C → F) (v w e : F)
        (hf : PeakWitness f v) (hg : PeakWitness g w)
        (herr : ∀ q, r173RotationUnit q → -e ≤ f q+ -(g q) ∧ f q+ -(g q) ≤ e) :
        -e ≤ v+ -w ∧ v+ -w ≤ e := by
    obtain ⟨q,hq,heq⟩ := hf.2
    obtain ⟨r,hr,her⟩ := hg.2
    have h₁ := herr q hq
    have h₂ := herr r hr
    have ht := TreeR.add_le_add_left (f q) (TreeR.neg_le_neg (hg.1 q hq))
    have hu := TreeR.add_le_add_right (-(g r)) (hf.1 r hr)
    rw [heq] at ht h₁
    rw [her] at hu h₂
    exact ⟨TreeR.le_trans h₂.1 hu,TreeR.le_trans ht h₁.2⟩


theorem error_interval (m d e v w : F) (hm : 𝟘 < m) (he : 𝟘 ≤ e)
        (hd : m*((v+ -w)*(v+ -w)) ≤ CNNA.ReadError.four*d)
        (heq : m*(e*e) = CNNA.ReadError.four*d) :
        -e ≤ v+ -w ∧ v+ -w ≤ e := by
    rw [← heq] at hd
    have h : (v+ -w)*(v+ -w) ≤ e*e := by
        apply TreeR.le_of_not_lt
        intro hlt
        exact TreeR.not_lt_of_le hd (TreeR.mul_lt_mul_of_pos_left hm hlt)
    have h₁ := r67C_le_of_sq_le _ _ he h
    have h₂ : (-(v+ -w))*(-(v+ -w)) ≤ e*e := by rw [r67C_id7]; exact h
    have h₃ := TreeR.neg_le_neg (r67C_le_of_sq_le _ _ he h₂)
    rw [neg_neg] at h₃
    exact ⟨h₃,h₁⟩

theorem normalized_applied_peak {n : TreeN} (L : List (Slot n)) (b : TreeN) (z : C)
        (hz : r173RotationUnit z) (hd : L.Pairwise (fun i j => age i ≠ age j))
        (y : H p) (d e : F) (hy : B p (Δ p (preparation p half) y) (Δ p (preparation p half) y) ≤ d)
        (hm : d < totalMass b L) (hpos : 𝟘 < totalMass b L)
        (he : 𝟘 ≤ e) (heq : totalMass b L*(e*e) = CNNA.ReadError.four*d)
        (f g : C → F)
        (hf : ∀ q, r173RotationUnit q → totalMass b L*f q = (M q (overlapRead b z L)).1)
        (hg : ∀ q, r173RotationUnit q →
          maskEnergy p L (maskGate p q (TwinMirror.orbit p b z y n) L)*g q =
          maskContrast p L (maskGate p q (TwinMirror.orbit p b z y n) L))
        (v w : F) (hv : PeakWitness f v) (hw : PeakWitness g w) :
        -e ≤ v+ -w ∧ v+ -w ≤ e := by
    apply peak_error f g v w e hv hw
    intro q hq
    obtain ⟨u,u',hu,hu',hp,herr⟩ := preparation_error p L z q b hz hq hd y d hy hm hpos
    have e₁ := TreeR.mul_left_cancel_of_apart (Or.inr hpos) ((hf q hq).trans hu)
    have e₂ := TreeR.mul_left_cancel_of_apart (Or.inr hp) ((hg q hq).trans hu')
    rw [e₁,e₂]
    exact error_interval _ _ _ _ _ hpos he herr heq

end CNNA.Peak

