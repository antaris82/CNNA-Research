import Phase3_0008.PairedAlgebra
import Rootless_Global.G637HaarRotationCoordinates

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

def p3hScalarBound (c : CSeq QStar) : QStar :=
  natCast (twoPow (bnd c)) * natCast (twoPow (bnd c))

theorem p3h_scalar_bound_nonneg (c : CSeq QStar) : 𝟘 ≤ p3hScalarBound c := LocalStar.mul_self_nonneg _

theorem p3h_scalar_bound (c : CSeq QStar) : TreeR.mkR c * TreeR.mkR c ≤ TreeR.ofQ (p3hScalarBound c) := by
  apply omegaConverges_le_of_eventual_bound _ _ _
    (TreeR.converges_mul (TreeR.ofQ_seq_converges c) (TreeR.ofQ_seq_converges c)) (c.mod TreeN.zero)
  intro n hn
  rw [← TreeR.ofQ_mul]
  apply TreeR.ofQ_le_ofQ
  have h := abs_le_bnd c hn
  have hh := TOField.mul_le_mul (abs_nonneg (c.seq n)) h (abs_nonneg (c.seq n)) h
  rw [← abs_mul,abs_of_zero_le (LocalStar.mul_self_nonneg (c.seq n))] at hh
  exact hh

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "ℒ" => p3gBlockLimit o b x ρ
local notation "𝒜" => p3hBlockAdd o b x ρ

def p3hBlockScaleAuto (D : P3gBlockData) (c : CSeq QStar) : P3gBlockData :=
  p3hBlockScale o b x ρ D c (p3hScalarBound c) (p3h_scalar_bound_nonneg c) (p3h_scalar_bound c)

theorem p3h_block_scale_auto_limit (D : P3gBlockData) (c : CSeq QStar) :
    ℒ (p3hBlockScaleAuto o b x ρ D c) = omegaHaarCompletion_scale o (TreeR.mkR c) (ℒ D) :=
  p3h_block_scale_limit o b x ρ D c _ _ _

theorem p3h_block_J_add (D F : P3gBlockData) : ℒ (p3gBlockJ (𝒜 D F)) = ℒ (𝒜 (p3gBlockJ D) (p3gBlockJ F)) := by
  apply p3g_block_limit_congr o b x ρ
  intro i
  unfold p3gStreamCoeff p3gStreamName
  cases h : (p3gPairAddress i).2 with
  | false =>
    change -(TreeR.mkR (D.streams.oddName (p3gPairAddress i).1) + TreeR.mkR (F.streams.oddName (p3gPairAddress i).1)) = _
    exact neg_add _ _
  | true => rfl

theorem p3h_block_K_add (D F : P3gBlockData) : ℒ (p3gBlockK (𝒜 D F)) = ℒ (𝒜 (p3gBlockK D) (p3gBlockK F)) := by
  apply p3g_block_limit_congr o b x ρ
  intro i
  unfold p3gStreamCoeff p3gStreamName
  cases h : (p3gPairAddress i).2 with
  | false => rfl
  | true =>
    change -(TreeR.mkR (D.streams.oddName (p3gPairAddress i).1) + TreeR.mkR (F.streams.oddName (p3gPairAddress i).1)) = _
    exact neg_add _ _

theorem p3h_block_J_scale (D : P3gBlockData) (c : CSeq QStar) :
    ℒ (p3gBlockJ (p3hBlockScaleAuto o b x ρ D c)) = ℒ (p3hBlockScaleAuto o b x ρ (p3gBlockJ D) c) := by
  apply p3g_block_limit_congr o b x ρ
  intro i
  unfold p3gStreamCoeff p3gStreamName
  cases h : (p3gPairAddress i).2 with
  | false =>
    change -(TreeR.mkR c * TreeR.mkR (D.streams.oddName (p3gPairAddress i).1)) = TreeR.mkR c * -TreeR.mkR (D.streams.oddName (p3gPairAddress i).1)
    exact (mul_neg _ _).symm
  | true => rfl

theorem p3h_block_K_scale (D : P3gBlockData) (c : CSeq QStar) :
    ℒ (p3gBlockK (p3hBlockScaleAuto o b x ρ D c)) = ℒ (p3hBlockScaleAuto o b x ρ (p3gBlockK D) c) := by
  apply p3g_block_limit_congr o b x ρ
  intro i
  unfold p3gStreamCoeff p3gStreamName
  cases h : (p3gPairAddress i).2 with
  | false => rfl
  | true =>
    change -(TreeR.mkR c * TreeR.mkR (D.streams.oddName (p3gPairAddress i).1)) = TreeR.mkR c * -TreeR.mkR (D.streams.oddName (p3gPairAddress i).1)
    exact (mul_neg _ _).symm

theorem p3h_block_J_pair (D F : P3gBlockData) : omegaHaarCompletion_pair o (ℒ (p3gBlockJ D)) (ℒ (p3gBlockJ F)) = omegaHaarCompletion_pair o (ℒ D) (ℒ F) := by
  unfold omegaHaarCompletion_pair
  rw [← p3h_block_add_limit o b x ρ (p3gBlockJ D) (p3gBlockJ F),← p3h_block_J_add o b x ρ D F,
    p3g_block_J_energy,p3g_block_J_energy,p3g_block_J_energy,p3h_block_add_limit]

theorem p3h_block_K_pair (D F : P3gBlockData) : omegaHaarCompletion_pair o (ℒ (p3gBlockK D)) (ℒ (p3gBlockK F)) = omegaHaarCompletion_pair o (ℒ D) (ℒ F) := by
  unfold omegaHaarCompletion_pair
  rw [← p3h_block_add_limit o b x ρ (p3gBlockK D) (p3gBlockK F),← p3h_block_K_add o b x ρ D F,
    p3g_block_K_energy,p3g_block_K_energy,p3g_block_K_energy,p3h_block_add_limit]

theorem p3h_block_J_skew (D F : P3gBlockData) : omegaHaarCompletion_pair o (ℒ (p3gBlockJ D)) (ℒ F) = -omegaHaarCompletion_pair o (ℒ D) (ℒ (p3gBlockJ F)) := by
  have h := p3h_block_J_pair o b x ρ D (p3gBlockJ F)
  rw [p3h_block_J_square,omegaHaarCompletion_pair_neg_right] at h
  rw [← h,neg_neg]

theorem p3h_block_K_selfAdjoint (D F : P3gBlockData) : omegaHaarCompletion_pair o (ℒ (p3gBlockK D)) (ℒ F) = omegaHaarCompletion_pair o (ℒ D) (ℒ (p3gBlockK F)) := by
  have h := p3h_block_K_pair o b x ρ D (p3gBlockK F)
  rw [p3g_block_K_square] at h
  exact h

def p3hBlockSetoid : Setoid P3gBlockData where
  r := fun D F => ℒ D = ℒ F
  iseqv := ⟨fun _ => rfl,fun {_ _} h => h.symm,fun {_ _ _} h g => h.trans g⟩

def P3hPairSpace : Type := Quotient (p3hBlockSetoid o b x ρ)

def p3hPairClass (D : P3gBlockData) : P3hPairSpace o b x ρ := Quotient.mk (p3hBlockSetoid o b x ρ) D

def p3hPairRealize : P3hPairSpace o b x ρ → R174Vector o := Quotient.lift ℒ (fun _ _ h => h)

theorem p3h_pair_realize_injective : Function.Injective (p3hPairRealize o b x ρ) := by
  intro A B h
  induction A using Quotient.ind with
  | _ D =>
    induction B using Quotient.ind with
    | _ F => exact Quotient.sound h

theorem p3h_pair_realize_image (X : R174Vector o) : (∃ A : P3hPairSpace o b x ρ, p3hPairRealize o b x ρ A = X) ↔ p3hRealized o b x ρ X := by
  constructor
  · intro ⟨A,hA⟩
    induction A using Quotient.ind with
    | _ D => exact ⟨D,hA⟩
  · intro ⟨D,hD⟩
    exact ⟨p3hPairClass o b x ρ D,hD⟩

def p3hPairJ : P3hPairSpace o b x ρ → P3hPairSpace o b x ρ :=
  Quotient.lift (fun D => p3hPairClass o b x ρ (p3gBlockJ D)) (fun D F h => Quotient.sound (p3g_block_J_well_defined o b x ρ D F h))

def p3hPairK : P3hPairSpace o b x ρ → P3hPairSpace o b x ρ :=
  Quotient.lift (fun D => p3hPairClass o b x ρ (p3gBlockK D)) (fun D F h => Quotient.sound (p3g_block_K_well_defined o b x ρ D F h))

def p3hPairNeg : P3hPairSpace o b x ρ → P3hPairSpace o b x ρ :=
  Quotient.lift (fun D => p3hPairClass o b x ρ (p3hBlockNeg D)) (by
    intro D F h
    apply Quotient.sound
    change ℒ (p3hBlockNeg D) = ℒ (p3hBlockNeg F)
    rw [p3h_block_neg_limit,p3h_block_neg_limit]
    exact congrArg (omegaHaarCompletion_neg o) h)

def p3hPairAdd : P3hPairSpace o b x ρ → P3hPairSpace o b x ρ → P3hPairSpace o b x ρ :=
  Quotient.lift (fun D => Quotient.lift (fun F => p3hPairClass o b x ρ (𝒜 D F)) (by
    intro F G h
    apply Quotient.sound
    change ℒ (𝒜 D F) = ℒ (𝒜 D G)
    rw [p3h_block_add_limit,p3h_block_add_limit]
    exact congrArg (omegaHaarCompletion_add o (ℒ D)) h)) (by
    intro D E h
    funext A
    induction A using Quotient.ind with
    | _ F =>
      apply Quotient.sound
      change ℒ (𝒜 D F) = ℒ (𝒜 E F)
      rw [p3h_block_add_limit,p3h_block_add_limit]
      exact congrArg (fun X => omegaHaarCompletion_add o X (ℒ F)) h)

def p3hPairScale : TreeR QStar → P3hPairSpace o b x ρ → P3hPairSpace o b x ρ :=
  Quot.lift (fun c => Quotient.lift (fun D => p3hPairClass o b x ρ (p3hBlockScaleAuto o b x ρ D c)) (by
    intro D F h
    apply Quotient.sound
    change ℒ (p3hBlockScaleAuto o b x ρ D c) = ℒ (p3hBlockScaleAuto o b x ρ F c)
    rw [p3h_block_scale_auto_limit,p3h_block_scale_auto_limit]
    exact congrArg (omegaHaarCompletion_scale o (TreeR.mkR c)) h)) (by
    intro c d h
    funext A
    induction A using Quotient.ind with
    | _ D =>
      apply Quotient.sound
      change ℒ (p3hBlockScaleAuto o b x ρ D c) = ℒ (p3hBlockScaleAuto o b x ρ D d)
      rw [p3h_block_scale_auto_limit,p3h_block_scale_auto_limit,TreeR.mkR_sound h])

theorem p3h_pair_realize_neg (A : P3hPairSpace o b x ρ) :
    p3hPairRealize o b x ρ (p3hPairNeg o b x ρ A) = omegaHaarCompletion_neg o (p3hPairRealize o b x ρ A) := by
  induction A using Quotient.ind with
  | _ D => exact p3h_block_neg_limit o b x ρ D

theorem p3h_pair_realize_add (A B : P3hPairSpace o b x ρ) :
    p3hPairRealize o b x ρ (p3hPairAdd o b x ρ A B) = omegaHaarCompletion_add o (p3hPairRealize o b x ρ A) (p3hPairRealize o b x ρ B) := by
  induction A using Quotient.ind with
  | _ D =>
    induction B using Quotient.ind with
    | _ F => exact p3h_block_add_limit o b x ρ D F

theorem p3h_pair_realize_scale (c : TreeR QStar) (A : P3hPairSpace o b x ρ) :
    p3hPairRealize o b x ρ (p3hPairScale o b x ρ c A) = omegaHaarCompletion_scale o c (p3hPairRealize o b x ρ A) := by
  induction c using TreeR.ind_mkR with
  | h r =>
    induction A using Quotient.ind with
    | _ D => exact p3h_block_scale_auto_limit o b x ρ D r

theorem p3h_pair_J_square (A : P3hPairSpace o b x ρ) : p3hPairJ o b x ρ (p3hPairJ o b x ρ A) = p3hPairNeg o b x ρ A := by
  apply p3h_pair_realize_injective o b x ρ
  induction A using Quotient.ind with
  | _ D =>
    change ℒ (p3gBlockJ (p3gBlockJ D)) = ℒ (p3hBlockNeg D)
    rw [p3h_block_J_square,p3h_block_neg_limit]

theorem p3h_pair_K_square (A : P3hPairSpace o b x ρ) : p3hPairK o b x ρ (p3hPairK o b x ρ A) = A := by
  apply p3h_pair_realize_injective o b x ρ
  induction A using Quotient.ind with
  | _ D => exact p3g_block_K_square o b x ρ D

theorem p3h_pair_JK_anticommute (A : P3hPairSpace o b x ρ) : p3hPairJ o b x ρ (p3hPairK o b x ρ A) = p3hPairNeg o b x ρ (p3hPairK o b x ρ (p3hPairJ o b x ρ A)) := by
  apply p3h_pair_realize_injective o b x ρ
  induction A using Quotient.ind with
  | _ D =>
    change ℒ (p3gBlockJ (p3gBlockK D)) = ℒ (p3hBlockNeg (p3gBlockK (p3gBlockJ D)))
    rw [p3h_block_JK_anticommute,p3h_block_neg_limit]

theorem p3h_pair_J_add (A B : P3hPairSpace o b x ρ) : p3hPairJ o b x ρ (p3hPairAdd o b x ρ A B) = p3hPairAdd o b x ρ (p3hPairJ o b x ρ A) (p3hPairJ o b x ρ B) := by
  apply p3h_pair_realize_injective o b x ρ
  induction A using Quotient.ind with
  | _ D =>
    induction B using Quotient.ind with
    | _ F => exact p3h_block_J_add o b x ρ D F

theorem p3h_pair_K_add (A B : P3hPairSpace o b x ρ) : p3hPairK o b x ρ (p3hPairAdd o b x ρ A B) = p3hPairAdd o b x ρ (p3hPairK o b x ρ A) (p3hPairK o b x ρ B) := by
  apply p3h_pair_realize_injective o b x ρ
  induction A using Quotient.ind with
  | _ D =>
    induction B using Quotient.ind with
    | _ F => exact p3h_block_K_add o b x ρ D F

theorem p3h_pair_J_scale (c : TreeR QStar) (A : P3hPairSpace o b x ρ) : p3hPairJ o b x ρ (p3hPairScale o b x ρ c A) = p3hPairScale o b x ρ c (p3hPairJ o b x ρ A) := by
  apply p3h_pair_realize_injective o b x ρ
  induction c using TreeR.ind_mkR with
  | h r =>
    induction A using Quotient.ind with
    | _ D => exact p3h_block_J_scale o b x ρ D r

theorem p3h_pair_K_scale (c : TreeR QStar) (A : P3hPairSpace o b x ρ) : p3hPairK o b x ρ (p3hPairScale o b x ρ c A) = p3hPairScale o b x ρ c (p3hPairK o b x ρ A) := by
  apply p3h_pair_realize_injective o b x ρ
  induction c using TreeR.ind_mkR with
  | h r =>
    induction A using Quotient.ind with
    | _ D => exact p3h_block_K_scale o b x ρ D r

def p3hPairE (A B : P3hPairSpace o b x ρ) : TreeR QStar := omegaHaarCompletion_pair o (p3hPairRealize o b x ρ A) (p3hPairRealize o b x ρ B)

theorem p3h_pair_J_isometry (A B : P3hPairSpace o b x ρ) : p3hPairE o b x ρ (p3hPairJ o b x ρ A) (p3hPairJ o b x ρ B) = p3hPairE o b x ρ A B := by
  induction A using Quotient.ind with
  | _ D =>
    induction B using Quotient.ind with
    | _ F => exact p3h_block_J_pair o b x ρ D F

theorem p3h_pair_K_isometry (A B : P3hPairSpace o b x ρ) : p3hPairE o b x ρ (p3hPairK o b x ρ A) (p3hPairK o b x ρ B) = p3hPairE o b x ρ A B := by
  induction A using Quotient.ind with
  | _ D =>
    induction B using Quotient.ind with
    | _ F => exact p3h_block_K_pair o b x ρ D F

theorem p3h_pair_J_skew (A B : P3hPairSpace o b x ρ) : p3hPairE o b x ρ (p3hPairJ o b x ρ A) B = -p3hPairE o b x ρ A (p3hPairJ o b x ρ B) := by
  induction A using Quotient.ind with
  | _ D =>
    induction B using Quotient.ind with
    | _ F => exact p3h_block_J_skew o b x ρ D F

theorem p3h_pair_K_selfAdjoint (A B : P3hPairSpace o b x ρ) : p3hPairE o b x ρ (p3hPairK o b x ρ A) B = p3hPairE o b x ρ A (p3hPairK o b x ρ B) := by
  induction A using Quotient.ind with
  | _ D =>
    induction B using Quotient.ind with
    | _ F => exact p3h_block_K_selfAdjoint o b x ρ D F

def p3hHermitian (A B : P3hPairSpace o b x ρ) : r173RotationCoord := (p3hPairE o b x ρ A B,p3hPairE o b x ρ (p3hPairJ o b x ρ A) B)

theorem p3h_hermitian_conjugate (A B : P3hPairSpace o b x ρ) : p3hHermitian o b x ρ B A = r173RotationInv (p3hHermitian o b x ρ A B) := by
  unfold p3hHermitian r173RotationInv
  apply Prod.ext
  · exact omegaHaarCompletion_pair_comm o _ _
  · change p3hPairE o b x ρ (p3hPairJ o b x ρ B) A = -p3hPairE o b x ρ (p3hPairJ o b x ρ A) B
    rw [p3h_pair_J_skew o b x ρ B A]
    exact congrArg (fun z : TreeR QStar => -z) (omegaHaarCompletion_pair_comm o _ _)

theorem p3h_hermitian_i_right (A B : P3hPairSpace o b x ρ) : p3hHermitian o b x ρ A (p3hPairJ o b x ρ B) = r173RotationMul (𝟘,𝟙) (p3hHermitian o b x ρ A B) := by
  unfold p3hHermitian r173RotationMul
  apply Prod.ext
  · change p3hPairE o b x ρ A (p3hPairJ o b x ρ B) = 𝟘 * p3hPairE o b x ρ A B + -(𝟙 * p3hPairE o b x ρ (p3hPairJ o b x ρ A) B)
    rw [zero_mul,one_mul,zero_add,p3h_pair_J_skew,neg_neg]
  · change p3hPairE o b x ρ (p3hPairJ o b x ρ A) (p3hPairJ o b x ρ B) = 𝟙 * p3hPairE o b x ρ A B + 𝟘 * p3hPairE o b x ρ (p3hPairJ o b x ρ A) B
    rw [one_mul,zero_mul,add_zero,p3h_pair_J_isometry]

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3hScalarBound
#print axioms LocalStar.Rootless.p3h_scalar_bound_nonneg
#print axioms LocalStar.Rootless.p3h_scalar_bound
#print axioms LocalStar.Rootless.p3hBlockScaleAuto
#print axioms LocalStar.Rootless.p3h_block_scale_auto_limit
#print axioms LocalStar.Rootless.p3h_block_J_add
#print axioms LocalStar.Rootless.p3h_block_K_add
#print axioms LocalStar.Rootless.p3h_block_J_scale
#print axioms LocalStar.Rootless.p3h_block_K_scale
#print axioms LocalStar.Rootless.p3h_block_J_pair
#print axioms LocalStar.Rootless.p3h_block_K_pair
#print axioms LocalStar.Rootless.p3h_block_J_skew
#print axioms LocalStar.Rootless.p3h_block_K_selfAdjoint
#print axioms LocalStar.Rootless.p3hBlockSetoid
#print axioms LocalStar.Rootless.P3hPairSpace
#print axioms LocalStar.Rootless.p3hPairClass
#print axioms LocalStar.Rootless.p3hPairRealize
#print axioms LocalStar.Rootless.p3h_pair_realize_injective
#print axioms LocalStar.Rootless.p3h_pair_realize_image
#print axioms LocalStar.Rootless.p3hPairJ
#print axioms LocalStar.Rootless.p3hPairK
#print axioms LocalStar.Rootless.p3hPairNeg
#print axioms LocalStar.Rootless.p3hPairAdd
#print axioms LocalStar.Rootless.p3hPairScale
#print axioms LocalStar.Rootless.p3h_pair_realize_neg
#print axioms LocalStar.Rootless.p3h_pair_realize_add
#print axioms LocalStar.Rootless.p3h_pair_realize_scale
#print axioms LocalStar.Rootless.p3h_pair_J_square
#print axioms LocalStar.Rootless.p3h_pair_K_square
#print axioms LocalStar.Rootless.p3h_pair_JK_anticommute
#print axioms LocalStar.Rootless.p3h_pair_J_add
#print axioms LocalStar.Rootless.p3h_pair_K_add
#print axioms LocalStar.Rootless.p3h_pair_J_scale
#print axioms LocalStar.Rootless.p3h_pair_K_scale
#print axioms LocalStar.Rootless.p3hPairE
#print axioms LocalStar.Rootless.p3h_pair_J_isometry
#print axioms LocalStar.Rootless.p3h_pair_K_isometry
#print axioms LocalStar.Rootless.p3h_pair_J_skew
#print axioms LocalStar.Rootless.p3h_pair_K_selfAdjoint
#print axioms LocalStar.Rootless.p3hHermitian
#print axioms LocalStar.Rootless.p3h_hermitian_conjugate
#print axioms LocalStar.Rootless.p3h_hermitian_i_right
