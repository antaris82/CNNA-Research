import NativeSiblingReadBoundaryDraft

open CSR CRing TField TOField TreeR ListOps LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeSampling CNNA.PaperFSibling CNNA.PaperFSiblingWord CNNA.PaperFSiblingRead
namespace CNNA.PaperFFixedReference

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "M" => r173RotationMul
local notation "J" => r173RotationInv
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "Y" k => Child (r248Arity k)
local notation "T" => c106Cross
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "h₀" => c109Half

def amplitude (p : N) {k : TreeN} (i j : Y k) (d : F) (w : C) (X : H p) : F :=
  let v := T (M (creal d) (read p i j true X)) w
  v.1 + v.2

def effect (p : N) {k : TreeN} (i j : Y k) (d : F) (w : C) (X : H p) : F :=
  amplitude p i j d w X*amplitude p i j d w X*h₀

theorem amplitude_add (p : N) {k : TreeN} (i j : Y k) (d : F) (w : C) (X Y' : H p) :
    amplitude p i j d w (A p X Y') = amplitude p i j d w X + amplitude p i j d w Y' := by
  have he : read p i j true (A p X Y') = cadd (read p i j true X) (read p i j true Y') := by
    unfold CNNA.PaperFSiblingWord.read cadd c106Add
    simp only [omegaHaarCompletion_pair_add_right,left_distrib]
  unfold amplitude c106Cross
  rw [he,cmul_add]
  unfold cadd
  rw [c106_mul_add_right]
  dsimp only [c106Add]
  exact add_add_add_comm _ _ _ _

theorem amplitude_neg (p : N) {k : TreeN} (i j : Y k) (d : F) (w : C) (X : H p) :
    amplitude p i j d w (omegaHaarCompletion_neg p X) = -amplitude p i j d w X := by
  have he : read p i j true (omegaHaarCompletion_neg p X) = cneg (read p i j true X) := by
    unfold CNNA.PaperFSiblingWord.read cneg
    simp only [omegaHaarCompletion_pair_neg_right,mul_neg]
  unfold amplitude c106Cross
  rw [he,cmul_neg,r173Rotation_mul_comm (cneg _),cmul_neg,r173Rotation_mul_comm (J w)]
  exact (neg_add _ _).symm

theorem effect_quadratic (p : N) {k : TreeN} (i j : Y k) (d : F) (w : C) :
    Quadratic p (effect p i j d w) := by
  intro X Y'
  unfold effect omegaHaarCompletion_difference
  rw [amplitude_add,amplitude_neg,amplitude_add]
  let a := PE.var o
  let b := PE.var TreeN.one
  let t := PE.var TreeN.two
  exact polyCheck_sound (lookup [amplitude p i j d w X,amplitude p i j d w Y',h₀])
    (show polyCheck ((a+ -b)*(a+ -b)*t+(a+b)*(a+b)*t)
      ((a*a*t+a*a*t)+(b*b*t+b*b*t)) = true from by decide +kernel)

theorem fixed_reference_exact (p : N) {b : TreeN} (i j : Y (s b)) (hij : i ≠ j) :
    ∃ d : F, ∀ w, r173RotationUnit w →
      Quadratic p (effect p i j d w) ∧
      ∀ z, r173RotationUnit z →
      effect p i j d w (superposition p i j z w) = responseWeight (T z w) := by
  obtain ⟨d,hd⟩ := TreeR.exists_inv_of_apart (Or.inr (gain_pos p i j hij true))
  refine ⟨d,?_⟩
  intro w hw
  refine ⟨effect_quadratic p i j d w,?_⟩
  intro z hz
  have he : M (creal d) (read p i j true (superposition p i j z w)) = z := by
    rw [(read_superposition p i j hij z w).1,← r173Rotation_mul_assoc,← creal_mul,mul_comm d,hd,
      r173Rotation_mul_comm]
    exact r173Rotation_mul_one z
  have ht : r173RotationUnit (T z w) := r173Rotation_mul_unit z _ hz (r173Rotation_inv_unit w hw)
  unfold effect amplitude
  rw [he,rotating_register_weight _ ht]

#print axioms fixed_reference_exact
end CNNA.PaperFFixedReference
