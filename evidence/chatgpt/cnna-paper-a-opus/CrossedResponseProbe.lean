import Phase3_0163.ComplementInteraction
import Phase3_0254.CR53d36368TimeDensity

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless

namespace PaperAReview

local instance : DecidableEq QStar := fun x y => decEqK x y
local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "b₀" => TreeN.zero
local notation "b₁" => TreeN.succ TreeN.zero

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def eight : TreeN := TreeN.two * (TreeN.two * TreeN.two)
def eighth : QStar := inv (natCast eight)
def sevenSixtyFourths : QStar := (𝟙 + -eighth) * eighth
def sixtyFourSevenths : QStar := inv sevenSixtyFourths

theorem lambda_binary_ternary : r249Lambda b₀ b₁ b₁ = eighth := by
  decide +kernel

theorem commutator_square (p : N) (a d : OmegaHaarAnchorIndex) (D : R252RankData p a d) (x y : TreeR QStar) :
    let C := omegaHaarCompletion_commutator p a d
    C (C (r252Plane D x y)) =
      omegaHaarCompletion_scale p (-((𝟙 + -D.l) * D.l)) (r252Plane D x y) := by
  dsimp only
  let k := (𝟙 + -D.l) * D.l
  let t := D.r * k
  let X := r252Plane D x y
  have ht : t * t = k := by
    change (D.r * k) * (D.r * k) = k
    rw [← mul_assoc, mul_right_comm D.r k D.r, D.norm, one_mul]
  have hC (Y : H p) :
      omegaHaarCompletion_commutator p a d Y = omegaHaarCompletion_scale p t (r252J D Y) :=
    r252_C_from_J D Y
  rw [hC X, hC, r252_J_scale, omegaHaarCompletion_scale_mul, ht, r252_J_square, r252_support_on_plane]
  apply omegaHaarCompletion_pair_ext p
  intro Y
  rw [omegaHaarCompletion_pair_scale_right, omegaHaarCompletion_pair_neg_right,
    omegaHaarCompletion_pair_scale_right, mul_neg, neg_mul]

theorem binary_ternary_plane (p u : N) (c : Child (r248Arity b₀)) :
    let v := omegaSelectedWordNode TreeN.zero u [c]
    let C := p3ogComm p ⟨u,b₁⟩ ⟨v,b₁⟩ ⟨u,b₀⟩ ⟨v,b₀⟩
    ∃ D : R252RankData p ⟨u,b₀⟩ ⟨v,b₁⟩,
      D.l = TreeR.ofQ eighth ∧
      D.r = r84C_sqrtR (TreeR.ofQ sixtyFourSevenths) ∧
      (∀ X : H p, (∃ Y : H p, C Y = X) ↔ ∃ x y : TreeR QStar, X = r252Plane D x y) ∧
      (∀ x y : TreeR QStar, C (C (r252Plane D x y)) =
        omegaHaarCompletion_scale p (TreeR.ofQ (-sevenSixtyFourths)) (r252Plane D x y)) := by
  dsimp only
  let v := omegaSelectedWordNode TreeN.zero u [c]
  let C := p3ogComm p ⟨u,b₁⟩ ⟨v,b₁⟩ ⟨u,b₀⟩ ⟨v,b₀⟩
  have hlt : TreeN.PathLT b₀ b₁ := TreeN.zero_lt_succ _
  let D := r252RebaseData (r252PathData u b₀ b₁ hlt c []) p
  have hReach : OmegaSelectedWordReach TreeN.zero u (r248Arity b₀) v :=
    (omegaSelectedWordReach_iff_image TreeN.zero u (r248Arity b₀) v).mpr ⟨[c],rfl⟩
  have hComm (X : H p) : C X = omegaHaarCompletion_commutator p ⟨u,b₀⟩ ⟨v,b₁⟩ X :=
    p3og_same_path p u v b₀ b₁ (TreeN.le_of_lt hlt) hReach X
  have hl : D.l = TreeR.ofQ eighth := congrArg TreeR.ofQ lambda_binary_ternary
  have hr : D.r = r84C_sqrtR (TreeR.ofQ sixtyFourSevenths) :=
    congrArg r240RationalNormalizer lambda_binary_ternary
  refine ⟨D, hl, hr, ?_, ?_⟩
  · intro X
    change (∃ Y : H p, C Y = X) ↔ _
    simpa only [hComm] using r252_C_image D X
  · intro x y
    change C (C (r252Plane D x y)) = _
    simp only [hComm]
    rw [commutator_square, hl]
    simp only [sevenSixtyFourths, TreeR.ofQ_neg, TreeR.ofQ_mul, TreeR.ofQ_add, TreeR.ofQ_one] <;> rfl

theorem time_density_normalization (b : TreeN) :
    ∃ t : TreeR QStar, (𝟙 + CNNA.PaperFNativeSampling.nativeOutletSurvival b) * t = 𝟙 := by
  let eta := CNNA.PaperFNativeSampling.nativeOutletSurvival b
  have hEta : 𝟘 < eta := (CNNA.PaperFNativeSampling.native_outlet_survival_interval b).1
  have h : (𝟙 : TreeR QStar) < 𝟙 + eta := by
    have e := TreeR.add_lt_add_right (𝟙 : TreeR QStar) hEta
    rw [zero_add, add_comm eta 𝟙] at e
    exact e
  exact TreeR.exists_inv_of_apart (Or.inr (TreeR.lt_trans zero_lt_one h))

#print axioms lambda_binary_ternary
#print axioms binary_ternary_plane
#print axioms time_density_normalization

end PaperAReview
