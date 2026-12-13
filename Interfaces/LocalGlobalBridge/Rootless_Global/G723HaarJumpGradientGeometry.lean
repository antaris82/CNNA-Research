import Rootless_Global.G687HaarBoundaryUltrametric
import Rootless_Global.G693HaarRegionalVladimirov

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

open Energy

def r186JumpKernel {q : TreeN} (a b : Word (Child q)) : QStar :=
  if a = b then 𝟘 else r164PrefixKernelMagnitude q (r165CommonPrefixDepth a b)

theorem r186JumpKernel_symm {q : TreeN} (a b : Word (Child q)) : r186JumpKernel a b = r186JumpKernel b a := by
  unfold r186JumpKernel
  by_cases h : a=b
  · subst b; rfl
  · rw [ite_eq_right h,ite_eq_right (fun e => h e.symm),r181Prefix_symm]

theorem r186JumpKernel_actual (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (a b : Word (Child q)) (ha : Word.depth a = n) (hb : Word.depth b = n) (hne : a ≠ b) :
    r186JumpKernel a b = -r165DensityMatrix q hq n a b := by
  unfold r186JumpKernel
  rw [ite_eq_right hne,r165DensityMatrix_offDiagonal q n hq a b ha hb hne,neg_neg]

theorem r186JumpKernel_scaled {q : TreeN} (a b : Word (Child q)) (hne : a ≠ b) :
    (natCast q + 𝟙) * r186JumpKernel a b =
      (natCast q + -𝟙) * (natCast q * (omegaWordLevelCount q (r165CommonPrefixDepth a b) * omegaWordLevelCount q (r165CommonPrefixDepth a b)) + 𝟙) := by
  unfold r186JumpKernel
  rw [ite_eq_right hne,r164PrefixKernel_closed]

def r186JumpGrad {α : Type} (f : α → QStar) (x y : α) : QStar := f x + -f y

theorem r186JumpGrad_diagonal {α : Type} (f : α → QStar) (x : α) : r186JumpGrad f x x = 𝟘 := add_neg_cancel _

theorem r186JumpGrad_skew {α : Type} (f : α → QStar) (x y : α) : r186JumpGrad f x y = -r186JumpGrad f y x := by
  unfold r186JumpGrad
  rw [neg_add,neg_neg,add_comm (-f y) (f x)]

theorem r186JumpGrad_commutator {α : Type} (f g : α → QStar) (x y : α) :
    r186JumpGrad (fun z => f z*g z) x y + -(f x*r186JumpGrad g x y) = r186JumpGrad f x y*g y := by
  unfold r186JumpGrad
  rw [left_distrib (f x) (g x) (-g y),mul_neg,neg_add,neg_neg,
    add_add_add_comm,add_neg_cancel,zero_add,right_distrib,neg_mul,add_comm (-(f y*g y)) (f x*g y)]

def r186JumpDiv {α : Type} (L : List α) (W : α → α → QStar) (F : α → α → QStar) (x : α) : QStar :=
  sumL L (fun y => W x y*(F x y + -F y x))

theorem r186JumpDiv_symmetric_zero {α : Type} (L : List α) (W F : α → α → QStar)
    (h : ∀ x y, F x y = F y x) (x : α) : r186JumpDiv L W F x = 𝟘 := by
  unfold r186JumpDiv
  apply sumL_eq_zero
  intro y _
  rw [h x y,add_neg_cancel,mul_zero]

theorem r186JumpDiv_grad {α : Type} (L : List α) (W : α → α → QStar) (f : α → QStar) (x : α) :
    r186JumpDiv L W (r186JumpGrad f) x = sumL L (fun y => W x y*((𝟙+𝟙)*r186JumpGrad f x y)) := by
  unfold r186JumpDiv
  apply sumL_congr
  intro y _
  rw [← r186JumpGrad_skew f x y,right_distrib,one_mul]

def r186CylinderGamma (q n : TreeN) (f : Word (Child q) → QStar) (y : Word (Child q)) : QStar :=
  (omegaHalfQ * omegaSectorCylinderWeight q n) * sumL (omegaSectorWords q n)
    (fun x => r186JumpKernel x y * (r186JumpGrad f x y * r186JumpGrad f x y))

theorem r186CylinderGamma_constant (q n : TreeN) (c : QStar) (y : Word (Child q)) :
    r186CylinderGamma q n (fun _ => c) y = 𝟘 := by
  unfold r186CylinderGamma
  have he : sumL (omegaSectorWords q n) (fun x => r186JumpKernel x y *
      (r186JumpGrad (fun _ => c) x y * r186JumpGrad (fun _ => c) x y)) = 𝟘 := by
    apply sumL_eq_zero
    intro x _
    change r186JumpKernel x y * ((c + -c)*(c + -c)) = 𝟘
    simp only [add_neg_cancel,mul_zero]
  rw [he,mul_zero]

end Rootless
end LocalStar
