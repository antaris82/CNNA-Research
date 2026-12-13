import Rootless_Global.G601HaarCylinderDensityMatrix

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

open Energy

def r165CommonPrefixDepth {q : TreeN} : Word (Child q) → Word (Child q) → TreeN
  | [], _ => TreeN.zero
  | _ :: _, [] => TreeN.zero
  | c :: a, d :: b => if c :: a = d :: b then TreeN.succ (Word.depth a) else r165CommonPrefixDepth a b

theorem r165CommonPrefixDepth_self {q : TreeN} (a : Word (Child q)) : r165CommonPrefixDepth a a = Word.depth a := by
  cases a with
  | nil => rfl
  | cons c a =>
    change (if c :: a = c :: a then TreeN.succ (Word.depth a) else r165CommonPrefixDepth a a) = _
    rw [ite_eq_left (show c :: a = c :: a from rfl)]
    rfl

theorem r165CommonPrefixDepth_step {q : TreeN} (c d : Child q) (a b : Word (Child q))
    (h : c :: a ≠ d :: b) : r165CommonPrefixDepth (c::a) (d::b) = r165CommonPrefixDepth a b := by
  change (if c :: a = d :: b then TreeN.succ (Word.depth a) else r165CommonPrefixDepth a b) = _
  rw [ite_eq_right h]

theorem r165DensityMatrix_diagonal (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (a : Word (Child q)) (ha : Word.depth a = n) :
    r165DensityMatrix q hq n a a = r164CommonPrefixContribution q n := by
  induction n generalizing a with
  | nil => exact r165CylinderEnergy_base q hq _ _
  | cons t n ih =>
    cases t
    cases a with
    | nil => cases ha
    | cons c a =>
      have hn : Word.depth a = n := TreeN.succ_injective ha
      change r165DensityMatrix q hq (TreeN.succ n) (c::a) (c::a) = _
      rw [r165DensityMatrix_step q n hq c c a a hn,ih a hn,
        ite_eq_left (show c::a = c::a from rfl),ite_eq_left (show a = a from rfl)] <;> rfl

theorem r165DensityMatrix_offDiagonal (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (a b : Word (Child q)) (ha : Word.depth a = n) (hb : Word.depth b = n) (hne : a ≠ b) :
    r165DensityMatrix q hq n a b = -r164PrefixKernelMagnitude q (r165CommonPrefixDepth a b) := by
  induction n generalizing a b with
  | nil =>
    cases a with
    | cons c a => exact False.elim (TreeN.succ_ne_zero _ ha)
    | nil =>
      cases b with
      | cons d b => exact False.elim (TreeN.succ_ne_zero _ hb)
      | nil => exact False.elim (hne rfl)
  | cons t n ih =>
    cases t
    cases a with
    | nil => cases ha
    | cons c a =>
      cases b with
      | nil => cases hb
      | cons d b =>
        have han : Word.depth a = n := TreeN.succ_injective ha
        have hbn : Word.depth b = n := TreeN.succ_injective hb
        change r165DensityMatrix q hq (TreeN.succ n) (c::a) (d::b) = _
        rw [r165DensityMatrix_step q n hq c d a b han,ite_eq_right hne,r165CommonPrefixDepth_step c d a b hne]
        by_cases he : a = b
        · subst b
          rw [ite_eq_left (show a = a from rfl),zero_add,r165DensityMatrix_diagonal q n hq a han,
            r165CommonPrefixDepth_self a,han]
          unfold r164PrefixKernelMagnitude
          rw [mul_neg,LocalStar.neg_sub_eq]
        · rw [ite_eq_right he,neg_zero,add_zero,mul_zero,add_zero,ih a b han hbn he]

theorem r165DensityMatrix_closed (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (a b : Word (Child q)) (ha : Word.depth a = n) (hb : Word.depth b = n) (hne : a ≠ b) :
    (natCast q + 𝟙) * r165DensityMatrix q hq n a b =
      -((natCast q + -𝟙) * (natCast q * (omegaWordLevelCount q (r165CommonPrefixDepth a b) *
        omegaWordLevelCount q (r165CommonPrefixDepth a b)) + 𝟙)) := by
  rw [r165DensityMatrix_offDiagonal q n hq a b ha hb hne,mul_neg,r164PrefixKernel_closed]

end Rootless
end LocalStar
