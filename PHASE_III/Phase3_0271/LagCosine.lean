import Phase3_0271.LagArc
import Phase3_0261.CL288NativeBinaryPhaseCounter

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEPrototype.ReturnStep
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open CNNA.PaperEPrototype
namespace CNNA.PaperELag

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "H" => c109Half
local notation "L" => TreeN.PathLE
local notation "Lt" => TreeN.PathLT
local notation "num" => (TreeR.natR : TreeN → F)

structure Cosine (A : Quad → F) : Prop where
  range : ∀ x, 𝟘 ≤ A x ∧ A x ≤ 𝟙
  opposite : ∀ x, A (qneg x) = 𝟙 + -A x
  anti : ∀ x y, eval x ≤ eval y → A y ≤ A x
  twice : ∀ x, 𝟘 ≤ eval x → ∃ y,
    eval y = eval x*eval x+eval x*eval x+ -𝟙 ∧ A x + A x = A y

variable {A : Quad → F}

theorem Cosine.same (c : Cosine A) (x y : Quad) (h : eval x = eval y) :
    A x = A y := by
  apply TreeR.le_antisymm
  · apply c.anti
    rw [h]; exact TreeR.le_refl _
  · apply c.anti
    rw [h]; exact TreeR.le_refl _


theorem Cosine.onLeft (c : Cosine A) (x : Quad) (hlt : eval x ≤ 𝟘) : 𝟘 < A x := by
  have a1 := c.anti x (qneg x) (by rw [eval_neg]; exact TreeR.le_trans hlt (nneg hlt))
  rw [c.opposite] at a1
  rcases TreeR.lt_cotrans (A x) (TreeR.zero_lt_one (K:=QStar)) with r|r
  · exact r
  · exact TreeR.lt_of_lt_of_le (gap_pos r) a1

theorem growth (x y : F) (h : 𝟘 ≤ x) (hx : x < 𝟙) (hy : y = x*x+x*x+ -𝟙) :
    (𝟙 + -x)+(𝟙 + -x) ≤ 𝟙 + -y := by
  have hh := TreeR.mul_le_mul_of_nonneg_left h (TreeR.le_of_lt hx)
  rw [mul_one] at hh
  have v := flip (TreeR.add_le_add hh hh)
  rw [hy,neg_add,neg_neg,add_comm (-(x*x+x*x)) 𝟙,
      ← add_assoc 𝟙 𝟙,add_add_add_comm,← neg_add]
  exact TreeR.add_le_add_left _ v

theorem Cosine.escape (c : Cosine A) (n : TreeN) (x : Quad)
    (hx : eval x < 𝟙) (hn : 𝟙 ≤ num (s n)*(𝟙 + -eval x)) : 𝟘 < A x := by
  induction n generalizing x with
  | nil =>
    change 𝟙 ≤ num u*(𝟙 + -eval x) at hn
    rw [TreeR.natR_one,one_mul] at hn
    apply c.onLeft
    have t := TreeR.add_le_add_right (eval x) hn
    rw [restore,add_comm] at t
    exact remove_r (z:=𝟙) (by rwa [zero_add])
  | cons a n ih =>
    cases a
    cases decideNonneg x with
    | isFalse h => exact c.onLeft x (TreeR.le_of_not_lt (fun r => h (TreeR.le_of_lt r)))
    | isTrue h =>
      obtain ⟨y,hy,hy'⟩ := c.twice x h
      let g := 𝟙 + -eval x
      have hp : 𝟘 < g := gap_pos hx
      have grow := growth _ _ h hx hy
      have ht := TreeR.lt_of_lt_of_le (TreeR.lt_trans hp (above hp)) grow
      have hxy := TreeR.add_lt_add_right (eval y) ht
      rw [zero_add,restore] at hxy
      have hsucc : 𝟘 < A y := by
        apply ih _ hxy
        have vn := TreeR.add_le_add_right g (num_times_nonneg n hp)
        rw [zero_add] at vn
        change 𝟙 ≤ num (s (s n))*g at hn
        rw [next_num (s n),right_distrib,one_mul] at hn
        apply TreeR.le_trans hn
        apply TreeR.le_trans _ (TreeR.mul_le_mul_of_nonneg_left (num_nonneg (s n)) grow)
        rw [left_distrib (num (s n)) (𝟙 + -eval x) (𝟙 + -eval x)]
        apply TreeR.add_le_add_left
        change g ≤ num (s n)*g
        rwa [next_num,right_distrib,one_mul]
      rw [← hy'] at hsucc
      rcases TreeR.lt_cotrans (A x) hsucc with r|r
      · exact r
      · exact rem_lt (z:=A x) (by rwa [zero_add])

theorem Cosine.pos (c : Cosine A) (x : Quad) (hx : eval x < 𝟙) : 𝟘 < A x := by
  obtain ⟨m,hm⟩ := absorb (gap_pos hx) 𝟙
  exact c.escape m x hx (hm (s m) (TreeN.le_succ m))

theorem Cosine.lt (c : Cosine A) (x : Quad) (hx : -(𝟙:F) < eval x) : A x < 𝟙 := by
  have t := c.pos (qneg x) (by
    rw [eval_neg]
    have w := TreeR.add_lt_add_right (𝟙+ -eval x) hx
    rw [← add_assoc,neg_add_cancel,zero_add,add_left_comm,add_neg_cancel,add_zero] at w
    exact w)
  rw [c.opposite] at t
  have b := TreeR.add_lt_add_right (A x) t
  rwa [zero_add,restore] at b

end CNNA.PaperELag
