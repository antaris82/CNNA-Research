import TriangularDescendantSummation

open CSR CRing TField TreeR ListOps LocalStar.PolyId
namespace LocalStar.Rootless.RationalRegisterLinear
open RationalRecurrenceSummation

local notation "S" => LocalStar.sumL
local notation "D" => difference

theorem difference_sum {I : Type} (q : QStar) (L : List I) (f : I → TreeN → QStar) (n : TreeN) :
    D q (fun k => S L (fun i => f i k)) n = S L (fun i => D q (f i) n) := by
  unfold difference
  rw [← sumL_mul_left,← sumL_neg,← sumL_add]

theorem annihilate_sum {I : Type} (qs : List QStar) (L : List I) (f : I → TreeN → QStar) (n : TreeN) :
    annihilate qs (fun k => S L (fun i => f i k)) n = S L (fun i => annihilate qs (f i) n) := by
  induction qs generalizing f with
  | nil => rfl
  | cons q qs ih =>
    change annihilate qs (D q (fun k => S L (fun i => f i k))) n =
      S L (fun i => annihilate qs (D q (f i)) n)
    rw [funext (difference_sum q L f),ih]

theorem sum_filter_linear {I : Type} (qs : List QStar) (L : List I) (f : I → TreeN → QStar) :
    rationalSum qs (fun k => S L (fun i => f i k)) = S L (fun i => rationalSum qs (f i)) := by
  induction qs generalizing f with
  | nil => exact (sumL_zero L).symm
  | cons q qs ih =>
    change inv (𝟙 + -q) * (rationalSum qs (D q (fun k => S L (fun i => f i k))) +
      S L (fun i => f i TreeN.zero)) = S L (fun i => inv (𝟙 + -q) *
        (rationalSum qs (D q (f i)) + f i TreeN.zero))
    rw [funext (difference_sum q L f),ih,← sumL_add,← sumL_mul_left]

private theorem diff_scale (q u : QStar) (f : TreeN → QStar) :
    D q (fun n => u*f n) = fun n => u*D q f n := by
  funext n
  unfold difference
  rw [mul_left_comm q,left_distrib,mul_neg]

theorem annihilate_scale (qs : List QStar) (u : QStar) (f : TreeN → QStar) (n : TreeN) :
    annihilate qs (fun k => u*f k) n = u*annihilate qs f n := by
  induction qs generalizing f with
  | nil => rfl
  | cons q qs ih =>
    change annihilate qs (D q (fun k => u*f k)) n = u*annihilate qs (D q f) n
    rw [diff_scale,ih]

theorem sum_filter_scale (qs : List QStar) (u : QStar) (f : TreeN → QStar) :
    rationalSum qs (fun k => u*f k) = u*rationalSum qs f := by
  induction qs generalizing f with
  | nil =>
    change 𝟘 = u*𝟘
    rw [mul_zero]
  | cons q qs ih =>
    change inv (𝟙 + -q) * (rationalSum qs (D q (fun k => u*f k)) + u*f TreeN.zero) =
      u*(inv (𝟙 + -q) * (rationalSum qs (D q f)+f TreeN.zero))
    rw [diff_scale,ih,← left_distrib,mul_left_comm]

def read {I : Type} (L : List I) (r : I → TreeN → QStar) (k : I → QStar) : TreeN → QStar :=
  fun n => S L (fun i => k i*r i n)

def Triangular {I : Type} (gain : I → QStar) (r : I → TreeN → QStar) : List I → Prop
  | [] => True
  | i::L => Triangular gain r L ∧ ∃ c : I → QStar, D (gain i) (r i) = read L r c

theorem triangular_filter {I : Type} (gain : I → QStar) (r : I → TreeN → QStar) (L : List I)
    (h : Triangular gain r L) (k : I → QStar) (n : TreeN) :
    annihilate (L.map gain) (read L r k) n = 𝟘 := by
  induction L generalizing k n with
  | nil => rfl
  | cons i L ih =>
    obtain ⟨hl,c,hc⟩ := h
    let qs := L.map gain
    let q := gain i
    have hh : annihilate (q::qs) (r i) n = 𝟘 := by
      change annihilate qs (D q (r i)) n = 𝟘
      rw [hc]
      exact ih hl c n
    have ht : annihilate (q::qs) (read L r k) n = 𝟘 := by
      change annihilate qs (D q (read L r k)) n = 𝟘
      rw [TriangularDescendantSummation.annihilate_difference]
      unfold difference
      rw [ih hl k (TreeN.succ n),ih hl k n,mul_zero,neg_zero,add_zero]
    have ha (u : TreeN → QStar) (v : TreeN → QStar) :
        annihilate (q::qs) (fun j => u j+v j) n =
          annihilate (q::qs) u n + annihilate (q::qs) v n := by
      let g : Bool → TreeN → QStar := fun b => if b then u else v
      have hg := annihilate_sum (q::qs) [true,false] g n
      simp only [sumL_cons,sumL_nil,g,ite_true,Bool.false_eq_true,ite_false,add_zero] at hg
      exact hg
    change annihilate (q::qs) (fun j => k i*r i j+read L r k j) n = 𝟘
    rw [ha,annihilate_scale,hh,ht,mul_zero,add_zero]

end LocalStar.Rootless.RationalRegisterLinear
