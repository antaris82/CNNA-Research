import Rootless_Global.G587ConstructiveSqrtSeven

open CSR CRing TField TOField ListOps TreeR
open TreeN (PathLE PathLT succ)

namespace LocalStar
namespace Rootless

def r172RootMid (x y : QStar) : QStar := x + omegaHalfQ*(y + -x)

theorem r172RootMid_left (x y : QStar) : r172RootMid x y + -x = omegaHalfQ*(y + -x) := by
  unfold r172RootMid
  rw [add_right_comm x _ (-x),add_neg_cancel,zero_add]

theorem r172RootMid_right (x y : QStar) : y + -r172RootMid x y = omegaHalfQ*(y + -x) := by
  have h : r172RootMid x y + omegaHalfQ*(y + -x) = y := by
    unfold r172RootMid
    rw [add_assoc,omegaHalfQ_add,add_comm x (y + -x),add_assoc,neg_add_cancel,add_zero]
  have he := congrArg (fun w => w + -r172RootMid x y) h
  rw [add_right_comm (r172RootMid x y) _ (-(r172RootMid x y)),add_neg_cancel,zero_add] at he
  exact he.symm

def r172RootBracketStep (r : QStar) (P : QStar × QStar) : QStar × QStar :=
  let w := r172RootMid P.1 P.2
  if w*w ≤ r then (w,P.2) else (P.1,w)

def r172RootBracketInv (r : QStar) (n : TreeN) (P : QStar × QStar) : Prop :=
  r ≤ P.1 ∧ P.1 ≤ P.2 ∧ P.2 ≤ 𝟙 ∧ P.1*P.1 ≤ r ∧ r ≤ P.2*P.2 ∧ P.2 + -P.1 ≤ eps n

theorem r172RootBracketStep_spec (r : QStar) (n : TreeN) (P : QStar × QStar)
    (h : r172RootBracketInv r n P) :
    r172RootBracketInv r (succ n) (r172RootBracketStep r P) ∧
    P.1 ≤ (r172RootBracketStep r P).1 ∧ (r172RootBracketStep r P).2 ≤ P.2 := by
  obtain ⟨hlo,hle,hhi,hsl,hsh,hw⟩ := h
  have hd : (𝟘 : QStar) ≤ P.2 + -P.1 := TOField.zero_le_of_nonneg hle
  have hhalf := mul_nonneg omegaHalfQ_nonneg hd
  have hx : P.1 ≤ r172RootMid P.1 P.2 := by
    change TOField.Nonneg (r172RootMid P.1 P.2 + -P.1)
    rw [r172RootMid_left]
    exact TOField.nonneg_of_zero_le hhalf
  have hy : r172RootMid P.1 P.2 ≤ P.2 := by
    change TOField.Nonneg (P.2 + -r172RootMid P.1 P.2)
    rw [r172RootMid_right]
    exact TOField.nonneg_of_zero_le hhalf
  have hwidth : omegaHalfQ*(P.2 + -P.1) ≤ eps (succ n) := by
    rw [← omegaHalfQ_eps n]
    exact mul_le_mul_of_nonneg_left omegaHalfQ_nonneg hw
  unfold r172RootBracketStep
  dsimp only
  by_cases hs : r172RootMid P.1 P.2 * r172RootMid P.1 P.2 ≤ r
  · rw [ite_eq_left hs]
    exact ⟨⟨le_trans hlo hx,hy,hhi,hs,hsh,by
      change P.2 + -r172RootMid P.1 P.2 ≤ eps (succ n)
      rw [r172RootMid_right]
      exact hwidth⟩,hx,le_refl _⟩
  · rw [ite_eq_right hs]
    exact ⟨⟨hlo,hx,le_trans hy hhi,hsl,TOField.le_of_lt (show r < r172RootMid P.1 P.2 * r172RootMid P.1 P.2 from hs),by
      change r172RootMid P.1 P.2 + -P.1 ≤ eps (succ n)
      rw [r172RootMid_left]
      exact hwidth⟩,le_refl _,hy⟩

def r172RootBracket (r : QStar) : TreeN → QStar × QStar
  | [] => (r,𝟙)
  | _ :: n => r172RootBracketStep r (r172RootBracket r n)

theorem r172RootBracket_succ (r : QStar) (n : TreeN) :
    r172RootBracket r (succ n) = r172RootBracketStep r (r172RootBracket r n) := rfl

theorem r172RootBracket_inv (r : QStar) (hp : 𝟘 < r) (hr : r ≤ 𝟙) :
    ∀ n : TreeN, r172RootBracketInv r n (r172RootBracket r n)
  | [] => by
    have hr0 := le_of_lt hp
    have hsq := mul_le_mul_of_nonneg_left hr0 hr
    rw [mul_one] at hsq
    have hw := add_le_add_left (𝟙 : QStar) (neg_le_neg hr0)
    rw [neg_zero,add_zero] at hw
    change r ≤ r ∧ r ≤ 𝟙 ∧ (𝟙 : QStar) ≤ 𝟙 ∧ r*r ≤ r ∧ r ≤ 𝟙*𝟙 ∧ 𝟙 + -r ≤ eps TreeN.zero
    exact ⟨le_refl _,hr,le_refl _,hsq,by rw [one_mul]; exact hr,by rw [eps_zero]; exact hw⟩
  | _ :: n => (r172RootBracketStep_spec r n _ (r172RootBracket_inv r hp hr n)).1

theorem r172RootBracket_lo_step (r : QStar) (hp : 𝟘 < r) (hr : r ≤ 𝟙) (n : TreeN) :
    (r172RootBracket r n).1 ≤ (r172RootBracket r (succ n)).1 :=
  (r172RootBracketStep_spec r n _ (r172RootBracket_inv r hp hr n)).2.1

theorem r172RootBracket_hi_step (r : QStar) (hp : 𝟘 < r) (hr : r ≤ 𝟙) (n : TreeN) :
    (r172RootBracket r (succ n)).2 ≤ (r172RootBracket r n).2 :=
  (r172RootBracketStep_spec r n _ (r172RootBracket_inv r hp hr n)).2.2

theorem r172RootBracket_window (r : QStar) (hp : 𝟘 < r) (hr : r ≤ 𝟙) {n m : TreeN}
    (hnm : PathLE n m) :
    𝟘 ≤ (r172RootBracket r m).1 + -(r172RootBracket r n).1 ∧
    (r172RootBracket r m).1 + -(r172RootBracket r n).1 ≤ eps n := by
  obtain ⟨j,hj⟩ := TreeN.exists_of_le hnm
  rw [hj]
  have hlo := omegaQ_mono_of_step (fun i => (r172RootBracket r i).1)
    (r172RootBracket_lo_step r hp hr) n j
  have hneg := omegaQ_mono_of_step (fun i => -(r172RootBracket r i).2)
    (fun i => neg_le_neg (r172RootBracket_hi_step r hp hr i)) n j
  have hhi := neg_le_neg hneg
  rw [neg_neg,neg_neg] at hhi
  have hb := le_trans (r172RootBracket_inv r hp hr (n+j)).2.1 hhi
  exact ⟨TOField.zero_le_of_nonneg hlo,le_trans (add_le_add_right (-(r172RootBracket r n).1) hb)
    (r172RootBracket_inv r hp hr n).2.2.2.2.2⟩

theorem r172RootBracket_regular (r : QStar) (hp : 𝟘 < r) (hr : r ≤ 𝟙) :
    IsRegular (fun n => (r172RootBracket r n).1) := by
  intro m n
  cases TreeN.le_or_lt m n with
  | inl hmn =>
    obtain ⟨h0,h1⟩ := r172RootBracket_window r hp hr hmn
    rw [abs_sub_comm,abs_of_zero_le h0]
    exact le_trans h1 (le_add_of_nonneg_right (eps_nonneg n))
  | inr hnm =>
    obtain ⟨h0,h1⟩ := r172RootBracket_window r hp hr (TreeN.le_of_lt hnm)
    rw [abs_of_zero_le h0,add_comm (eps (K := QStar) m)]
    exact le_trans h1 (le_add_of_nonneg_right (eps_nonneg m))

def r172RootCSeq (r : QStar) (hp : 𝟘 < r) (hr : r ≤ 𝟙) : CSeq QStar :=
  ⟨fun n => (r172RootBracket r n).1, succ, isModulus_of_isRegular (r172RootBracket_regular r hp hr)⟩

theorem r172RootBracket_squareError (r : QStar) (hp : 𝟘 < r) (hr : r ≤ 𝟙) (n : TreeN) :
    abs ((r172RootBracket r n).1*(r172RootBracket r n).1 + -r) ≤ eps n + eps n := by
  obtain ⟨hlo,hle,hhi,hsl,hsh,hw⟩ := r172RootBracket_inv r hp hr n
  let x := (r172RootBracket r n).1
  let y := (r172RootBracket r n).2
  have hx : 𝟘 ≤ x := le_trans (le_of_lt hp) hlo
  have hy : 𝟘 ≤ y := le_trans hx hle
  have hs : 𝟘 ≤ y+x := TOField.zero_le_of_nonneg
    (TOField.nonneg_add _ _ (TOField.nonneg_of_zero_le hy) (TOField.nonneg_of_zero_le hx))
  have hd : (𝟘 : QStar) ≤ y + -x := TOField.zero_le_of_nonneg hle
  have hsum : y+x ≤ 𝟙+𝟙 := add_le_add hhi (le_trans hle hhi)
  have herr : (y+x)*(y + -x) ≤ (𝟙+𝟙)*eps n := mul_le_mul hs hsum hd hw
  rw [omegaQ_diff_squares,right_distrib] at herr
  simp only [one_mul] at herr
  change abs (x*x + -r) ≤ eps n + eps n
  have hpos : (𝟘 : QStar) ≤ r + -(x*x) := TOField.zero_le_of_nonneg hsl
  rw [abs_sub_comm,abs_of_zero_le hpos]
  exact le_trans (add_le_add_right (-(x*x)) hsh) herr

theorem r172RootUnit_square (r : QStar) (hp : 𝟘 < r) (hr : r ≤ 𝟙) :
    mkR (r172RootCSeq r hp hr)*mkR (r172RootCSeq r hp hr) = TreeR.ofQ r := by
  change mkR (mulSeq (r172RootCSeq r hp hr) (r172RootCSeq r hp hr)) = mkR (constSeq r)
  apply mkR_sound
  intro k
  refine ⟨succ k,?_⟩
  intro n hn
  change abs ((r172RootBracket r n).1*(r172RootBracket r n).1 + -r) ≤ eps k
  exact le_trans (r172RootBracket_squareError r hp hr n) (eps_add_eps_le_of_le hn hn)

theorem r172RootUnit_pos (r : QStar) (hp : 𝟘 < r) (hr : r ≤ 𝟙) :
    (𝟘 : TreeR QStar) < mkR (r172RootCSeq r hp hr) := by
  have h : TreeR.ofQ r ≤ mkR (r172RootCSeq r hp hr) := by
    apply omegaConverges_le_of_pointwise (fun _ => TreeR.ofQ r) _ _ _
      (TreeR.ofQ_seq_converges (constSeq r)) (TreeR.ofQ_seq_converges (r172RootCSeq r hp hr))
    intro n
    exact TreeR.ofQ_le_ofQ (r172RootBracket_inv r hp hr n).1
  exact TreeR.lt_of_lt_of_le (TreeR.ofQ_lt_ofQ hp) h

theorem r172PositiveQ_sqrt (r : QStar) (hp : 𝟘 < r) :
    ∃ x : TreeR QStar, 𝟘 < x ∧ x*x = TreeR.ofQ r := by
  cases TOField.le_or_lt r 𝟙 with
  | inl hr => exact ⟨mkR (r172RootCSeq r hp hr),r172RootUnit_pos r hp hr,r172RootUnit_square r hp hr⟩
  | inr hr =>
    have hi := inv_le_inv (zero_lt_one (K := QStar)) (le_of_lt hr)
    rw [inv_one] at hi
    let x := mkR (r172RootCSeq (inv r) (inv_pos hp) hi)
    have hx := r172RootUnit_pos (inv r) (inv_pos hp) hi
    have hsq := r172RootUnit_square (inv r) (inv_pos hp) hi
    change 𝟘 < x at hx
    change x*x = TreeR.ofQ (inv r) at hsq
    refine ⟨TreeR.ofQ r*x,TreeR.mul_pos (TreeR.ofQ_lt_ofQ hp) hx,?_⟩
    calc
      _ = (TreeR.ofQ r*TreeR.ofQ r)*(x*x) := by simp only [mul_comm,mul_left_comm,mul_assoc]
      _ = TreeR.ofQ ((r*r)*inv r) := by rw [hsq,← TreeR.ofQ_mul,← TreeR.ofQ_mul]
      _ = TreeR.ofQ r := by rw [mul_assoc,mul_inv_cancel' (LocalStar.ne_zero_of_pos hp),mul_one]

theorem r172PositiveQ_normalizer (u v : QStar) (hu : 𝟘 < u) (hv : 𝟘 < v) :
    ∃ k : TreeR QStar, 𝟘 < k ∧ (k*k)*TreeR.ofQ v = TreeR.ofQ u := by
  obtain ⟨k,hk,hs⟩ := r172PositiveQ_sqrt (u*inv v) (mul_pos hu (inv_pos hv))
  refine ⟨k,hk,?_⟩
  rw [hs,← TreeR.ofQ_mul,mul_assoc,inv_mul_cancel' (LocalStar.ne_zero_of_pos hv),mul_one]

end Rootless
end LocalStar
