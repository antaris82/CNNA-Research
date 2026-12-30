import PolarRows

open CSR CRing TField TOField LocalStar LocalStar.Rootless
namespace CNNA.WordPolar

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "r" => ffHistoryRawEntry
local notation "Q" => QStar
local notation "a" => (fun i => (natCast i : QStar))
local notation "p" => ffHistoryLabelOdd

theorem inc_positive {x y : Q} (h : x < y) : 𝟘 < y + -x := by
    have hu := add_lt_add_right (-x) h
    rw [add_neg_cancel] at hu
    exact hu

theorem inc_nonnegative {x y : Q} (h : x ≤ y) : 𝟘 ≤ y + -x := by
    have hu := add_le_add_right (-x) h
    rw [add_neg_cancel] at hu
    exact hu

theorem dec_nonpositive {x y : Q} (h : x ≤ y) : x + -y ≤ 𝟘 := by
    have hu := add_le_add_right (-y) h
    rw [add_neg_cancel] at hu
    exact hu

theorem two_add_nonnegative {x y : Q} (hx : 𝟘 ≤ x) (hy : 𝟘 ≤ y) : 𝟘 ≤ x+y := by
    have h := add_le_add hx hy
    rw [zero_add] at h
    exact h

theorem positive_aug {x d : Q} (hx : 𝟘 < x) (hd : 𝟘 ≤ d) : 𝟘 < x+d :=
    lt_of_lt_of_le hx (le_add_of_nonneg_right hd)

theorem inv_drop {x d : Q} (hx : 𝟘 < x) (hd : 𝟘 ≤ d) :
        inv x + -inv (x+d) = d * (inv x * inv (x+d)) := by
    have nx := Ne.symm (ne_of_lt hx)
    have nd := Ne.symm (ne_of_lt (positive_aug hx hd))
    have h : (x+d)*inv (x+d) = 𝟙 := mul_inv_cancel' nd
    calc
        _ = inv x * ((x+d)*inv (x+d)) + -inv (x+d) := by rw [h,mul_one]
        _ = _ := by
            rw [← mul_assoc,left_distrib,mul_comm (inv x) x,mul_inv_cancel' nx,
                right_distrib,one_mul,add_comm (inv (x+d)),add_assoc,
                add_neg_cancel,add_zero,mul_comm (inv x) d,mul_assoc]

theorem inv_centred {x y d : Q} (hx : 𝟘 < x) (hxy : x ≤ y) (hd : 𝟘 ≤ d) :
        inv (x+d) + inv y ≤ inv x + inv (y+d) := by
    have hy := lt_of_lt_of_le hx hxy
    have h := mul_le_mul_of_nonneg_left hd
        (mul_le_mul (le_of_lt (inv_pos hy)) (inv_le_inv hx hxy)
            (le_of_lt (inv_pos (positive_aug hy hd)))
            (inv_le_inv (positive_aug hx hd) (add_le_add_right d hxy)))
    rw [← inv_drop hy hd,← inv_drop hx hd] at h
    have hh := add_le_add_right (inv (y+d) + inv (x+d)) h
    rw [add_assoc,← add_assoc (-inv (y+d)),neg_add_cancel,zero_add,
        add_assoc (inv x),add_comm (inv (y+d)),← add_assoc (-inv (x+d)),
        neg_add_cancel,zero_add,add_comm (inv y)] at hh
    exact hh

def width (m n : TreeN) : Q := a (s (s (m+n)))

theorem width_bound (m n : TreeN) : a m + -a n ≤ width m n := by
    have hn := neg_le_neg (natCast_nonneg (K := QStar) n)
    rw [neg_zero] at hn
    have h := add_le_add_left (a m) hn
    rw [add_zero] at h
    exact le_trans h (natCast_le (TreeN.le_trans (TreeN.le_add m n)
        (TreeN.le_trans (TreeN.le_succ _) (TreeN.le_succ _))))

theorem raw_nonneg (m n : TreeN) (h : TreeN.PathLE n m) : 𝟘 ≤ r m n := by
    rcases TreeN.lt_or_eq_or_gt n m with hn | he | bad
    · have hp := inc_positive (natCast_lt (K := QStar) hn)
      have hd := width_bound m n
      unfold ffHistoryRawEntry
      split
      · exact le_refl _
      split
      · exact inc_nonnegative (inv_le_inv hp hd)
      · exact two_add_nonnegative (le_of_lt (inv_pos hp)) (le_of_lt (inv_pos (lt_of_lt_of_le hp hd)))
    · rw [he,ff_history_raw_diagonal]
      exact le_refl _
    · exact False.elim (TreeN.not_lt_of_le h bad)

theorem raw_step (m n : TreeN) (h : TreeN.PathLE (s (s n)) m) :
        r m n ≤ r m (s (s n)) := by
    have hp : p (s (s n)) = p n := Bool.not_not _
    rcases TreeN.lt_or_eq_or_gt (s (s n)) m with hn | he | bad
    · let d := (𝟙:Q) + 𝟙
      have hd : 𝟘 ≤ d := two_add_nonnegative zero_le_one zero_le_one
      let x := a m + -a (s (s n))
      let y := width m n
      have hx : 𝟘 < x := inc_positive (natCast_lt hn)
      have hh : a m + -a n = x + d := by
          change a m + -a n = a m + -(𝟙+(𝟙+a n)) + (𝟙+𝟙)
          rw [← add_assoc (𝟙:Q),neg_add,add_assoc,add_comm (-(𝟙+𝟙)),
              add_assoc (-a n),neg_add_cancel,add_zero]
      have hxy : x ≤ y := le_trans (le_add_of_nonneg_right hd)
          (by rw [← hh]; exact width_bound m n)
      have hw : width m (s (s n)) = y + d := by
          unfold width
          rw [TreeN.add_succ,TreeN.add_succ]
          change (𝟙:Q) + (𝟙 + y) = y + (𝟙+𝟙)
          rw [← add_assoc,add_comm]
      unfold ffHistoryRawEntry
      rw [hp,hh]
      change (if p m = p n then (𝟘:Q) else
          inv (x+d) + (if p n then -inv y else inv y)) ≤
          if p m = p n then 𝟘 else inv x + (if p n then -inv (width m (s (s n)))
            else inv (width m (s (s n))))
      rw [hw]
      split
      · exact le_refl _
      split
      · exact add_le_add (inv_le_inv hx (le_add_of_nonneg_right hd))
            (neg_le_neg (inv_le_inv (lt_of_lt_of_le hx hxy) (le_add_of_nonneg_right hd)))
      · exact inv_centred hx hxy hd
    · rw [← he,ff_history_raw_diagonal]
      unfold ffHistoryRawEntry
      rw [hp,ite_eq_left rfl]
      exact le_refl _
    · exact False.elim (TreeN.not_lt_of_le h bad)

theorem lower_sign (m n : TreeN) (h : TreeN.PathLT n m) : energyEntry m n ≤ 𝟘 := by
    cases n with
    | nil =>
        exact dec_nonpositive (raw_nonneg m (s o) (TreeN.succ_le_of_lt h))
    | cons i n =>
        cases i
        exact dec_nonpositive (raw_step m n (TreeN.succ_le_of_lt h))

theorem off_diagonal (m n : TreeN) (hne : m ≠ n) : energyEntry m n ≤ 𝟘 := by
    rcases TreeN.lt_or_eq_or_gt m n with hl | he | hr
    · rw [energy_symmetric]
      exact lower_sign _ _ hl
    · exact False.elim (hne he)
    · exact lower_sign _ _ hr

theorem row_nonneg (m N : TreeN) (hm : TreeN.PathLT m N) : 𝟘 ≤ rowSum m N := by
    rw [row_telescope]
    apply two_add_nonnegative
    · apply two_add_nonnegative (raw_nonneg _ _ (TreeN.zero_le _))
      cases N with
      | nil => exact False.elim (TreeN.not_lt_zero _ hm)
      | cons i N =>
          cases i
          change 𝟘 ≤ -r m N
          rw [← skew]
          exact raw_nonneg N m (TreeN.le_of_lt_succ hm)
    · rw [← skew]
      exact raw_nonneg _ _ (TreeN.le_of_lt hm)

end CNNA.WordPolar
