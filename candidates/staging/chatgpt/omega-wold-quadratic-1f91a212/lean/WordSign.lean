import Sector
import PolarRows

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
namespace CNNA.WordPolar

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "E" => OmegaOrientedEdge o
local notation "r" => ffHistoryRawEntry
local notation "lo" => ffHistoryRawEntry (TreeN.succ TreeN.one) TreeN.one
local notation "hi" => ffHistoryRawEntry TreeN.one TreeN.zero

theorem height_selection (e : E) (j m n : TreeN) (y : TreeZ)
        (h₁ : y + TreeZ.ofN m = omegaHeight o (next e j).1)
        (h₂ : y + TreeZ.ofN n = omegaHeight o e.1) : m = s n := by
    change y + TreeZ.ofN m = omegaHeight o (omegaStep o e.1 e.2) at h₁
    rw [omegaHeight_step,← h₂,TreeZ.add_assoc'] at h₁
    apply TreeZ.ofN_injective
    rw [← TreeN.add_one,TreeZ.ofN_add]
    exact CRing.add_left_cancel h₁

theorem disc_surjective (d : R) : disc (𝟙:R) 𝟘 (-(half*(half*d))) = d := by
    have hh (x : R) : half*x + half*x = x := by
        rw [← right_distrib, show half + half = 𝟙 from r87C_half_add,one_mul]
    rw [disc,zero_mul,zero_add,← neg_add,hh,mul_neg,neg_neg,right_distrib,one_mul,hh]

theorem sign_reduction (h : ∀ c : R, 𝟘 ≤ disc (𝟙:R) 𝟘 c ∨ disc (𝟙:R) 𝟘 c ≤ 𝟘) (d : R) :
        𝟘 ≤ d ∨ d ≤ 𝟘 := by
    have hs := h (-(half*(half*d)))
    rw [disc_surjective] at hs
    exact hs

theorem adjacent_bounds (n : TreeN) : lo ≤ r (s n) n ∧ r (s n) n ≤ hi := by
    have hi' : hi = 𝟙 + inv (natCast (s (s (s o)))) := ff_history_raw_first
    have lo' : lo = 𝟙 + -inv (natCast (s (s (s (s (s o)))))) := ff_history_raw_second
    rw [hi',lo',adjacent]
    let t := s (s (s (n+n)))
    have hp (k : TreeN) : (𝟘:QStar) < natCast (s k) := TOField.natCast_pos (TreeN.zero_lt_succ k)
    have h₀ (k : TreeN) : (𝟘:QStar) ≤ inv (natCast (s k)) :=
        TOField.le_of_lt (TOField.inv_pos (hp k))
    have h₁ (k : TreeN) : -inv (natCast (s k) : QStar) ≤ 𝟘 := by
        have h := TOField.neg_le_neg (h₀ k)
        rw [neg_zero] at h
        exact h
    have hg : TreeN.PathLE (s (s (s o))) t := TreeN.le_add (s (s (s o))) (n+n)
    split
    · rename_i hodd
      have hh : TreeN.PathLE (s (s (s (s (s o))))) t := by
          unfold t
          cases n with
          | nil => cases hodd
          | cons i n =>
              cases i
              change TreeN.PathLE _ (s (s (s (s n + s n))))
              rw [TreeN.succ_add,TreeN.add_succ]
              exact TreeN.le_add (s (s (s (s (s o))))) (n+n)
      exact ⟨TOField.add_le_add_left _ (TOField.neg_le_neg
              (TOField.inv_le_inv (hp _) (TOField.natCast_le hh))),
          TOField.add_le_add_left _ (TOField.le_trans (h₁ _) (h₀ _))⟩
    · exact ⟨TOField.add_le_add_left _ (TOField.le_trans (h₁ _) (h₀ _)),
          TOField.add_le_add_left _ (TOField.inv_le_inv (hp _) (TOField.natCast_le hg))⟩

def ancestor (e : E) : TreeN → E
    | [] => e
    | _::n => previous (ancestor e n)

def tailMass (w : TreeN → R) (e : E) : TreeN → R
    | [] => 𝟙
    | _::n => tailMass w e n * (w (ancestor e n).2 * w (ancestor e n).2)

def gap (w : TreeN → R) (e : E) (n : TreeN) := tailMass w e n + -tailMass w e (s n)

def edgePrefix (w : TreeN → R) (e : E) : TreeN → R
    | [] => 𝟘
    | _::n => edgePrefix w e n + ofQ (r (s n) n) * gap w e n

theorem mass_child (w : TreeN → R) (e : E) (j n : TreeN) :
        ancestor (next e j) (s n) = ancestor e n ∧
        tailMass w (next e j) (s n) = (w j * w j) * tailMass w e n := by
    induction n with
    | nil =>
        change previous (next e j) = e ∧ 𝟙 * (w j*w j) = (w j*w j)*𝟙
        rw [recover_parent,one_mul,mul_one]
        exact ⟨rfl,rfl⟩
    | cons i n ih =>
        cases i
        change previous (ancestor (next e j) (s n)) = previous (ancestor e n) ∧
            tailMass w (next e j) (s n) *
            (w (ancestor (next e j) (s n)).2 * w (ancestor (next e j) (s n)).2) =
            (w j*w j)*(tailMass w e n * (w (ancestor e n).2 * w (ancestor e n).2))
        rw [ih.1,ih.2,mul_assoc]
        exact ⟨rfl,rfl⟩

theorem mass_nonneg (w : TreeN → R) (e : E) (n : TreeN) : 𝟘 ≤ tailMass w e n := by
    induction n with
    | nil =>
        change (𝟘:R) ≤ 𝟙
        have h := omegaReal_square_nonneg 𝟙
        rw [one_mul] at h
        exact h
    | cons i n ih =>
        have h := TreeR.mul_le_mul_of_nonneg_left ih (omegaReal_square_nonneg (w (ancestor e n).2))
        rw [mul_zero] at h
        exact h

theorem gap_nonneg (w : TreeN → R) (hw : ∀ j, w j*w j ≤ 𝟙) (e : E) (n : TreeN) :
        𝟘 ≤ gap w e n := by
    have h := TreeR.mul_le_mul_of_nonneg_left (mass_nonneg w e n) (hw (ancestor e n).2)
    rw [mul_one] at h
    have h' := TreeR.add_le_add_right (-tailMass w e (s n)) h
    change tailMass w e (s n) + -tailMass w e (s n) ≤ gap w e n at h'
    rw [add_neg_cancel] at h'
    exact h'

theorem prefix_bounds (w : TreeN → R) (hw : ∀ j, w j*w j ≤ 𝟙) (e : E) (N : TreeN) :
        ofQ lo * (𝟙 + -tailMass w e N) ≤ edgePrefix w e N ∧
        edgePrefix w e N ≤ ofQ hi * (𝟙 + -tailMass w e N) := by
    induction N with
    | nil =>
        change ofQ lo * ((𝟙:R) + -𝟙) ≤ 𝟘 ∧ (𝟘:R) ≤ ofQ hi * (𝟙 + -𝟙)
        rw [add_neg_cancel,mul_zero,mul_zero]
        exact ⟨TreeR.le_refl _,TreeR.le_refl _⟩
    | cons i n ih =>
        cases i
        have h (x : R) : x * (𝟙 + -tailMass w e (s n)) =
                x * (𝟙 + -tailMass w e n) + x * gap w e n := by
            rw [← left_distrib,gap,add_assoc,← add_assoc (-tailMass w e n),neg_add_cancel,zero_add]
        have hl := TreeR.mul_le_mul_of_nonneg_left (gap_nonneg w hw e n)
            (TreeR.ofQ_le_ofQ (adjacent_bounds n).1)
        have hu := TreeR.mul_le_mul_of_nonneg_left (gap_nonneg w hw e n)
            (TreeR.ofQ_le_ofQ (adjacent_bounds n).2)
        rw [mul_comm,mul_comm (gap w e n)] at hl hu
        change ofQ lo * (𝟙 + -tailMass w e (s n)) ≤ edgePrefix w e (s n) ∧
            edgePrefix w e (s n) ≤ ofQ hi * (𝟙 + -tailMass w e (s n))
        rw [h,h (ofQ hi)]
        exact ⟨TreeR.add_le_add ih.1 hl,TreeR.add_le_add ih.2 hu⟩

theorem limit_bounds (w : TreeN → R) (hw : ∀ j, w j*w j ≤ 𝟙) (e : E) (a : R)
        (ht : TreeR.ConvergesTo (tailMass w e) 𝟘)
        (ha : TreeR.ConvergesTo (edgePrefix w e) a) :
        ofQ lo ≤ a ∧ a ≤ ofQ hi := by
    have hc (x : R) : TreeR.ConvergesTo (fun n => x * (𝟙 + -tailMass w e n)) x := by
        have h := TreeR.converges_mul (omegaRealConverges_constant x)
            (TreeR.converges_add (omegaRealConverges_constant 𝟙) (TreeR.converges_neg ht))
        rw [neg_zero,add_zero,mul_one] at h
        exact h
    exact ⟨omegaConverges_le_of_pointwise _ _ _ _ (hc _) ha (fun n => (prefix_bounds w hw e n).1),
        omegaConverges_le_of_pointwise _ _ _ _ ha (hc _) (fun n => (prefix_bounds w hw e n).2)⟩

theorem limit_sign (w : TreeN → R) (hw : ∀ j, w j*w j ≤ 𝟙) (e : E) (j : TreeN)
        (a c : R) (hc : 𝟘 < c) (hj : 𝟘 < w j)
        (ht : TreeR.ConvergesTo (tailMass w e) 𝟘)
        (ha : TreeR.ConvergesTo (edgePrefix w e) a) :
        𝟘 < c * (w j * a) := by
    have h := TreeR.ofQ_lt_ofQ (adjacent_pos TreeN.one)
    rw [TreeR.ofQ_zero] at h
    exact TreeR.mul_pos hc (TreeR.mul_pos hj
        (TreeR.lt_of_lt_of_le h (limit_bounds w hw e a ht ha).1))

end CNNA.WordPolar
