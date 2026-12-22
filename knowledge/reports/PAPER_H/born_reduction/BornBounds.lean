import BornQuantile

open CSR CRing TField TOField TreeR LocalStar.Rootless CNNA.BornSparse CNNA.BornQuantile
namespace CNNA.BornBounds

local notation "F" => TreeR QStar
local notation "A" => TreeN → TreeR QStar
local notation "N" => (TreeR.natR : TreeN → F)
local notation "E" => (fun k => (ofQ (eps k) : F))
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local infix:50 " ≤ₚ " => TreeN.PathLE
local infix:50 " <ₚ " => TreeN.PathLT

theorem cast_nn (k : TreeN) : 𝟘 ≤ N k := ofQ_le_ofQ (TOField.natCast_nonneg k)
theorem cast_pos {k : TreeN} (hk : o <ₚ k) : 𝟘 < N k := ofQ_lt_ofQ (TOField.natCast_pos hk)

theorem divide {k : TreeN} (hk : o <ₚ k) {x y : F} (h : N k*x ≤ N k*y) : x ≤ y :=
    TreeR.le_of_not_lt (fun lt => TreeR.not_lt_of_le h (TreeR.mul_lt_mul_of_pos_left (cast_pos hk) lt))

theorem halve {x y : F} (h : x+x ≤ y+y) : x ≤ y := by
    apply TreeR.le_of_not_lt
    intro ht
    have hh := TreeR.lt_of_lt_of_le (TreeR.add_lt_add_right y ht)
        (TreeR.add_le_add_left x (TreeR.le_of_lt ht))
    exact TreeR.not_lt_of_le h hh

theorem inner {x y : F} (k : TreeN)
        (h : x + N k*(x+x) ≤ y + N k*(y+y)) : x ≤ y := by
    apply TreeR.le_of_not_lt
    intro ht
    have hs := TreeR.le_of_lt ht
    have hh := TreeR.lt_of_lt_of_le (TreeR.add_lt_add_right (N k*(y+y)) ht)
        (TreeR.add_le_add_left x (TreeR.mul_le_mul_of_nonneg_left (cast_nn k)
            (TreeR.add_le_add hs hs)))
    exact TreeR.not_lt_of_le h hh

theorem radius_eq {k : TreeN} (hk : o <ₚ k) :
        N k * (radius k + radius k) = 𝟙 := by
    rw [radius,natR,← ofQ_add,← right_distrib,half_sum,one_mul,← ofQ_mul,
        mul_inv_cancel' (natCast_ne_zero_of_pos hk),ofQ_one]

theorem radius_one : radius TreeN.one = ofQ ffDRPResidueHalf := by
    rw [radius,natCast_one,inv_one,mul_one]

theorem charge {r d e : F} (hr : r ≤ e+e) : r+(d+d) ≤ (d+e)+(d+e) := by
    rw [add_add_add_comm d e d e,add_comm (d+d)]
    exact TreeR.add_le_add_right _ hr

theorem lower_full {p q : A} {d r e : F} {k : TreeN} (hk : o <ₚ k)
        (h : Within p q d) (hp : Tail p o r) (hs : Sparse q k)
        (hd : 𝟘 ≤ d) (hr : 𝟘 ≤ r) (he : r ≤ e+e) : radius k ≤ d+e := by
    apply halve
    apply divide hk
    rw [radius_eq hk]
    exact TreeR.le_trans (all_late h hp hs hd hr) (TreeR.mul_le_mul_of_nonneg_left
        (cast_nn k) (charge he))

def Admissible (k : TreeN) (a t : F) : Prop :=
    N (s k)*(t+t) ≤ 𝟙 ∧ a+t + N k*(t+t) ≤ 𝟙

theorem lower_front {p q : A} {d r a t e : F} {b k : TreeN}
        (h : Within p q d) (hp : Tail p b r) (hs : Sparse q (s k))
        (hd : 𝟘 ≤ d) (hr : 𝟘 ≤ r) (he : r ≤ e+e) (ha : p b ≤ a+e)
        (ht : Admissible k a t) : t ≤ d+e := by
    rcases lower h hp hs hd hr with h0|h1
    · exact halve (divide (TreeN.zero_lt_succ k) (TreeR.le_trans
        (TreeR.le_trans ht.1 h0) (TreeR.mul_le_mul_of_nonneg_left (cast_nn _) (charge he))))
    have hh := TreeR.le_trans (TreeR.le_trans ht.2 h1)
        (TreeR.add_le_add (TreeR.add_le_add_right d ha)
            (TreeR.mul_le_mul_of_nonneg_left (cast_nn k) (charge he)))
    rw [add_assoc a e,add_comm e d,add_assoc a t,add_assoc a (d+e),add_comm a,
        add_comm a] at hh
    exact inner k (drop_right hh)

theorem finite_to_limit (p q : TreeN → TreeN → F) (b : TreeN → TreeN)
        (d r : A) (a : F) (k : TreeN) (hs : ∀ i, Sparse (q i) (s k))
        (hd : ∀ i, 𝟘 ≤ d i) (hr : ∀ i, 𝟘 ≤ r i)
        (hw : ∀ i, Within (p i) (q i) (d i)) (hp : ∀ i, Tail (p i) (b i) (r i))
        (h0 : ConvergesTo r 𝟘) (ha : ConvergesTo (fun i => p i (b i)) a) :
        ∀ j, ∃ m : TreeN, ∀ i, m ≤ₚ i → ∀ t, Admissible k a t → t ≤ d i + E j := by
    intro j
    obtain ⟨m,hm⟩ := h0 j
    obtain ⟨n,hn⟩ := ha j
    refine ⟨TreeN.maxN m n,fun i hi t ht => ?_⟩
    have h1 := (hm i (TreeN.le_trans (TreeN.le_maxN_left _ _) hi)).1
    rw [zero_add] at h1
    have h2 := (hn i (TreeN.le_trans (TreeN.le_maxN_right _ _) hi)).1
    have h3 := TreeR.add_le_add_left (E j) (ofQ_le_ofQ (eps_nonneg (K := QStar) j))
    rw [ofQ_zero,add_zero] at h3
    exact lower_front (hw i) (hp i) (hs i) (hd i) (hr i) (TreeR.le_trans h1 h3) h2 ht

end CNNA.BornBounds
