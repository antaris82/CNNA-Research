import BornSparse
import Phase3_0206.GenesisDRPResidualCoupling

open CSR CRing TField TOField TreeR LocalStar.Rootless CNNA.BornSparse
namespace CNNA.BornQuantile

local notation "F" => TreeR QStar
local notation "Q" => QStar
local notation "J" => (TreeR.ofQ : Q → F)
local notation "A" => TreeN → QStar
local notation "cn" => (natCast : TreeN → Q)
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "H" => ffDRPResidueHalf
local infix:50 " ≤ₚ " => TreeN.PathLE
local infix:50 " <ₚ " => TreeN.PathLT

def rank (k : TreeN) (x : Q) : TreeN := (ffDRPUnitCount (cn k*x+H)).1
def value (k : TreeN) (x : Q) : Q := cn (rank k x) * inv (cn k)
def radius (k : TreeN) : F := J (H * inv (cn k))
def rounds (k : TreeN) (p : A) (n : TreeN) : F := J (value k (p n))
def mark (k : TreeN) (p : A) (n : TreeN) : Bool :=
    if rank k (p n) = rank k (p (s n)) then false else true

theorem half_sum : H + H = 𝟙 := (eps_succ_add (K := Q) o).trans eps_zero
theorem half_pos : 𝟘 < H := eps_pos _
theorem half_small : H < 𝟙 := by
    have hh := TOField.lt_add_of_pos_right (x := H) half_pos
    rw [half_sum] at hh
    exact hh

theorem bracket (k : TreeN) {x : Q} (hx : 𝟘 ≤ x) :
        cn (rank k x) ≤ cn k*x + H ∧ cn k*x + H < cn (rank k x)+𝟙 := by
    have h := TOField.add_le_add (TOField.mul_nonneg (TOField.natCast_nonneg k) hx)
        (TOField.le_of_lt half_pos)
    rw [zero_add] at h
    obtain ⟨hb,h0,h1⟩ := ff_drp_unit_count_spec _ h
    change cn (rank k x) + (ffDRPUnitCount (cn k*x+H)).2 = _ at hb
    rw [← hb]
    exact ⟨TOField.le_add_of_nonneg_right h0,TOField.add_lt_add_left _ h1⟩

theorem reached (k i : TreeN) {x : Q} (hx : 𝟘 ≤ x) :
        i ≤ₚ rank k x ↔ cn i ≤ cn k*x + H := by
    obtain ⟨h0,h1⟩ := bracket k hx
    constructor
    · exact fun hi => TOField.le_trans (TOField.natCast_le hi) h0
    intro hi
    apply TreeN.le_of_not_lt
    intro hh
    have he := TOField.natCast_le (K := Q) (TreeN.succ_le_of_lt hh)
    change 𝟙 + cn (rank k x) ≤ cn i at he
    rw [add_comm] at he
    exact h1 (TOField.le_trans he hi)

theorem monotone (k : TreeN) {x y : Q} (hx : 𝟘 ≤ x) (h : x ≤ y) :
        rank k x ≤ₚ rank k y :=
    (reached k _ (TOField.le_trans hx h)).mpr
        (TOField.le_trans (bracket k hx).1 (TOField.add_le_add_right _
            (TOField.mul_le_mul_of_nonneg_left (TOField.natCast_nonneg k) h)))

theorem rank_zero (k : TreeN) : rank k 𝟘 = o := by
    unfold rank
    rw [mul_zero,zero_add,ff_drp_unit_count_calibrate H (TOField.le_of_lt half_pos)
        o H (TOField.le_of_lt half_pos) half_small (zero_add H)]

theorem rank_one (k : TreeN) : rank k 𝟙 = k := by
    unfold rank
    have hn := TOField.add_le_add (TOField.natCast_nonneg (K := Q) k) (TOField.le_of_lt half_pos)
    rw [zero_add] at hn
    rw [mul_one,ff_drp_unit_count_calibrate _ hn k H (TOField.le_of_lt half_pos) half_small rfl]

theorem rank_le (k : TreeN) {x : Q} (hx : 𝟘 ≤ x) (hx1 : x ≤ 𝟙) :
        rank k x ≤ₚ k := by
    have h := monotone k hx hx1
    rw [rank_one] at h
    exact h

theorem pointwise (k : TreeN) (hk : o <ₚ k) {x : Q} (hx : 𝟘 ≤ x) :
        x ≤ value k x + H * inv (cn k) ∧ value k x ≤ x + H * inv (cn k) := by
    have hp := TOField.natCast_pos (K := Q) hk
    have hi := TOField.le_of_lt (TOField.inv_pos hp)
    have hn : cn k ≠ 𝟘 := Ne.symm (TOField.ne_of_lt hp)
    obtain ⟨h0,h1⟩ := bracket k hx
    have hy := TOField.le_of_lt h1
    rw [← half_sum,← add_assoc] at hy
    have hc := TOField.mul_le_mul_of_nonneg_right hi (TOField.le_of_add_le_add_right hy)
    have hd := TOField.mul_le_mul_of_nonneg_right hi h0
    rw [right_distrib,mul_comm (cn k) x,mul_assoc,mul_inv_cancel' hn,mul_one] at hc hd
    exact ⟨hc,hd⟩

theorem support (k : TreeN) (p : A) (hn : ∀ n, 𝟘 ≤ p n) (hm : ∀ n, p n ≤ p (s n))
        (n : TreeN) : hits (mark k p) n ≤ₚ rank k (p n) := by
    induction n with
    | nil => exact TreeN.zero_le _
    | cons u n ih =>
        cases u
        change hits (mark k p) (s n) ≤ₚ rank k (p (s n))
        rw [step_hits,mark]
        have hl := monotone k (hn n) (hm n)
        rcases TreeN.eq_or_lt_of_le hl with h|h
        · rw [ite_eq_left h]
          exact TreeN.le_trans ih hl
        · rw [ite_eq_right (TreeN.ne_of_lt h)]
          exact TreeN.succ_le_of_lt (TreeN.lt_of_le_of_lt ih h)

theorem terminal (k : TreeN) (hk : o <ₚ k) (p : A) (hn : ∀ n, 𝟘 ≤ p n) (hl : ∀ n, p n ≤ 𝟙)
        (hc : ConvergesTo (fun n => J (p n)) 𝟙) :
        ∃ j, ∀ n, j ≤ₚ n → rounds k p n = 𝟙 := by
    have hp := TOField.natCast_pos (K := Q) hk
    have he : cn k ≠ 𝟘 := Ne.symm (TOField.ne_of_lt hp)
    obtain ⟨t,ht⟩ := TOField.exists_eps_lt (TOField.mul_pos half_pos (TOField.inv_pos hp))
    obtain ⟨j,hj⟩ := hc t
    refine ⟨j,fun n h => ?_⟩
    have hh := (hj n h).2
    change 𝟙 ≤ J (p n) + J (eps t) at hh
    rw [← ofQ_add,← ofQ_one] at hh
    have hq := TOField.mul_le_mul_of_nonneg_left (TOField.le_of_lt hp)
        (TOField.le_trans (TreeR.le_of_ofQ_le hh) (TOField.add_le_add_left _ (TOField.le_of_lt ht)))
    rw [mul_one,left_distrib,mul_comm H,← mul_assoc,mul_inv_cancel' he,one_mul] at hq
    have h1 := TreeN.le_antisymm (rank_le k (hn n) (hl n)) ((reached k k (hn n)).mpr hq)
    rw [rounds,value,h1,mul_inv_cancel' he,ofQ_one]

theorem upper (k : TreeN) (hk : o <ₚ k) (p : A)
        (hz : p o = 𝟘) (hn : ∀ n, 𝟘 ≤ p n) (hl : ∀ n, p n ≤ 𝟙)
        (hm : ∀ n, p n ≤ p (s n)) (hc : ConvergesTo (fun n => J (p n)) 𝟙) :
        Sparse (rounds k p) k ∧ Within (fun n => J (p n)) (rounds k p) (radius k) ∧
        ∀ n, rounds k p n ≤ rounds k p (s n) := by
    refine ⟨⟨?_,terminal k hk p hn hl hc,mark k p,?_,?_⟩,?_,?_⟩
    · rw [rounds,hz,value,rank_zero]
      change J (𝟘*inv (cn k)) = 𝟘
      rw [zero_mul,ofQ_zero]
    · intro n h
      by_cases he : rank k (p n) = rank k (p (s n))
      · rw [rounds,rounds,value,value,he]
      · rw [mark,ite_eq_right he] at h
        contradiction
    · exact fun n => TreeN.le_trans (support k p hn hm n) (rank_le k (hn n) (hl n))
    · intro n
      obtain ⟨hx,hy⟩ := pointwise k hk (hn n)
      have a := ofQ_le_ofQ hx
      have b := ofQ_le_ofQ hy
      rw [ofQ_add] at a b
      exact ⟨a,b⟩
    · intro n
      exact ofQ_le_ofQ (TOField.mul_le_mul_of_nonneg_right
        (TOField.le_of_lt (TOField.inv_pos (TOField.natCast_pos hk)))
        (TOField.natCast_le (monotone k (hn n) (hm n))))

end CNNA.BornQuantile
