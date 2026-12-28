import BinaryTrace
import Phase3_0271.UniformGain

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperETemporal CNNA.PaperELimit
open LocalStar.Rootless.PortBridge CNNA.PaperEPrototype CNNA.PaperEActivation
namespace CNNA.PaperEExact
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

local notation "F" => TreeR QStar
local notation "s" => TreeN.succ
local notation "P" => CNNA.PaperEPrototype.balance

/-- Rational gain whose product with the native record price is the chosen integer. -/
def kappa (g : Signed) : F := ofQ (val g * inv (qGain + qGain))

theorem kappa_ok (g : Signed) : kappa g * price = ofQ (val g) := by
  have hp : qGain + qGain ≠ 𝟘 := by
    intro h
    have t := price_pos
    rw [price,site_gain.1,← ofQ_add,h,ofQ_zero] at t
    exact TreeR.lt_irrefl _ t
  rw [kappa,price,site_gain.1,← ofQ_add,← ofQ_mul,mul_assoc,mul_comm (inv _),
     TField.mul_inv_cancel _ hp,mul_one]

private theorem cancel_price (x y : F) : x ≤ y ↔ price*x ≤ price*y := by
  refine ⟨TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt price_pos),?_⟩
  intro h
  exact TreeR.le_of_not_lt (fun e => TreeR.not_lt_of_le h (TreeR.mul_lt_mul_of_pos_left price_pos e))

theorem kappa_nonneg (g : Signed) : ge g = true ↔ 𝟘 ≤ kappa g := by
  rw [ge_ok,cancel_price,mul_zero,mul_comm price (kappa g),kappa_ok,← ofQ_zero]
  exact ⟨ofQ_le_ofQ,le_of_ofQ_le⟩

def margin (g : Signed) (m : Machine) (i e : Bool) : Bool :=
  let d := if e then prod H337 (den m.z) else den m.z
  let r := if e then partialIn m i else gross m i
  check d (scale g (meet d r))

private theorem margin_test (g d : Signed) (r : Pair) (a : Quad) (hd : 𝟘 < val d)
    (h : real (meet d r) = ofQ (val d) * eval a) :
    check d (scale g (meet d r)) = true ↔ 𝟙 ≤ ofQ (val g) * eval a := by
  rw [check_ok,scale_ok,h,mul_left_comm]
  have hp := TreeR.ofQ_lt_ofQ hd
  rw [ofQ_zero] at hp
  constructor
  · intro hm
    apply TreeR.le_of_not_lt
    intro ht
    have t := TreeR.mul_lt_mul_of_pos_left hp ht
    rw [mul_one] at t
    exact TreeR.not_lt_of_le hm t
  · intro hm
    have t := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hp) hm
    rwa [mul_one] at t

theorem margin_ok (g : Signed) (i e : Bool) (n : TreeN) :
    margin g (machine n) i e = true ↔ 𝟙 ≤ kappa g * (price * P ideal i e n) := by
  have hb : TreeR.natR (book i e n).1 + eval (book i e n).2 = crossing ideal i e n := by
    rw [crossing_input]
    exact ledger i e n
  rw [← mul_assoc,kappa_ok,CNNA.PaperEPrototype.balance,← hb,
    add_right_comm,add_neg_cancel,zero_add]
  have h := machine_valid n
  cases e
  · exact margin_test g _ _ _ (den_pos h.1) (meet_ok (den_pos h.1) (gross_ok h i)).1
  · have hd : 𝟘 < val (prod H337 (den (machine n).z)) := by
      rw [prod_ok]
      exact TOField.mul_pos H_pos (den_pos h.1)
    exact margin_test g _ _ _ hd (meet_ok hd (partial_ok h i)).1

def safeBlock (g : Signed) (m : Machine) :=
  (margin g m false false && margin g m false true) &&
  (margin g m true false && margin g m true true)

def through (g : Signed) : TreeN → Machine × Bool
  | [] => (start,safeBlock g start)
  | _::n =>
    let p := through g n
    let m := advance p.1
    (m,p.2 && safeBlock g m)

def certified (g : Signed) (n : TreeN) := ge g && (through g n).2

private theorem split_le (n k : TreeN) (h : TreeN.PathLE k (s n)) :
    TreeN.PathLE k n ∨ k = s n := by
  obtain ⟨t,ht⟩ := TreeN.exists_of_le h
  cases t with
  | nil =>
    change s n = k + TreeN.zero at ht
    rw [TreeN.add_zero] at ht
    exact Or.inr ht.symm
  | cons d t =>
    cases d
    change s n = k + s t at ht
    rw [TreeN.add_succ] at ht
    rw [TreeN.succ_injective ht]
    exact Or.inl (TreeN.le_add k t)

theorem through_ok (g : Signed) (n : TreeN) :
    (through g n).1 = machine n ∧
    ((through g n).2 = true ↔ ∀ k, TreeN.PathLE k n → safeBlock g (machine k) = true) := by
  induction n with
  | nil =>
    refine ⟨rfl,?_,fun h => h [] (TreeN.le_refl _)⟩
    intro h k hk
    cases hk
    exact h
  | cons d n ih =>
    cases d
    refine ⟨congrArg advance ih.1,?_⟩
    change ((through g n).2 && safeBlock g (advance (through g n).1)) = true ↔
      ∀ k, TreeN.PathLE k (s n) → safeBlock g (machine k) = true
    rw [Bool.and_eq_true,ih.1,ih.2]
    constructor
    · intro h k hk
      rcases split_le n k hk with he|he
      · exact h.1 k he
      rw [he]
      exact h.2
    · intro h
      exact ⟨fun k hk => h k (TreeN.le_trans hk (TreeN.le_succ n)),h (s n) (TreeN.le_refl (s n))⟩

theorem certified_iff (g : Signed) (n : TreeN) :
    certified g n = true ↔ Spaced ideal (kappa g) n := by
  rw [certified,Bool.and_eq_true,kappa_nonneg,(through_ok g n).2,Spaced]
  apply and_congr_right
  intro _
  constructor
  · intro h k hk i e
    obtain ⟨a,ha⟩ := finite_gain n
    refine ⟨((ha a (TreeN.le_refl _)).2 k hk i e).1,(margin_ok _ _ _ _).mp ?_⟩
    have hh := h k hk
    simp only [safeBlock,Bool.and_eq_true] at hh
    cases i <;> cases e
    · exact hh.1.1
    · exact hh.1.2
    · exact hh.2.1
    · exact hh.2.2
  · intro h k hk
    simp only [safeBlock,Bool.and_eq_true,margin_ok]
    exact ⟨⟨(h k hk _ _).2,(h k hk _ _).2⟩,⟨(h k hk _ _).2,(h k hk _ _).2⟩⟩

end CNNA.PaperEExact
