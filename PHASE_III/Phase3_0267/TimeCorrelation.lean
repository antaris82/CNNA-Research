import Phase3_0267.PhaseBalance

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary
namespace CNNA.PaperETemporal

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "S" => r162SqrtSevenReal
local notation "child" => Child (r248Arity o)
local notation "A" => centered weight
local notation "B" => centered counterWeight

def block (f : TreeN → F) (i : TreeN) : TreeN → F
  | [] => 𝟘
  | _::n => block f i n + f (i+n)

def corr (f g : TreeN → F) (i N k : TreeN) :=
  block (fun t => f t * g (t+k)) i N

theorem signs (j : child) (n : TreeN) :
    (A n = c109Half ∧ B n = -c109Half) ∨ (A n = -c109Half ∧ B n = c109Half) := by
  have hp : (𝟙 : F) + -c109Half = c109Half := by
    rw [← c109_half_double,add_assoc,add_neg_cancel,add_zero]
  have hz : (natCast o : QStar) = 𝟘 := rfl
  unfold centered
  rcases pulse_pair j n with h|h
  · rw [h.1,h.2,natCast_one,hz,ofQ_one,ofQ_zero,zero_add,hp]
    exact Or.inl ⟨rfl,rfl⟩
  · rw [h.1,h.2,natCast_one,hz,ofQ_one,ofQ_zero,zero_add,hp]
    exact Or.inr ⟨rfl,rfl⟩

theorem opposite (j : child) (n : TreeN) : B n = -(A n) := by
  rcases signs j n with h|h
  · rw [h.1,h.2]
  · rw [h.1,h.2,neg_neg]

theorem lag_cross (j : child) (i N k : TreeN) :
    corr A B i N k = -(corr A A i N k) := by
  induction N with
  | nil => exact (neg_zero (α := F)).symm
  | cons d n ih =>
    cases d
    change corr A B i n k + A (i+n) * B (i+n+k) =
      -(corr A A i n k + A (i+n) * A (i+n+k))
    rw [ih,opposite j,mul_neg,neg_add]

theorem zero_lag (j : child) (i N : TreeN) :
    corr A B i N o = -(ofQ (natCast N) * (c109Half*c109Half)) := by
  rw [lag_cross j]
  apply congrArg (fun x : F => -x)
  induction N with
  | nil =>
    change 𝟘 = ofQ (𝟘 : QStar) * _
    rw [ofQ_zero,zero_mul]
  | cons d n ih =>
    cases d
    change corr A A i n o + A (i+n) * A (i+n+o) = ofQ (natCast (s n)) * _
    rw [TreeN.add_zero,ih,← TreeN.add_one,natCast_add,natCast_one,ofQ_add,ofQ_one,
        right_distrib,one_mul]
    rcases signs j (i+n) with h|h
    · rw [h.1]
    · rw [h.1,neg_mul,mul_neg,neg_neg]

theorem window_balance (j : child) (i N : TreeN) :
    S * block A i N = potential i + -potential (i+N) := by
  induction N with
  | nil =>
    change S * 𝟘 = potential i + -potential (i+o)
    rw [TreeN.add_zero,mul_zero,add_neg_cancel]
  | cons d n ih =>
    cases d
    change S * (block A i n + A (i+n)) = potential i + -potential (i+s n)
    rw [TreeN.add_succ,left_distrib,ih,single_balance j,add_assoc,
        ← add_assoc (-potential (i+n)),neg_add_cancel,zero_add]

theorem window_discrepancy (j : child) (i N : TreeN) :
    S * block A i N < S + S ∧ -(S * block A i N) < S + S := by
  rw [window_balance j,neg_add,neg_neg,add_comm (-potential i)]
  exact ⟨drop_bound j _ _,drop_bound j _ _⟩

theorem lag_integral (j : child) (i N L : TreeN) :
    S * block (corr A A i N) o L =
      block (fun t => A t * (potential t + -potential (t+L))) i N := by
  induction L with
  | nil =>
    change S * 𝟘 = block (fun t => A t * (potential t + -potential (t+o))) i N
    rw [mul_zero]
    induction N with
    | nil => rfl
    | cons d n ih =>
      cases d
      change 𝟘 = block _ i n + A (i+n) * (potential (i+n) + -potential (i+n+o))
      rw [TreeN.add_zero,add_neg_cancel,mul_zero,add_zero]
      exact ih
  | cons d k ih =>
    cases d
    change S * (block (corr A A i N) o k + corr A A i N k) =
        block (fun t => A t * (potential t + -potential (t+s k))) i N
    rw [left_distrib,ih]
    clear ih
    induction N with
    | nil =>
      change 𝟘 + S*𝟘 = (𝟘 : F)
      rw [mul_zero,add_zero]
    | cons e n ih =>
      cases e
      let f := fun t => A t * (potential t + -potential (t+k))
      let g := fun t => A t * (potential t + -potential (t+s k))
      change (block f i n + f (i+n)) + S*(corr A A i n k + A (i+n)*A (i+n+k)) =
        block g i n + g (i+n)
      rw [left_distrib,add_add_add_comm,show block f i n + S*corr A A i n k =
        block g i n from ih,mul_comm (A (i+n)) (A (i+n+k)),← mul_assoc,single_balance j]
      unfold f g
      rw [mul_comm _ (A (i+n)),← left_distrib,add_assoc _ (-potential (i+n+k)),
        ← add_assoc (-potential (i+n+k)),neg_add_cancel,zero_add,TreeN.add_succ]

theorem integrated_pair (j : child) (i N : TreeN) :
    (S*S)*block (fun a => block (fun b => A a * A b) i N) i N =
    (potential i + -potential (i+N))*(potential i + -potential (i+N)) := by
  have lin (x : F) (m : TreeN) : block (fun b => x*A b) i m = x * block A i m := by
    induction m with
    | nil => exact (mul_zero _).symm
    | cons d m ih =>
      cases d
      change block (fun b => x*A b) i m + x*A (i+m) = x * (block A i m + A (i+m))
      rw [ih,left_distrib]
  have h := funext (fun a => lin (A a) N)
  rw [h,show (fun a => A a * block A i N) = (fun a => block A i N * A a)
    from funext (fun a => mul_comm _ _),lin,← window_balance j,← mul_assoc (S * block A i N),
    mul_right_comm S (block A i N) S,mul_assoc (S*S)]

end CNNA.PaperETemporal
