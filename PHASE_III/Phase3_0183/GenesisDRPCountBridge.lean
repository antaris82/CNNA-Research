import TreeAnalysis.RationalOrder
import TreeAnalysis.CauchyOps

open CSR CRing TField TOField
namespace LocalStar.Rootless

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "K" => QStar
local notation "castN" => (natCast : TreeN → QStar)

def ffDRPUnitDrain : TreeN → K → TreeN × K
  | .zero, x => (o,x)
  | .succ n, x =>
    if (𝟙 : K) ≤ x then
      let r := ffDRPUnitDrain n (x + -𝟙)
      (s r.1,r.2)
    else (o,x)

theorem ff_drp_unit_drain_spec (fuel : TreeN) (x : K) (hx : 𝟘 ≤ x) (hb : x ≤ castN fuel) :
    castN (ffDRPUnitDrain fuel x).1 + (ffDRPUnitDrain fuel x).2 = x ∧
      𝟘 ≤ (ffDRPUnitDrain fuel x).2 ∧ (ffDRPUnitDrain fuel x).2 < 𝟙 := by
  induction fuel generalizing x with
  | nil =>
    change (𝟘 : K) + x = x ∧ 𝟘 ≤ x ∧ x < 𝟙
    exact ⟨zero_add x,hx,TOField.lt_of_le_of_lt hb TOField.zero_lt_one⟩
  | cons u n ih =>
    cases u
    by_cases h : (𝟙 : K) ≤ x
    · let r := ffDRPUnitDrain n (x + -𝟙)
      have hn : x + -𝟙 ≤ castN n := by
        change x ≤ 𝟙 + castN n at hb
        rw [add_comm (𝟙 : K)] at hb
        exact TOField.sub_le_of_le_add hb
      have hr := ih (x + -𝟙) (TOField.sub_nonneg_of_le h) hn
      have he : ffDRPUnitDrain (s n) x = (s r.1,r.2) := by
        change (if (𝟙 : K) ≤ x then (s r.1,r.2) else (o,x)) = (s r.1,r.2)
        simp only [h,ite_true]
      rw [show ffDRPUnitDrain (UnitChild.only :: n) x = _ from he]
      refine ⟨?_,hr.2⟩
      change (𝟙 + castN r.1) + r.2 = x
      have hre : castN r.1 + r.2 = x + -𝟙 := hr.1
      rw [add_assoc,hre,← add_assoc,add_comm (𝟙 : K) x,add_assoc,add_neg_cancel,add_zero]
    · have he : ffDRPUnitDrain (s n) x = (o,x) := by
        change (if (𝟙 : K) ≤ x then
          (s (ffDRPUnitDrain n (x + -𝟙)).1,(ffDRPUnitDrain n (x + -𝟙)).2) else (o,x)) = (o,x)
        simp only [h,ite_false]
      rw [show ffDRPUnitDrain (UnitChild.only :: n) x = _ from he]
      exact ⟨zero_add x,hx,h⟩

def ffDRPUnitCount (x : K) : TreeN × K := ffDRPUnitDrain (archBound x) x

theorem ff_drp_unit_count_spec (x : K) (hx : 𝟘 ≤ x) :
    castN (ffDRPUnitCount x).1 + (ffDRPUnitCount x).2 = x ∧
      𝟘 ≤ (ffDRPUnitCount x).2 ∧ (ffDRPUnitCount x).2 < 𝟙 :=
  ff_drp_unit_drain_spec (archBound x) x hx (TOField.le_archBound x)

def ffDRPCountInputSum : List K → K
  | [] => 𝟘
  | a :: xs => a + ffDRPCountInputSum xs

def ffDRPCountTrain (r : K) : List K → TreeN × K
  | [] => (o,r)
  | a :: xs =>
    let u := ffDRPUnitCount (r+a)
    let v := ffDRPCountTrain u.2 xs
    (u.1+v.1,v.2)

theorem ff_drp_count_train_balance (xs : List K) (r : K) (hr : 𝟘 ≤ r) (hr₁ : r < 𝟙)
    (hx : ∀ a ∈ xs, 𝟘 ≤ a) :
    castN (ffDRPCountTrain r xs).1 + (ffDRPCountTrain r xs).2 = r + ffDRPCountInputSum xs ∧
      𝟘 ≤ (ffDRPCountTrain r xs).2 ∧ (ffDRPCountTrain r xs).2 < 𝟙 := by
  induction xs generalizing r with
  | nil =>
    change (𝟘 : K) + r = r + 𝟘 ∧ 𝟘 ≤ r ∧ r < 𝟙
    exact ⟨(zero_add r).trans (add_zero r).symm,hr,hr₁⟩
  | cons a xs ih =>
    let u := ffDRPUnitCount (r+a)
    let v := ffDRPCountTrain u.2 xs
    have hsum : (𝟘 : K) ≤ r+a := by
      have ht := TOField.add_le_add hr (hx a (List.mem_cons_self ..))
      rw [zero_add] at ht
      exact ht
    have hu := ff_drp_unit_count_spec (r+a) hsum
    change castN u.1 + u.2 = r+a ∧ 𝟘 ≤ u.2 ∧ u.2 < 𝟙 at hu
    have hv := ih u.2 hu.2.1 hu.2.2 (fun b hb => hx b (List.mem_cons_of_mem _ hb))
    change castN v.1 + v.2 = u.2 + ffDRPCountInputSum xs ∧ 𝟘 ≤ v.2 ∧ v.2 < 𝟙 at hv
    change castN (u.1+v.1) + v.2 = r + (a+ffDRPCountInputSum xs) ∧ 𝟘 ≤ v.2 ∧ v.2 < 𝟙
    refine ⟨?_,hv.2⟩
    rw [natCast_add,add_assoc,hv.1,← add_assoc,hu.1,add_assoc]

theorem ff_drp_count_train_bracket (xs : List K) (r : K) (hr : 𝟘 ≤ r) (hr₁ : r < 𝟙)
    (hx : ∀ a ∈ xs, 𝟘 ≤ a) :
    ffDRPCountInputSum xs ≤ castN (ffDRPCountTrain r xs).1 + 𝟙 ∧
      castN (ffDRPCountTrain r xs).1 ≤ ffDRPCountInputSum xs + 𝟙 := by
  obtain ⟨hb,h₀,h₁⟩ := ff_drp_count_train_balance xs r hr hr₁ hx
  let n := castN (ffDRPCountTrain r xs).1
  let t := (ffDRPCountTrain r xs).2
  let q := ffDRPCountInputSum xs
  change n+t = r+q at hb
  change 𝟘 ≤ t at h₀
  change t < 𝟙 at h₁
  change q ≤ n+𝟙 ∧ n ≤ q+𝟙
  constructor
  · have hq1 := TOField.add_le_add_right q hr
    rw [zero_add,← hb] at hq1
    exact TOField.le_trans hq1
      (TOField.add_le_add_left n (TOField.le_of_lt h₁))
    -- (calc replaced: no Trans instance for QStar order)
  · have hn1 := TOField.add_le_add_left n h₀
    rw [add_zero,hb] at hn1
    have hn2 := TOField.add_le_add_right q (TOField.le_of_lt hr₁)
    rw [add_comm (𝟙 : K) q] at hn2
    exact TOField.le_trans hn1 hn2
    -- (calc replaced: no Trans instance for QStar order)

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ffDRPUnitDrain
#print axioms LocalStar.Rootless.ff_drp_unit_drain_spec
#print axioms LocalStar.Rootless.ffDRPUnitCount
#print axioms LocalStar.Rootless.ff_drp_unit_count_spec
#print axioms LocalStar.Rootless.ffDRPCountInputSum
#print axioms LocalStar.Rootless.ffDRPCountTrain
#print axioms LocalStar.Rootless.ff_drp_count_train_balance
#print axioms LocalStar.Rootless.ff_drp_count_train_bracket
