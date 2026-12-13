import Phase3_0183.GenesisDRPCountBridge

open CSR CRing TField TOField
namespace LocalStar.Rootless

local notation "K" => QStar
local notation "two" => ((𝟙 : K) + 𝟙)

def ffDRPSerialStep (r a : K × K) : (K × K) × Option Bool :=
  let u := r.1 + a.1
  let v := r.2 + a.2
  if (𝟙 : K) ≤ u then ((u + -𝟙,v),some false)
  else if (𝟙 : K) ≤ v then ((u,v + -𝟙),some true)
  else ((u,v),none)

def ffDRPSerialLabel : Bool → Option Bool → K
  | false, some false => 𝟙
  | true, some true => 𝟙
  | _, _ => 𝟘

private theorem ffDRPSerialRestore (x : K) : 𝟙 + (x + -𝟙) = x := by
  rw [← add_assoc,add_comm (𝟙 : K) x,add_assoc,add_neg_cancel,add_zero]

theorem ff_drp_serial_step_balance (r a : K × K) :
    let t := ffDRPSerialStep r a
    ffDRPSerialLabel false t.2 + t.1.1 = r.1+a.1 ∧
      ffDRPSerialLabel true t.2 + t.1.2 = r.2+a.2 := by
  dsimp only
  by_cases hu : (𝟙 : K) ≤ r.1+a.1
  · simp only [ffDRPSerialStep,hu,ite_true]
    exact ⟨ffDRPSerialRestore _,zero_add _⟩
  · by_cases hv : (𝟙 : K) ≤ r.2+a.2
    · simp only [ffDRPSerialStep,hu,hv,ite_false,ite_true]
      exact ⟨zero_add _,ffDRPSerialRestore _⟩
    · simp only [ffDRPSerialStep,hu,hv,ite_false]
      exact ⟨zero_add _,zero_add _⟩

private theorem ffDRPSerialNonneg {x y : K} (hx : 𝟘 ≤ x) (hy : 𝟘 ≤ y) : 𝟘 ≤ x+y := by
  have h := TOField.add_le_add hx hy
  rw [zero_add] at h
  exact h

theorem ff_drp_serial_step_bound (r a : K × K)
    (hr₁ : 𝟘 ≤ r.1) (hr₂ : 𝟘 ≤ r.2) (hr : r.1+r.2 < two)
    (ha₁ : 𝟘 ≤ a.1) (ha₂ : 𝟘 ≤ a.2) (ha : a.1+a.2 ≤ 𝟙) :
    let t := (ffDRPSerialStep r a).1
    𝟘 ≤ t.1 ∧ 𝟘 ≤ t.2 ∧ t.1+t.2 < two := by
  dsimp only
  have h₁ := ffDRPSerialNonneg hr₁ ha₁
  have h₂ := ffDRPSerialNonneg hr₂ ha₂
  have hs : (r.1+a.1)+(r.2+a.2) < two+𝟙 := by
    rw [add_add_add_comm]
    exact TOField.add_lt_add_of_lt_of_le hr ha
  have ht := TOField.add_lt_add_right (-𝟙 : K) hs
  rw [add_sub_cancel_right] at ht
  by_cases hu : (𝟙 : K) ≤ r.1+a.1
  · simp only [ffDRPSerialStep,hu,ite_true]
    refine ⟨TOField.sub_nonneg_of_le hu,h₂,?_⟩
    rw [add_assoc,add_comm (-𝟙 : K) (r.2+a.2),← add_assoc]
    exact ht
  · by_cases hv : (𝟙 : K) ≤ r.2+a.2
    · simp only [ffDRPSerialStep,hu,hv,ite_false,ite_true]
      refine ⟨h₁,TOField.sub_nonneg_of_le hv,?_⟩
      rw [← add_assoc]
      exact ht
    · simp only [ffDRPSerialStep,hu,hv,ite_false]
      exact ⟨h₁,h₂,TOField.add_lt_add_of_lt_of_le hu (TOField.le_of_lt hv)⟩

def ffDRPSerialRun (r : K × K) : List (K × K) → (K × K) × List (Option Bool)
  | [] => (r,[])
  | a :: xs =>
    let t := ffDRPSerialStep r a
    let v := ffDRPSerialRun t.1 xs
    (v.1,t.2 :: v.2)

theorem ff_drp_serial_run_bound (r : K × K) (xs : List (K × K))
    (hr₁ : 𝟘 ≤ r.1) (hr₂ : 𝟘 ≤ r.2) (hr : r.1+r.2 < two)
    (ha : ∀ a ∈ xs, 𝟘 ≤ a.1 ∧ 𝟘 ≤ a.2 ∧ a.1+a.2 ≤ 𝟙) :
    let t := (ffDRPSerialRun r xs).1
    𝟘 ≤ t.1 ∧ 𝟘 ≤ t.2 ∧ t.1+t.2 < two := by
  induction xs generalizing r with
  | nil => exact ⟨hr₁,hr₂,hr⟩
  | cons a xs ih =>
    obtain ⟨h₁,h₂,h₃⟩ := ha a (List.mem_cons_self ..)
    have hb := ff_drp_serial_step_bound r a hr₁ hr₂ hr h₁ h₂ h₃
    exact ih (ffDRPSerialStep r a).1 hb.1 hb.2.1 hb.2.2 (fun b hh => ha b (List.mem_cons_of_mem _ hh))

def ffDRPSerialEventSum (k : Bool) : List (Option Bool) → K
  | [] => 𝟘
  | e :: es => ffDRPSerialLabel k e + ffDRPSerialEventSum k es

def ffDRPSerialInputSum (k : Bool) : List (K × K) → K
  | [] => 𝟘
  | a :: xs => (if k then a.2 else a.1) + ffDRPSerialInputSum k xs

theorem ff_drp_serial_run_balance (r : K × K) (xs : List (K × K)) :
    let t := ffDRPSerialRun r xs
    ffDRPSerialEventSum false t.2 + t.1.1 = r.1+ffDRPSerialInputSum false xs ∧
      ffDRPSerialEventSum true t.2 + t.1.2 = r.2+ffDRPSerialInputSum true xs := by
  induction xs generalizing r with
  | nil =>
    change (𝟘 : K)+r.1 = r.1+𝟘 ∧ (𝟘 : K)+r.2 = r.2+𝟘
    exact ⟨add_comm _ _,add_comm _ _⟩
  | cons a xs ih =>
    let t := ffDRPSerialStep r a
    let v := ffDRPSerialRun t.1 xs
    have hb := ff_drp_serial_step_balance r a
    have hv := ih t.1
    change ffDRPSerialLabel false t.2 + t.1.1 = r.1+a.1 ∧
      ffDRPSerialLabel true t.2 + t.1.2 = r.2+a.2 at hb
    change ffDRPSerialEventSum false v.2 + v.1.1 = t.1.1+ffDRPSerialInputSum false xs ∧
      ffDRPSerialEventSum true v.2 + v.1.2 = t.1.2+ffDRPSerialInputSum true xs at hv
    change (ffDRPSerialLabel false t.2+ffDRPSerialEventSum false v.2)+v.1.1 = r.1+(a.1+ffDRPSerialInputSum false xs) ∧
      (ffDRPSerialLabel true t.2+ffDRPSerialEventSum true v.2)+v.1.2 = r.2+(a.2+ffDRPSerialInputSum true xs)
    constructor
    · rw [add_assoc,hv.1,← add_assoc,hb.1,add_assoc]
    · rw [add_assoc,hv.2,← add_assoc,hb.2,add_assoc]

private def ffDRPSerialMark : Bool → Option Bool → TreeN
  | false, some false => TreeN.one
  | true, some true => TreeN.one
  | _, _ => TreeN.zero

private theorem ffDRPSerialMarkCast (k : Bool) (e : Option Bool) :
    (natCast : TreeN → K) (ffDRPSerialMark k e) = ffDRPSerialLabel k e := by
  cases k with
  | false =>
    cases e with
    | none => rfl
    | some b =>
      cases b with
      | false =>
        change (𝟙 : K)+𝟘 = 𝟙
        exact add_zero _
      | true => rfl
  | true =>
    cases e with
    | none => rfl
    | some b =>
      cases b with
      | false => rfl
      | true =>
        change (𝟙 : K)+𝟘 = 𝟙
        exact add_zero _

def ffDRPSerialCount (k : Bool) : List (Option Bool) → TreeN
  | [] => TreeN.zero
  | e :: es => ffDRPSerialMark k e + ffDRPSerialCount k es

theorem ff_drp_serial_count_cast (k : Bool) (es : List (Option Bool)) :
    (natCast : TreeN → K) (ffDRPSerialCount k es) = ffDRPSerialEventSum k es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change (natCast : TreeN → K) (ffDRPSerialMark k e + ffDRPSerialCount k es) = ffDRPSerialLabel k e + ffDRPSerialEventSum k es
    rw [natCast_add,ffDRPSerialMarkCast,ih]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ffDRPSerialStep
#print axioms LocalStar.Rootless.ffDRPSerialLabel
#print axioms LocalStar.Rootless.ff_drp_serial_step_balance
#print axioms LocalStar.Rootless.ff_drp_serial_step_bound
#print axioms LocalStar.Rootless.ffDRPSerialRun
#print axioms LocalStar.Rootless.ff_drp_serial_run_bound
#print axioms LocalStar.Rootless.ffDRPSerialEventSum
#print axioms LocalStar.Rootless.ffDRPSerialInputSum
#print axioms LocalStar.Rootless.ff_drp_serial_run_balance

#print axioms LocalStar.Rootless.ffDRPSerialCount
#print axioms LocalStar.Rootless.ff_drp_serial_count_cast
