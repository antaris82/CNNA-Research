import AutoPhase
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open LocalStar.PolyId
namespace CNNA.PhaseCheck
open CNNA.AutoPhase
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "Q" => QStar
local notation "R" => TreeR QStar
local notation "N" => OmegaNode o
local notation "X0" => PE.var TreeN.zero
local notation "X1" => PE.var (TreeN.succ TreeN.zero)
local notation "X2" => PE.var (TreeN.succ (TreeN.succ TreeN.zero))
local notation "X3" => PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))

/-- The internal coordinate after a list of common visible inputs. -/
def inner : List Q → Q → Q
  | [], t => t
  | x :: xs, t => inner xs (x*(-(𝟙+𝟙)) + t*c)

def factor : List Q → Q
  | [] => 𝟙
  | _ :: xs => factor xs * c

theorem actual (g : FFLateralSite) (h : g.arity = o) (x t : Q) :
    ffDRPNext g TreeN.one (ofQ x) (ofQ t) = ofQ (x*(-(𝟙+𝟙)) + t*c) := by
  unfold ffDRPNext
  rw [(ff_drp_binary_ternary_coeffs g h).1]
  simp only [ofQ_add,ofQ_mul,ofQ_neg,ofQ_one,omegaRealTwo,c]

theorem actualFold (g : FFLateralSite) (h : g.arity = o) (xs : List Q) (t : Q) :
    xs.foldl (fun r x => ffDRPNext g TreeN.one (ofQ x) r) (ofQ t) = ofQ (inner xs t) := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons,actual g h]
    exact ih _

theorem gap (xs : List Q) (t r : Q) :
    inner xs t + -inner xs r = factor xs * (t + -r) := by
  induction xs generalizing t r with
  | nil => exact (one_mul _).symm
  | cons x xs ih =>
    change inner xs _ + -inner xs _ = (factor xs * c) * (t + -r)
    rw [ih]
    have hc : polyCheck (X0*((X1*(-(PE.one+PE.one))+X2*X3)+
        -(X1*(-(PE.one+PE.one))+(PE.var (s (s (s (s o)))))*X3)))
        ((X0*X3)*(X2+-(PE.var (s (s (s (s o))))))) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [factor xs,x,t,c,r]) hc

theorem cne : c ≠ 𝟘 := of_decide_eq_false (inst := decEqK _ _) rfl

theorem factorNe (xs : List Q) : factor xs ≠ 𝟘 := by
  induction xs with
  | nil => exact of_decide_eq_false (inst := decEqK _ _) rfl
  | cons x xs ih => exact mul_ne_zero' ih cne

theorem split : (c + - -c : Q) ≠ 𝟘 := of_decide_eq_false (inst := decEqK _ _) rfl

/-- Common inputs never erase the internal difference between the two runs. -/
theorem noCommonState (xs : List Q) : inner xs c ≠ inner xs (-c) := by
  intro h
  have e := gap xs c (-c)
  rw [h,add_neg_cancel] at e
  exact mul_ne_zero' (factorNe xs) split e.symm

theorem noCommonDrain (xs : List Q) : ¬ (inner xs c = 𝟘 ∧ inner xs (-c) = 𝟘) :=
  fun h => noCommonState xs (h.1.trans h.2.symm)

/-- Common inputs and a completely emptied cell in both runs force equal internal starting values. -/
theorem drainUnique (xs : List Q) (t r : Q) (ht : inner xs t = 𝟘) (hr : inner xs r = 𝟘) : t = r := by
  have e := gap xs t r
  rw [ht,hr,neg_zero,add_zero] at e
  cases (decEqK (t + -r) 𝟘) with
  | isFalse n => exact False.elim (mul_ne_zero' (factorNe xs) n e.symm)
  | isTrue z =>
    have w := congrArg (fun q => q + r) z
    change (t + -r) + r = 𝟘 + r at w
    rwa [add_assoc,neg_add_cancel,add_zero,zero_add] at w

/-- The coordinate left after the first round of the study is this reduced recursion. -/
theorem memoryIs (g : FFLateralSite) (h : g.arity = o) (t : Q) :
    memory g t = ofQ (inner [a,u] t) := by
  unfold memory
  rw [actual g h,actual g h]
  rfl

theorem squareLe (xs : List Q) : factor xs * factor xs ≤ 𝟙 := by
  induction xs with
  | nil => exact TOField.le_of_eq (one_mul 𝟙)
  | cons x xs ih =>
    change (factor xs * c)*(factor xs * c) ≤ 𝟙
    have e : (factor xs*c)*(factor xs*c) = (factor xs*factor xs)*(c*c) := by
      have hc : polyCheck ((X0*X1)*(X0*X1)) ((X0*X0)*(X1*X1)) = true := by decide +kernel
      exact polyCheck_sound (ρ := lookup [factor xs,c]) hc
    have hcc : c*c ≤ 𝟙 := by
      have q : (TOField.decLE (c*c) (𝟙 : Q)).decide = true := by rfl
      exact of_decide_eq_true (inst := TOField.decLE _ _) q
    rw [e]
    have m := mul_le_mul_of_nonneg_right (mul_self_nonneg c) ih
    rw [one_mul] at m
    exact TOField.le_trans m hcc

theorem squareNe (x : Q) (xs : List Q) : factor (x::xs) * factor (x::xs) ≠ 𝟙 := by
  intro h
  change (factor xs * c)*(factor xs * c) = 𝟙 at h
  have e : (factor xs*c)*(factor xs*c) = (factor xs*factor xs)*(c*c) := by
    have hc : polyCheck ((X0*X1)*(X0*X1)) ((X0*X0)*(X1*X1)) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [factor xs,c]) hc
  rw [e] at h
  have m := mul_le_mul_of_nonneg_right (mul_self_nonneg c) (squareLe xs)
  rw [h,one_mul] at m
  have q : ¬ (𝟙 : Q) ≤ c*c := of_decide_eq_false (inst := TOField.decLE _ _) rfl
  exact q m

/-- After at least one common step the two runs cannot both be back at a calibrated coordinate. -/
theorem noCommonReturn (x : Q) (xs : List Q) :
    ¬ ((inner (x::xs) c = c ∨ inner (x::xs) c = -c) ∧
       (inner (x::xs) (-c) = c ∨ inner (x::xs) (-c) = -c)) := by
  rintro ⟨h1,h2⟩
  have e := gap (x::xs) c (-c)
  have ns := noCommonState (x::xs)
  have key : (inner (x::xs) c + -inner (x::xs) (-c)) * (inner (x::xs) c + -inner (x::xs) (-c)) =
      (c + - -c)*(c + - -c) := by
    cases h1 with
    | inl a =>
      cases h2 with
      | inl b => exact False.elim (ns (a.trans b.symm))
      | inr b => rw [a,b]
    | inr a =>
      cases h2 with
      | inl b =>
        rw [a,b]
        have hc : polyCheck ((-X0 + -X0)*(-X0 + -X0)) ((X0 + -(-X0))*(X0 + -(-X0))) = true := by decide +kernel
        exact polyCheck_sound (ρ := lookup [c]) hc
      | inr b => exact False.elim (ns (a.trans b.symm))
  rw [e] at key
  have hs : (c + - -c)*(c + - -c) ≠ (𝟘 : Q) := mul_ne_zero' split split
  have k2 : (factor (x::xs) * factor (x::xs) + -𝟙) * ((c + - -c)*(c + - -c)) = 𝟘 := by
    have hc : polyCheck ((X0*X0 + -PE.one)*(X1*X1)) ((X0*X1)*(X0*X1) + -(X1*X1)) = true := by decide +kernel
    have t := polyCheck_sound (ρ := lookup [factor (x::xs),c + - -c]) hc
    change (factor (x::xs) * factor (x::xs) + -𝟙) * ((c + - -c)*(c + - -c)) =
      (factor (x::xs)*(c + - -c))*(factor (x::xs)*(c + - -c)) + -((c + - -c)*(c + - -c)) at t
    rw [t,key,add_neg_cancel]
  have k3 : factor (x::xs) * factor (x::xs) + -𝟙 ≠ 𝟘 := by
    intro z
    apply squareNe x xs
    have t := congrArg (fun q => q + 𝟙) z
    change (factor (x::xs) * factor (x::xs) + -𝟙) + 𝟙 = 𝟘 + 𝟙 at t
    rwa [add_assoc,neg_add_cancel,add_zero,zero_add] at t
  exact mul_ne_zero' k3 hs k2

/-- Without new input every later pair has the same amplitude ratio, in both runs. -/
theorem idleRatio (g : FFLateralSite) (h : g.arity = o) (m : R) :
    ffDRPEmit g TreeN.one 𝟘 (ffDRPNext g TreeN.one 𝟘 m) = ofQ c * ffDRPEmit g TreeN.one 𝟘 m := by
  unfold ffDRPEmit ffDRPNext
  rw [(ff_drp_binary_ternary_coeffs g h).1,(ff_drp_binary_ternary_coeffs g h).2]
  change 𝟘*ofQ c + (𝟘*(-omegaRealTwo)+m*ofQ c)*ofQ d = ofQ c*(𝟘*ofQ c+m*ofQ d)
  rw [zero_mul,zero_mul,zero_add,zero_add,zero_add,mul_comm m (ofQ c),mul_assoc]
def half : Q := TOField.eps (K := Q) TreeN.one
theorem halfAdd : half + half = (𝟙 : Q) := of_decide_eq_true (inst := decEqK _ _) rfl
theorem halfNe : half ≠ (𝟘 : Q) := of_decide_eq_false (inst := decEqK _ _) rfl

def left (t : Q) : Q := half*((d*(c+𝟙))*(c+t))
def right (t : Q) : Q := half*((d*(𝟙 + -c))*(c + -t))

theorem emitted (g : FFLateralSite) (h : g.arity = o) (t : Q) :
    pairOut g t = (ofQ (left t) + ofQ (right t),ofQ (left t) + -ofQ (right t)) := by
  rw [values g h, ← ofQ_neg, ← ofQ_add, ← ofQ_add]
  have e1 : u*c+(a*(-(𝟙+𝟙))+t*c)*d = left t + right t := by
    have hc : polyCheck ((X2+X2)*((X1+(X1+X1)*X1)*X0+((X0*X1)*(-(PE.one+PE.one))+X3*X0)*X1))
        (X2*((X1*(X0+PE.one))*(X0+X3)) + X2*((X1*(PE.one + -X0))*(X0 + -X3))) = true := by decide +kernel
    have e := polyCheck_sound (ρ := lookup [c,d,half,t]) hc
    change (half+half)*((d+(d+d)*d)*c+((c*d)*(-(𝟙+𝟙))+t*c)*d) = left t + right t at e
    rw [halfAdd,one_mul] at e
    exact e
  have e2 : a*c+t*d = left t + -right t := by
    have hc : polyCheck ((X2+X2)*((X0*X1)*X0+X3*X1))
        (X2*((X1*(X0+PE.one))*(X0+X3)) + -(X2*((X1*(PE.one + -X0))*(X0 + -X3)))) = true := by decide +kernel
    have e := polyCheck_sound (ρ := lookup [c,d,half,t]) hc
    change (half+half)*((c*d)*c+t*d) = left t + -right t at e
    rw [halfAdd,one_mul] at e
    exact e
  rw [e1,e2]

theorem twoNe : (𝟙+𝟙 : R) ≠ 𝟘 := by
  intro h
  have e := energyPos (𝟙 : Q) (of_decide_eq_false (inst := decEqK _ _) rfl)
  rw [h,mul_zero] at e
  exact TreeR.lt_irrefl _ e

theorem zeroRead (q : Q) : ofQ q*ofQ q*(𝟙+𝟙 : R) = 𝟘 ↔ q = 𝟘 := by
  constructor
  · intro h
    cases (decEqK q 𝟘) with
    | isTrue z => exact z
    | isFalse n =>
      have p := energyPos q n
      rw [h] at p
      exact False.elim (TreeR.lt_irrefl _ p)
  · intro h
    rw [h,ofQ_zero,zero_mul,zero_mul]

theorem productZero {x y : Q} (hx : x ≠ 𝟘) (h : x*y = 𝟘) : y = 𝟘 := by
  cases (decEqK y 𝟘) with
  | isTrue z => exact z
  | isFalse n => exact False.elim (mul_ne_zero' hx n h)

/-- With the calibrated visible inputs, register A stays dark at one internal value only. -/
theorem onlyA (p : N) (g : FFLateralSite) (h : g.arity = o) (t : Q) :
    result p g t false = 𝟘 ↔ t = -c := by
  rw [(write p g h t _ _ (emitted g h t)).1,zeroRead]
  constructor
  · intro z
    have w := productZero (mul_ne_zero' (a := d) (b := c+𝟙)
      (of_decide_eq_false (inst := decEqK _ _) rfl) (of_decide_eq_false (inst := decEqK _ _) rfl))
      (productZero halfNe z)
    have e := congrArg (fun q => -c + q) w
    change -c + (c+t) = -c + 𝟘 at e
    rwa [← add_assoc,neg_add_cancel,zero_add,add_zero] at e
  · intro e
    rw [e,left,add_neg_cancel,mul_zero,mul_zero]

theorem onlyB (p : N) (g : FFLateralSite) (h : g.arity = o) (t : Q) :
    result p g t true = 𝟘 ↔ t = c := by
  rw [(write p g h t _ _ (emitted g h t)).2,zeroRead]
  constructor
  · intro z
    have w := productZero (mul_ne_zero' (a := d) (b := 𝟙 + -c)
      (of_decide_eq_false (inst := decEqK _ _) rfl) (of_decide_eq_false (inst := decEqK _ _) rfl))
      (productZero halfNe z)
    have e := congrArg (fun q => q + t) w
    change (c + -t) + t = 𝟘 + t at e
    rw [add_assoc,neg_add_cancel,add_zero,zero_add] at e
    exact e.symm
  · intro e
    rw [e,right,add_neg_cancel,mul_zero,mul_zero]

/-- Every other rational internal value records in both registers. -/
theorem bothOtherwise (p : N) (g : FFLateralSite) (h : g.arity = o) (t : Q)
    (hp : t ≠ c) (hm : t ≠ -c) : result p g t false ≠ 𝟘 ∧ result p g t true ≠ 𝟘 :=
  ⟨fun z => hm ((onlyA p g h t).1 z),fun z => hp ((onlyB p g h t).1 z)⟩

end CNNA.PhaseCheck
