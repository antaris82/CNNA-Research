import Phase3_0212.CL104Outlet
import Phase3_0184.GenesisDRPProtectedBridge
import Phase3_0183.GenesisDRPTwoChannel
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open PolyId
namespace CNNA.Joint
local notation "R" => TreeR QStar
local notation "N" => OmegaNode TreeN.zero
local notation "o" => TreeN.zero
local notation "E" => omegaHaarCompletion_energy
local notation "X" => PE.var TreeN.zero
local notation "Y" => PE.var (TreeN.succ TreeN.zero)
set_option maxHeartbeats 3000000

def half : R := ofQ (inv (𝟙 + 𝟙 : QStar))

theorem halves : half + half = 𝟙 := by
  unfold half
  have h : (𝟙 + 𝟙 : QStar) ≠ 𝟘 := ne_zero_of_pos (lt_trans zero_lt_one (lt_add_of_pos_right zero_lt_one))
  rw [← ofQ_add, ← one_mul (inv (𝟙 + 𝟙 : QStar)), ← right_distrib, mul_inv_cancel' h]
  rfl

theorem split (x : R) : x*half+x*half=x := by rw [← left_distrib,halves,mul_one]

theorem sum (a d : R) :
    a*a*(𝟙+𝟙)+d*d*(𝟙+𝟙) = (a+d)*(a+d)+(a + -d)*(a + -d) := by
  have h : polyCheck (X*X*(PE.one+PE.one)+Y*Y*(PE.one+PE.one))
      ((X+Y)*(X+Y)+(X + -Y)*(X + -Y)) = true := by decide +kernel
  exact polyCheck_sound (ρ := lookup [a,d]) h

theorem factor (a d : R) :
    ((a+d)*(a+d)+ -((a + -d)*(a + -d))) =
    (a*d)*(𝟙+𝟙)*(𝟙+𝟙) := by
  have h : polyCheck ((X+Y)*(X+Y)+ -((X + -Y)*(X + -Y)))
    ((X*Y)*(PE.one+PE.one)*(PE.one+PE.one)) = true := by decide +kernel
  exact polyCheck_sound (ρ := lookup [a,d]) h

def output (p : N) (g : FFLateralSite) (f n : TreeN) (x y : R) (i : Bool) : R :=
  E p (omegaHaarCompletion_reminimize p (ffDRPRegisterCut g i)
    (cnnaMemory_iter p (ffDRPProtectedRound p g f) (TreeN.succ n) (ffDRPBank p g o [x,y])))

theorem two (p : N) (g : FFLateralSite) (hg : g.arity = o) (f n : TreeN) (a d : R) :
    output p g f n (a+d) (a + -d) false = a*a*(𝟙+𝟙) ∧
    output p g f n (a+d) (a + -d) true = d*d*(𝟙+𝟙) :=
  ff_drp_forever_fixed_energy p g hg f a d n

theorem cancel {a d : R} (ha : a ≠ 𝟘) (h : a*d=𝟘) : d=𝟘 := by
  apply TreeR.eq_of_not_apart
  intro hd
  exact TreeR.mul_ne_zero' ha (TreeR.ne_of_apart hd) h

theorem nz {a : R} (h : 𝟘 < a*a*(𝟙+𝟙)) : a ≠ 𝟘 := by
  intro e
  rw [e,zero_mul,zero_mul] at h
  exact TreeR.lt_irrefl _ h

def single (v : Bool → R) : Prop :=
  (𝟘 < v false ∧ v true = 𝟘) ∨ (𝟘 < v true ∧ v false = 𝟘)

theorem criterion (p : N) (g : FFLateralSite) (hg : g.arity = o) (f n : TreeN)
    (x y : R) (hp : 𝟘 < x*x+y*y) :
    single (output p g f n x y) ↔ x*x = y*y := by
  let a := x*half+y*half
  let d := x*half + -(y*half)
  have ex : a+d=x := by
    unfold a d
    rw [add_add_add_comm,add_neg_cancel,add_zero,split]
  have ey : a + -d=y := by
    unfold a d
    rw [neg_add,neg_neg,add_add_add_comm,add_neg_cancel,zero_add,split]
  have e := two p g hg f n a d
  have t := sum a d
  have z := factor a d
  rw [ex,ey] at e t z
  rw [← t] at hp
  unfold single
  rw [e.1,e.2]
  have pos := TreeR.add_lt_add_right (𝟙 : R) TreeR.zero_lt_one
  rw [zero_add] at pos
  have hn : (𝟙+𝟙 : R) ≠ 𝟘 := TreeR.ne_of_apart (Or.inr (TreeR.lt_trans TreeR.zero_lt_one pos))
  have root : ∀ u : R, u*u*(𝟙+𝟙)=𝟘 → u=𝟘 := by
    intro u hu
    apply TreeR.eq_of_not_apart
    intro h
    exact TreeR.mul_ne_zero' (TreeR.mul_ne_zero' (TreeR.ne_of_apart h) (TreeR.ne_of_apart h)) hn hu
  constructor
  · intro h
    have ad : a*d=𝟘 := by
      cases h with
      | inl l => rw [root _ l.2,mul_zero]
      | inr r => rw [root _ r.2,zero_mul]
    rw [ad,zero_mul,zero_mul] at z
    have u := congrArg (fun w : R => w + y*y) z
    rwa [add_assoc,neg_add_cancel,add_zero,zero_add] at u
  · intro h
    rw [h,add_neg_cancel] at z
    have ad : a*d=𝟘 := by
      rw [mul_comm _ (𝟙+𝟙)] at z
      have u := cancel hn z.symm
      rw [mul_comm] at u
      exact cancel hn u
    cases TreeR.lt_cotrans (a*a*(𝟙+𝟙)) hp with
    | inl l => exact Or.inl ⟨l,by rw [cancel (nz l) ad,zero_mul,zero_mul]⟩
    | inr r =>
      have u := TreeR.add_lt_add_right (-(a*a*(𝟙+𝟙))) r
      rw [add_neg_cancel,add_comm (a*a*(𝟙+𝟙)) (d*d*(𝟙+𝟙)),add_assoc,add_neg_cancel,add_zero] at u
      rw [mul_comm] at ad
      exact Or.inr ⟨u,by rw [cancel (nz u) ad,zero_mul,zero_mul]⟩

theorem transport (p : N) (g : FFLateralSite) (x y : R) :
    ffLateralLimit p g false (omegaHaarCompletion_add p
      (omegaHaarCompletion_scale p x (ffLateralOut p g o))
      (omegaHaarCompletion_scale p y (ffLateralOut p g (TreeN.succ o)))) =
    ffDRPBank p g o [x,y] := by
  rw [ff_lateral_limit_add,ff_lateral_limit_scale,ff_lateral_limit_scale,
    (ff_lateral_limit_arrows p g o).2.1,(ff_lateral_limit_arrows p g (TreeN.succ o)).2.1,
    ffDRPBank,ffDRPBank,ffDRPBank,omegaHaarCompletion_add_zero]

theorem budget (p : N) (g : FFLateralSite) (hg : g.arity = o) (f n : TreeN) (x y : R) :
    output p g f n x y false + output p g f n x y true =
      E p (ffDRPBank p g o [x,y]) := by
  let a := x*half+y*half
  let d := x*half + -(y*half)
  have ex : a+d=x := by
    unfold a d
    rw [add_add_add_comm,add_neg_cancel,add_zero,split]
  have ey : a + -d=y := by
    unfold a d
    rw [neg_add,neg_neg,add_add_add_comm,add_neg_cancel,zero_add,split]
  have e := two p g hg f n a d
  rw [ex,ey] at e
  rw [e.1,e.2,sum,ex,ey,ff_drp_bank_energy,ffDRPSquareSum,ffDRPSquareSum,ffDRPSquareSum,add_zero]

theorem phases (p : N) (g : FFLateralSite) (hg : g.arity = o) (f n : TreeN) (x : R) :
    output p g f n x x true = 𝟘 ∧ output p g f n x (-x) false = 𝟘 := by
  have a := (two p g hg f n x 𝟘).2
  have d := (two p g hg f n 𝟘 x).1
  rw [neg_zero,add_zero,zero_mul,zero_mul] at a
  rw [zero_add,zero_add,zero_mul,zero_mul] at d
  exact ⟨a,d⟩

theorem symmetry {S : Type} (step swap : S → S) (v : S → Bool → R)
    (comm : ∀ x, swap (step x) = step (swap x))
    (cov : ∀ x, v (swap x) false = v x true)
    (x : S) (fix : swap x = x) (n : TreeN) :
    ¬ single (v (UnaryPath.iterate step n x)) := by
  have t : swap (UnaryPath.iterate step n x) = UnaryPath.iterate step n x := by
    induction n with
    | nil => exact fix
    | cons k m ih =>
      cases k
      change swap (step (UnaryPath.iterate step m x)) = step (UnaryPath.iterate step m x)
      rw [comm,ih]
  have e := cov (UnaryPath.iterate step n x)
  rw [t] at e
  unfold single
  rw [e]
  intro h
  cases h with
  | inl a | inr a =>
    have u := a.1
    rw [a.2] at u
    exact TreeR.lt_irrefl _ u

theorem evenAdditive (u : R → R) (add : ∀ a b, u (a+b) = u a + u b)
    (even : ∀ a, u (-a) = u a) (x : R) : u x = 𝟘 := by
  have t := add 𝟘 𝟘
  rw [zero_add] at t
  have z := congrArg (fun r : R => r + -(u 𝟘)) t
  rw [add_neg_cancel,add_assoc,add_neg_cancel,add_zero] at z
  have v := add x (-x)
  rw [add_neg_cancel,← z,even] at v
  have w := congrArg (fun r : R => r * half) v
  rw [zero_mul,right_distrib,split] at w
  exact w.symm

end CNNA.Joint
