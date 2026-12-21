import SingleDark
import Phase3_0212.C109Main
import Rootless_Global.G717HaarRegionalDynamics

open CSR CRing TField TreeR ListOps
namespace LocalStar.Rootless.OneOrbit
open SingleDark PolyId

local notation "F" => TreeR QStar
local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "I" => OmegaHaarAnchorIndex
local notation "C" => r173RotationCoord
local notation "M" => r173RotationMul
local notation "P" => r240Powers
local notation "Q" => ffFoilAdjacentCoord
local notation "s" => TreeN.succ
local notation "U" => omegaHaarCompletion_responseIterate
local notation "B" => omegaHaarCompletion_pair

def steps (a d : I) : TreeN → List (I × I)
    | [] => []
    | _ :: n => (a,d) :: steps a d n

theorem allowed (a d : I) (R : R185Region) (ha : R a) (hd : R d) (n : TreeN) :
        r186HistoryAllowed R (steps a d n) := by
    induction n with
    | nil =>
        intro v hv
        exact False.elim hv
    | cons u n ih =>
        intro v hv
        rcases hv with h | h
        · cases h
          exact ⟨ha,hd⟩
        · exact ih v h

theorem evaluation (p : N) (a d : I) (n : TreeN) (x : H p) :
        r181ResponseEval p (r186HistoryExpr (steps a d n)) x = U p a d n x := by
    induction n with
    | nil => rfl
    | cons u n ih =>
        cases u
        change r181ResponseEval p (r186ReflectionExpr a) (r181ResponseEval p (r186ReflectionExpr d)
            (r181ResponseEval p (r186HistoryExpr (steps a d n)) x)) = _
        rw [ih,r186ReflectionExpr_eval,r186ReflectionExpr_eval]
        rfl

theorem same_process (p : N) (b : TreeN) (c : Child (r248Arity b)) (n : TreeN)
        (z : C) (y : H p) (R : R185Region) (ha : R (r249Base p b))
        (hd : R (r249Deep p b (s b) [c])) (A : R181ResponseAlgebra p)
        (hA : r185RegionAlgebra p (r186RegionComplement R) A) :
        let a := r249Base p b
        let d := r249Deep p b (s b) [c]
        let x := ffFoilAdjacentChart p b c z.1 z.2
        let t := U p a d n
        r185RegionAlgebra p R (r186HistoryAlgebra p (steps a d n)) ∧
        ffFoilAdjacentRead p b c (t x) = orbit b n z ∧
        B p (t x) (t y) = B p x y ∧
        r185VectorState p (t x) A = r185VectorState p x A ∧
        ∀ D : R181ResponseAlgebra p, r185RegionAlgebra p R D →
            r185RegionAlgebra p R (r186HistoryHeisenberg p (steps a d n) D) ∧
            r185VectorState p (t x) D = r185VectorState p x (r186HistoryHeisenberg p (steps a d n) D) := by
    let a := r249Base p b
    let d := r249Deep p b (s b) [c]
    let x := ffFoilAdjacentChart p b c z.1 z.2
    have h := allowed a d R ha hd n
    refine ⟨r186HistoryAlgebra_local p R _ h,ff_foil_adjacent_actual_read p b c n z.1 z.2,
        omegaHaarCompletion_responseIterate_pair p a d n x y,?_,?_⟩
    · have he := r186History_disjoint_state p R _ h A hA x
      rw [evaluation] at he
      exact he
    · intro D hD
      have he := r186History_state_covariance p (steps a d n) D x
      rw [evaluation] at he
      exact ⟨r186HistoryHeisenberg_local p R _ h D hD,he⟩

def doubled (b n : TreeN) (z : C) : C := M (orbit b n z) (orbit b n z)

def lag (b h : TreeN) : C := M (P (Q b) h) (P (Q b) h)

def contrast (g : FFLateralSite) (b : TreeN) (c : Child (r248Arity b))
        (f a n : TreeN) (z : C) : F :=
    reading g b c f a n z false + -(reading g b c f a n z true)

private theorem diff (x y r : F) (hr : r+r = 𝟙) :
        ((x+y)*(x+y))*r + -(((x+ -y)*(x+ -y))*r) = y*x+x*y := by
    let u := PE.var TreeN.zero
    let v := PE.var TreeN.one
    let t := PE.var TreeN.two
    have hc : polyCheck (((u+v)*(u+v))*t + -(((u+ -v)*(u+ -v))*t))
        ((v*u+u*v)*(t+t)) = true := by decide +kernel
    have he : ((x+y)*(x+y))*r + -(((x+ -y)*(x+ -y))*r) = (y*x+x*y)*(r+r) :=
        polyCheck_sound (lookup [x,y,r]) hc
    rw [hr,mul_one] at he
    exact he

theorem contrast_eq (g : FFLateralSite) (hg : g.arity = TreeN.zero)
        (b : TreeN) (c : Child (r248Arity b)) (f a n : TreeN) (z : C) :
        contrast g b c f a n z = (doubled b n z).2 := by
    let p := ffFoilFeederAnchor g
    let v := orbit b n z
    have hstep := ff_foil_adjacent_actual_iterate p b c n z.1 z.2
    dsimp only at hstep
    unfold contrast reading
    dsimp only
    rw [hstep]
    change omegaHaarCompletion_energy p (omegaHaarCompletion_reminimize p (ffDRPRegisterCut g false)
        (c109State g b f a c v.1 v.2)) +
        -(omegaHaarCompletion_energy p (omegaHaarCompletion_reminimize p (ffDRPRegisterCut g true)
        (c109State g b f a c v.1 v.2))) = _
    obtain ⟨hl,hr⟩ := c109_feeder_register_energies g hg b f a c v.1 v.2
    rw [hl,hr]
    exact diff v.1 v.2 c109Half c109_half_double

theorem shifted (b n h : TreeN) (z : C) :
        doubled b (h+n) z = M (lag b h) (doubled b n z) := by
    unfold doubled orbit lag
    rw [power_add, r173Rotation_mul_assoc (P (Q b) h) (P (Q b) n) z, square_product]

theorem lag_unit (b h : TreeN) : r173RotationUnit (lag b h) := by
    have hu := c109_powers_unit (Q b) (cr1aef_unit b) h
    exact r173Rotation_mul_unit _ _ hu hu

theorem lag_visible (b h : TreeN) : (lag b (s h)).2 ≠ 𝟘 := by
    intro hz
    let w := lag b (s h)
    have hu := lag_unit b (s h)
    change w.1*w.1 + w.2*w.2 = 𝟙 at hu
    change w.2 = 𝟘 at hz
    rw [hz,zero_mul,add_zero] at hu
    apply cr1aef_no_positive_return b ((h+s h)+(s h+s h))
    change (P (Q b) ((s h+s h)+(s h+s h))).1 = 𝟙
    rw [power_add,power_add]
    change w.1*w.1 + -(w.2*w.2) = 𝟙
    rw [hz,zero_mul,neg_zero,add_zero,hu]

private theorem recurrence_aux (u v : C) (hu : r173RotationUnit u) :
        (M u (M u v)).2 + v.2 = (u.1+u.1)*(M u v).2 := by
    let a := PE.var TreeN.zero
    let b := PE.var TreeN.one
    let x := PE.var TreeN.two
    let y := PE.var (s TreeN.two)
    have hc : polyCheck ((b*(a*x + -(b*y))+a*(b*x+a*y)) + (a*a+b*b)*y)
        ((a+a)*(b*x+a*y)) = true := by decide +kernel
    have he : (M u (M u v)).2 + r173RotationNorm u * v.2 = (u.1+u.1)*(M u v).2 :=
        polyCheck_sound (lookup [u.1,u.2,v.1,v.2]) hc
    change r173RotationNorm u = 𝟙 at hu
    rw [hu,one_mul] at he
    exact he

theorem stored_wave (g : FFLateralSite) (hg : g.arity = TreeN.zero)
        (b : TreeN) (c : Child (r248Arity b)) (f a n h : TreeN) (z : C) :
        let D := fun j => contrast g b c f a j z
        D (h+(h+n)) + D n = ((lag b h).1+(lag b h).1)*D (h+n) := by
    dsimp only
    rw [contrast_eq g hg,contrast_eq g hg,contrast_eq g hg,shifted,shifted]
    exact recurrence_aux _ _ (lag_unit b h)

theorem delay_read (g : FFLateralSite) (hg : g.arity = TreeN.zero)
        (b : TreeN) (c : Child (r248Arity b)) (f a n h : TreeN) (z : C) :
        contrast g b c f a (h+n) z =
            (lag b h).2*(doubled b n z).1 + (lag b h).1*contrast g b c f a n z := by
    rw [contrast_eq g hg,contrast_eq g hg,shifted]
    rfl

theorem two_times (g : FFLateralSite) (hg : g.arity = TreeN.zero)
        (b : TreeN) (c : Child (r248Arity b)) (f a n h : TreeN) (z w : C)
        (h₀ : contrast g b c f a n z = contrast g b c f a n w)
        (h₁ : contrast g b c f a (s h+n) z = contrast g b c f a (s h+n) w) :
        doubled b n z = doubled b n w := by
    rw [delay_read g hg,delay_read g hg b c f a n (s h) w,h₀] at h₁
    rw [contrast_eq g hg,contrast_eq g hg] at h₀
    have he := add_right_cancel h₁
    apply Prod.ext _ h₀
    apply TreeR.eq_of_not_not_eq
    intro hn
    have hn' : (doubled b n z).1 + -(doubled b n w).1 ≠ 𝟘 := by
        intro heq
        exact hn (add_right_cancel (heq.trans (add_neg_cancel _).symm))
    apply TreeR.mul_ne_zero' (lag_visible b h) hn'
    rw [left_distrib,mul_neg,he,add_neg_cancel]

theorem all_later (g : FFLateralSite) (hg : g.arity = TreeN.zero)
        (b : TreeN) (c : Child (r248Arity b)) (f a n h : TreeN) (z w : C)
        (h₀ : contrast g b c f a n z = contrast g b c f a n w)
        (h₁ : contrast g b c f a (s h+n) z = contrast g b c f a (s h+n) w)
        (j f' a' : TreeN) :
        contrast g b c f' a' (j+n) z = contrast g b c f' a' (j+n) w := by
    rw [contrast_eq g hg,contrast_eq g hg,shifted,shifted,two_times g hg b c f a n h z w h₀ h₁]

end LocalStar.Rootless.OneOrbit

#print axioms LocalStar.Rootless.OneOrbit.same_process
#print axioms LocalStar.Rootless.OneOrbit.contrast_eq
#print axioms LocalStar.Rootless.OneOrbit.lag_visible
#print axioms LocalStar.Rootless.OneOrbit.stored_wave
#print axioms LocalStar.Rootless.OneOrbit.delay_read
#print axioms LocalStar.Rootless.OneOrbit.two_times
#print axioms LocalStar.Rootless.OneOrbit.all_later
#print axioms LocalStar.Rootless.OneOrbit.allowed
#print axioms LocalStar.Rootless.OneOrbit.evaluation
#print axioms LocalStar.Rootless.OneOrbit.shifted
#print axioms LocalStar.Rootless.OneOrbit.lag_unit
