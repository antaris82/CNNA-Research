import HSpinClockDraft

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.PaperH
open Energy PolyId Zorn

local notation "K" => R175Scalar
local notation "V" => R175Coordinates
local notation "N" => OmegaNode TreeN.zero
local notation "Q" => p3edDiag

def area {S : Type} [Add S] [Mul S] [Neg S] (x y z w : Cliff.V4 S) : Cliff.Biv S :=
    Cliff.addB (Cliff.addB (r175Wedge y x) (r175Wedge z y))
        (Cliff.addB (r175Wedge w z) (r175Wedge x w))

def eight {S : Type} [Add S] (x : S) : S :=
    let y := (x+x)+(x+x)
    y+y

def mink {S : Type} [Add S] [Mul S] [Neg S] (u v : Cliff.V4 S) : S :=
    (u.y1*v.y1 + -(u.y2*v.y2)) + (-(u.y3*v.y3) + -(u.y4*v.y4))

local notation "P" => vv i0
local notation "R" => vv i1
local notation "O" => PE.zero
local notation "U" => (Cliff.V4.mk P R R O)
local notation "Y" => (Cliff.V4.mk P (-R) R O)
local notation "Z" => (Cliff.V4.mk P (-R) (-R) O)
local notation "W" => (Cliff.V4.mk P R (-R) O)

theorem spin_rectangle_cert :
    Cliff.checkB (area U Y Z W) ⟨O,O,-eight (R*R),O,O,O⟩ = true := by decide +kernel

theorem spin_backtrack_cert :
    Cliff.checkB (area U Y U Y) (Cliff.zeroB O) = true := by decide +kernel

variable (a t : K)
local notation "u" => (Cliff.V4.mk a t t (𝟘 : K))
local notation "y" => (Cliff.V4.mk a (-t) t (𝟘 : K))
local notation "z" => (Cliff.V4.mk a (-t) (-t) (𝟘 : K))
local notation "w" => (Cliff.V4.mk a t (-t) (𝟘 : K))

theorem spin_rectangle_area :
    area u y z w = ⟨𝟘,𝟘,-eight (t*t),𝟘,𝟘,𝟘⟩ :=
    Cliff.eqB_of_check (lookup [a,t]) spin_rectangle_cert

theorem spin_backtrack : area u y u y = Cliff.zeroB 𝟘 :=
    Cliff.eqB_of_check (lookup [a,t]) spin_backtrack_cert

theorem spin_same_edges :
    mink u y = a*a ∧ mink y z = a*a ∧ mink z w = a*a ∧ mink w u = a*a ∧ mink y u = a*a := by
    exact ⟨polyCheck_sound (lookup [a,t]) (show polyCheck (mink U Y) (P*P) = true by decide +kernel),
        polyCheck_sound (lookup [a,t]) (show polyCheck (mink Y Z) (P*P) = true by decide +kernel),
        polyCheck_sound (lookup [a,t]) (show polyCheck (mink Z W) (P*P) = true by decide +kernel),
        polyCheck_sound (lookup [a,t]) (show polyCheck (mink W U) (P*P) = true by decide +kernel),
        polyCheck_sound (lookup [a,t]) (show polyCheck (mink Y U) (P*P) = true by decide +kernel)⟩

theorem spin_same_shell :
    mink u u = mink y y ∧ mink u u = mink z z ∧ mink u u = mink w w ∧
    r175Dot u u = r175Dot y y ∧ r175Dot u u = r175Dot z z ∧ r175Dot u u = r175Dot w w := by
    simp only [mink,r175Dot,neg_mul_neg]
    exact ⟨True.intro,True.intro,True.intro,True.intro,True.intro,True.intro⟩

theorem spin_actual_preparations (p : N) (b : TreeN) (c : Child (r248Arity b)) (s : R248Word b) :
    let E := r175Embed p (p3fFrame4 p b c s)
    let T := p3ebVisibleAct p b (c::s)
    T (true,true) (E u) = E y ∧ T (false,true) (E u) = E z ∧ T (true,false) (E u) = E w := by
    dsimp only
    rw [p3ed_response_diagonal,p3ed_response_diagonal,p3ed_response_diagonal]
    have h : -(𝟘 : K) = 𝟘 := neg_zero
    change r175Embed _ _ ⟨a,-t,t,-𝟘⟩ = _ ∧ r175Embed _ _ ⟨a,-t,-t,𝟘⟩ = _ ∧
        r175Embed _ _ ⟨a,t,-t,-𝟘⟩ = _
    rw [h]
    exact ⟨rfl,rfl,rfl⟩

theorem spin_first_variations_differ (ht : t ≠ 𝟘) : area u y z w ≠ area u y u y := by
    intro h
    rw [spin_rectangle_area,spin_backtrack] at h
    have d := congrArg Cliff.Biv.b23 h
    change -eight (t*t) = 𝟘 at d
    have he (q : K) (hq : q+q=𝟘) : q=𝟘 :=
        r166Real_eq_neg_zero q (add_left_cancel (hq.trans (add_neg_cancel q).symm))
    have h1 : eight (t*t) = 𝟘 := by rw [← neg_neg (eight _),d,neg_zero]
    have h2 := he _ (he _ (he _ h1))
    exact ht ((omegaReal_square_eq_zero_iff t).mp h2)

end LocalStar.Rootless.PaperH
