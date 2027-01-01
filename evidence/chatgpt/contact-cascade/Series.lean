import Propagation

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless Energy
namespace CNNA.Series
open CNNA.Cascade CNNA.Contact CNNA.TransferCheck
set_option maxHeartbeats 3000000
local notation "R" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ

def chain : List R → R × R → R × R
    | [], z => z
    | a :: xs, z => boost a (chain xs z)

def parameters : List R → R × R
    | [] => (𝟙,𝟘)
    | a :: xs =>
        let t := parameters xs
        (t.1+a*t.2,t.2+a*t.1)

def action (q : R × R) (x y : R) :=
    (q.1*x + -(q.2*y),q.1*y + -(q.2*x))

open LocalStar.PolyId
local notation "u" => PE.var o
local notation "v" => PE.var (s o)
local notation "r" => PE.var (s (s o))
local notation "j" => PE.var (s (s (s o)))
local notation "k" => PE.var (s (s (s (s o))))

theorem series (xs : List R) (a b : R) : chain xs (a,b) = action (parameters xs) a b := by
    induction xs with
    | nil =>
        simp only [chain,parameters,action,one_mul,zero_mul,neg_zero,add_zero]
    | cons t xs ih =>
        rw [chain,ih,parameters]
        have e : polyCheck ((u*j + -(v*k)) + -(r*(u*k + -(v*j))))
            ((u+r*v)*j + -((v+r*u)*k)) = true := by decide +kernel
        exact Prod.ext (polyCheck_sound (ρ := lookup [(parameters xs).1,(parameters xs).2,t,a,b]) e)
            (polyCheck_sound (ρ := lookup [(parameters xs).1,(parameters xs).2,t,b,a]) e)

theorem fractionStep (xs : List R) (t q : R) (h : (parameters xs).2 = q*(parameters xs).1) :
    (parameters (t::xs)).1 = (𝟙+t*q)*(parameters xs).1 ∧
    (parameters (t::xs)).2 = (t+q)*(parameters xs).1 := by
    simp only [parameters,h,right_distrib,one_mul,mul_assoc]
    exact ⟨True.intro,add_comm _ _⟩

theorem subunit (t x y : R) :
    (x+t*y)*(x+t*y) + -((y+t*x)*(y+t*x)) =
    (𝟙 + -(t*t))*(x*x + -(y*y)) := by
    have e : polyCheck ((u+r*v)*(u+r*v) + -((v+r*u)*(v+r*u)))
        ((PE.one + -(r*r))*(u*u + -(v*v))) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [x,y,t]) e

theorem positive (xs : List R) (h : ∀ t ∈ xs, (𝟘 : R) < 𝟙 + -(t*t)) :
    let q := parameters xs
    (𝟘 : R) < q.1*q.1 + -(q.2*q.2) := by
    induction xs with
    | nil =>
        simp only [parameters,one_mul,zero_mul,neg_zero,add_zero]
        exact TreeR.zero_lt_one
    | cons t xs ih =>
        dsimp only [parameters]
        rw [subunit]
        exact TreeR.mul_pos (h t List.mem_cons_self) (ih (fun z hz => h z (List.mem_cons_of_mem _ hz)))

end CNNA.Series
