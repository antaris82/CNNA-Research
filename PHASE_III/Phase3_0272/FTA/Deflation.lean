import Phase3_0272.FTA.Boundaries

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
namespace CNNA.WordPolar

section
variable {A : Type} [CRing A]

def horner (a : A) : List A → A → A
    | [], _ => a
    | c::cs, z => horner a cs z * z + c

def divided (a r : A) : List A → List A
    | [] => []
    | d::cs => horner a (d::cs) r :: divided a r cs

def factors (a : A) : List A → A → A
    | [], _ => a
    | r::rs, z => (z + -r) * factors a rs z

theorem divided_depth (a r : A) (cs : List A) :
        Word.depth (divided a r cs) = Word.depth cs := by
    induction cs with
    | nil => rfl
    | cons c cs ih => exact congrArg TreeN.succ ih

theorem divide_step (a z r : A) (c : A) (cs : List A) :
        horner a (c::cs) z = (z + -r)*horner a (divided a r cs) z + horner a (c::cs) r := by
    induction cs generalizing c with
    | nil =>
        change a*z+c = (z + -r)*a + (a*r+c)
        rw [right_distrib,neg_mul,mul_comm z a,mul_comm r a,add_assoc,
            ← add_assoc (-(a*r)),neg_add_cancel,zero_add]
    | cons d cs ih =>
        have h (u t v : A) : ((z + -r)*u + t)*z + v =
                (z + -r)*(u*z + t) + (t*r+v) := by
            rw [right_distrib, left_distrib, ← mul_assoc, add_assoc,
                add_assoc ((z + -r)*u*z), right_distrib z (-r) t, neg_mul,
                mul_comm r t, mul_comm z t, add_assoc (t*z),
                ← add_assoc (-(t*r)),neg_add_cancel,zero_add]
        change horner a (d::cs) z * z + c = (z+ -r)*
            (horner a (divided a r cs) z*z + horner a (d::cs) r) + (horner a (d::cs) r*r+c)
        rw [ih d]
        exact h _ _ _

def EveryRoot (a : A) := ∀ (c : A) (cs : List A), ∃ r, horner a (c::cs) r = 𝟘

def AllSplit (a : A) := ∀ cs : List A, ∃ rs : List A,
    Word.depth rs = Word.depth cs ∧ ∀ z, horner a cs z = factors a rs z

theorem one_to_all (a : A) (h : EveryRoot a) : AllSplit a := by
    intro cs
    suffices ∀ (n : TreeN) (xs : List A), Word.depth xs = n →
        ∃ rs : List A, Word.depth rs = Word.depth xs ∧
        ∀ z, horner a xs z = factors a rs z from this _ cs rfl
    intro n
    induction n with
    | nil =>
        intro xs he
        cases xs with
        | nil => exact ⟨[],rfl,fun _ => rfl⟩
        | cons d ds => cases he
    | cons t n ih =>
        intro xs he
        cases xs with
        | nil => cases he
        | cons c cs =>
            have hd : Word.depth cs = n := (List.cons.inj he).2
            obtain ⟨r,hr⟩ := h c cs
            obtain ⟨rs,hn,hp⟩ := ih (divided a r cs) ((divided_depth a r cs).trans hd)
            refine ⟨r::rs, congrArg TreeN.succ (hn.trans (divided_depth a r cs)), ?_⟩
            intro z
            rw [divide_step a z r c cs,hr,add_zero,hp]
            rfl

theorem all_to_one (a : A) (h : AllSplit a) : EveryRoot a := by
    intro c cs
    obtain ⟨rs,hn,hp⟩ := h (c::cs)
    cases rs with
    | nil => cases hn
    | cons r rs =>
        refine ⟨r,?_⟩
        rw [hp,factors,add_neg_cancel,zero_mul]
end

theorem degree_two_split (a b c : R) (ha : ApartW a) :
        let u := rinv a ha
        ∀ z, horner (real a) [real c,real b] z = factors (real a) [first a b c u,second a b c u] z := by
    intro u z
    change eval₂ (real a) (real b) (real c) z =
        (z + -first a b c u)*((z + -second a b c u)*real a)
    rw [witnessed a b c ha z,mul_comm (real a),mul_assoc]
end CNNA.WordPolar
