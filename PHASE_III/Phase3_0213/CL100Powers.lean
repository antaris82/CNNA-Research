import Phase3_0212.C99Carrier
-- CL-100 (claim bd0a529ccd3a4c3f9dbb5148a46e0129): accepted candidate file candidates/CL-100/bd0a529ccd3a4c3f9dbb5148a46e0129/CL100Powers.lean, body verbatim; integrated as native module Phase3_0213.CL100Powers; intra-candidate import lines renamed to integrated module names.

open CSR CRing TField TOField TreeR ListOps LocalStar.PolyId
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "C" => ffMCSiblingChart
local notation "T" => omegaHaarCompletion_scale
local notation "P" => omegaHaarCompletion_reminimize

def c100Step {ι : Type} (L : List ι) (q : QStar) (f : ι → QStar) (j : ι) : QStar :=
    f j + -(q*sumL L f)

def c100Pow (c : QStar) (n : TreeN) : QStar :=
    UnaryPath.iterate (fun x => c*x) n 𝟙

theorem c100_pow_succ (c : QStar) (n : TreeN) :
    c100Pow c (TreeN.succ n) = c*c100Pow c n := rfl

def c100Mode {ι : Type} (f : ι → QStar) (m b : QStar) (j : ι) : QStar :=
    f j + (b + -𝟙)*m

private theorem c100_mode_poly (f q r m b : QStar) :
    (f + (b + -𝟙)*m) + -(q*(r*m + r*((b + -𝟙)*m))) =
        f + (((𝟙 + -(q*r))*b) + -𝟙)*m := by
    let x := PE.var TreeN.zero
    let u := PE.var (TreeN.succ TreeN.zero)
    let v := PE.var (TreeN.succ (TreeN.succ TreeN.zero))
    let a := PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))
    let b' := PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))
    have hc : polyCheck ((x+(b'+ -PE.one)*a) + -(u*(v*a+v*((b'+ -PE.one)*a))))
        (x+(((PE.one+ -(u*v))*b')+ -PE.one)*a) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [f,q,r,m,b]) hc

theorem c100_step_mode {ι : Type} (L : List ι) (q m b : QStar) (f : ι → QStar)
    (hs : sumL L f = c99Count L*m) :
    c100Step L q (c100Mode f m b) = c100Mode f m ((𝟙 + -(q*c99Count L))*b) := by
    funext j
    unfold c100Step c100Mode
    rw [sumL_add, c99_sum_const, hs]
    exact c100_mode_poly _ _ _ _ _

theorem c100_iterate {ι : Type} (L : List ι) (q m : QStar) (f : ι → QStar)
    (hs : sumL L f = c99Count L*m) (n : TreeN) :
    UnaryPath.iterate (c100Step L q) n f = c100Mode f m
        (c100Pow (𝟙 + -(q*c99Count L)) n) := by
    induction n with
    | nil =>
        funext j
        change f j = f j + (𝟙 + -𝟙)*m
        rw [add_neg_cancel, zero_mul, add_zero]
    | cons u n ih =>
        cases u
        change c100Step L q (UnaryPath.iterate (c100Step L q) n f) = _
        rw [ih, c100_step_mode L q m _ f hs]
        rfl

private theorem c100_split_poly (f m b : QStar) :
    f + (b + -𝟙)*m = (f + -m) + b*m := by
    rw [right_distrib, neg_mul, one_mul, add_comm (b*m), ← add_assoc]

theorem c100_iterate_split {ι : Type} (L : List ι) (q : QStar) (f : ι → QStar)
    (hr : c99Count L ≠ 𝟘) (n : TreeN) (j : ι) :
    let m := inv (c99Count L)*sumL L f
    UnaryPath.iterate (c100Step L q) n f j =
        (f j + -m) + (c100Pow (𝟙 + -(q*c99Count L)) n)*m := by
    dsimp only
    let m := inv (c99Count L)*sumL L f
    have hs : sumL L f = c99Count L*m := by
        change sumL L f = c99Count L*(inv (c99Count L)*sumL L f)
        rw [← mul_assoc, LocalStar.mul_inv_self hr, one_mul]
    rw [c100_iterate L q m f hs n]
    exact c100_split_poly _ _ _

theorem c100_contrast_fixed {ι : Type} (L : List ι) (q : QStar) (f : ι → QStar)
    (hs : sumL L f = 𝟘) (n : TreeN) :
    UnaryPath.iterate (c100Step L q) n f = f := by
    rw [c100_iterate L q 𝟘 f (by rw [mul_zero, hs]) n]
    funext j
    unfold c100Mode
    rw [mul_zero, add_zero]

private theorem c100_scale_poly (p q f s : QStar) :
    (p*p)*((q*q)*q*(p*f + -s)) = ((p*q)*(p*q))*(q*(p*f + -s)) := by
    let a := PE.var TreeN.zero
    let b := PE.var TreeN.one
    let c := PE.var (TreeN.succ TreeN.one)
    let d := PE.var (TreeN.succ (TreeN.succ TreeN.one))
    have hc : polyCheck ((a*a)*((b*b)*b*(a*c + -d))) (((a*b)*(a*b))*(b*(a*c + -d))) = true := by
        decide +kernel
    exact polyCheck_sound (ρ := lookup [p,q,f,s]) hc

theorem c100_scaled_row (k : TreeN) (L : List (Child (r248Arity k))) (hL : NodupL L)
    (f : Child (r248Arity k) → QStar) (j : Child (r248Arity k)) (hj : InL j L) :
    (r249P k*r249P k) * ffEWRecordRow k L f j = c100Step L (inv (r249P k)) f j := by
    unfold ffEWRecordRow
    rw [ff_mc_sibling_compression_row k L hL j hj f, c100_scale_poly]
    have hp : r249P k ≠ 𝟘 := omegaNoteArity_ne_zero (TreeN.succ k)
    rw [LocalStar.mul_inv_self hp, one_mul, one_mul, left_distrib, ← mul_assoc, mul_comm (inv (r249P k)),
        LocalStar.mul_inv_self hp, one_mul, mul_neg]
    rfl

def c100ActualStep (o : N) (k : TreeN) (L : List (Child (r248Arity k))) (x : H o) : H o :=
    T o (ofQ (r249P k*r249P k)) (P o (r249Base o k) (ffMCSiblingSum o k L x))

theorem c100_actual_row (o : N) (k : TreeN) (L : List (Child (r248Arity k))) (hL : NodupL L)
    (f : Child (r248Arity k) → QStar) :
    c100ActualStep o k L (C o k L f) = C o k L (c100Step L (inv (r249P k)) f) := by
    unfold c100ActualStep
    rw [ff_mc_sibling_chart_compression, c99_chart_scale]
    exact c99_chart_congr o k L (fun j hj => c100_scaled_row k L hL f j hj)

theorem c100_actual_iterate (o : N) (k : TreeN) (L : List (Child (r248Arity k))) (hL : NodupL L)
    (f : Child (r248Arity k) → QStar) (n : TreeN) :
    UnaryPath.iterate (c100ActualStep o k L) n (C o k L f) =
        C o k L (UnaryPath.iterate (c100Step L (inv (r249P k))) n f) := by
    induction n with
    | nil => rfl
    | cons u n ih =>
        cases u
        change c100ActualStep o k L (UnaryPath.iterate (c100ActualStep o k L) n (C o k L f)) =
          C o k L (c100Step L (inv (r249P k)) (UnaryPath.iterate (c100Step L (inv (r249P k))) n f))
        rw [ih, c100_actual_row o k L hL]

theorem c100_actual_powers (o : N) (k : TreeN) (L : List (Child (r248Arity k))) (hL : NodupL L)
    (f : Child (r248Arity k) → QStar) (hr : c99Count L ≠ 𝟘) (n : TreeN) :
    let m := inv (c99Count L)*sumL L f
    UnaryPath.iterate (c100ActualStep o k L) n (C o k L f) =
        C o k L (fun j => (f j + -m) + c100Pow (𝟙 + -(inv (r249P k)*c99Count L)) n*m) := by
    dsimp only
    rw [c100_actual_iterate o k L hL]
    exact c99_chart_congr o k L (fun j _ => c100_iterate_split L _ f hr n j)

end LocalStar.Rootless
