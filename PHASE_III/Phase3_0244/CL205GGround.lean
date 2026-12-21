import Phase3_0244.CL205GGenerator

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.PaperG.Dynamics

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar

variable {p : N} {g : FFLateralSite}
variable {f : Op p g → F} (hf : State f)

def gram (φ : Op p g → F) (x y : Op p g) := φ (prod (star x) y)

include hf

private theorem gram_symm (x y : Op p g) : gram f x y = gram f y x := by
    unfold gram
    rw [← hf.symm (prod (star x) y), star_prod, star_star]

private theorem gram_add (x y z : Op p g) :
    gram f (sum x y) z = gram f x z + gram f y z := by
    unfold gram
    rw [star_sum,sum_prod,hf.add]

private theorem gram_scale (r : F) (x y : Op p g) :
    gram f (scale r x) y = r * gram f x y := by
    unfold gram
    rw [star_scale,scale_prod,hf.hom]

theorem gram_null (x y : Op p g) (hx : gram f x x = 𝟘) : gram f x y = 𝟘 := by
    let r := gram f x y
    let b := gram f y y
    let z := sum (scale (-(b + 𝟙)) x) (scale r y)
    have hzx : gram f z x = r * r := by
        unfold z
        rw [gram_add hf,gram_scale hf,gram_scale hf,hx,mul_zero,zero_add,gram_symm hf y x]
    have hzy : gram f z y = -r := by
        unfold z
        rw [gram_add hf,gram_scale hf,gram_scale hf]
        change -(b + 𝟙) * r + r * b = -r
        rw [neg_mul,right_distrib,one_mul,mul_comm r b,neg_add,add_comm (-(b * r)),
            add_assoc,neg_add_cancel,add_zero]
    have hz : 𝟘 ≤ gram f z z := hf.pos z
    rw [show z = sum (scale (-(b + 𝟙)) x) (scale r y) from rfl, gram_add hf,gram_scale hf,
        gram_scale hf,gram_symm hf x,gram_symm hf y,hzx,hzy,neg_mul,mul_neg] at hz
    have hb : 𝟘 ≤ b + 𝟙 := by
        have h1 : (𝟘 : F) ≤ 𝟙 := TreeR.le_of_lt
            (TreeR.ofQ_lt_ofQ (show (𝟘 : QStar) < 𝟙 from TOField.zero_lt_one))
        have h := TreeR.add_le_add (hf.pos y) h1
        rw [zero_add] at h
        exact h
    have hr := omegaReal_square_nonneg r
    have ht := TreeR.mul_le_mul_of_nonneg_left hb hr
    rw [mul_zero] at ht
    have hh := TreeR.add_le_add ht hz
    rw [zero_add,← add_assoc,add_neg_cancel,zero_add] at hh
    exact (omegaReal_square_eq_zero_iff r).mp (TreeR.rnonneg_antisymm
        ((TreeR.nonneg_iff _).1 hr) ((TreeR.nonneg_iff _).1 hh))

local notation "P" => bottom p g
local notation "Q" => tail p g
local notation "I" => unit p g
local notation "U" => shift p g

theorem state_from_tail (h : f Q = 𝟘) : f = vac := by
    have left (a : Op p g) : f (prod Q a) = 𝟘 :=
        gram_null hf (star U) (prod (star U) a) h
    have first (a : Op p g) : f (prod P a) = f a := by
        have ha := congrArg (fun z => f (prod z a)) (bottom_tail p g)
        change f (prod (sum P Q) a) = f (prod I a) at ha
        rw [sum_prod,hf.add,left,add_zero] at ha
        exact ha
    have last (a : Op p g) : f (prod a P) = f a := by
        rw [← hf.symm (prod a P), star_prod,bottom_star,first,hf.symm]
    have hn : f P = 𝟙 := (first I).trans hf.norm
    funext a
    have e := congrArg f (bottom_sandwich a)
    rw [last,first,hf.hom,hn,mul_one] at e
    exact e

theorem ground_iff : Ground f ↔ f = vac := by
    constructor
    · intro h
      exact state_from_tail hf (ground_tail hf h)
    · intro he
      rw [he]
      exact vacuum_ground _ _

theorem single_probe_iff :
    f (prod (prod U (star U)) (clock p g)) ≤
    f (prod U (prod (clock p g) (star U))) ↔ Ground f := by
    constructor
    · intro hh
      change f (prod U (prod (star U) (clock p g))) ≤ _ at hh
      rw [clock_backward,prod_sum,hf.add] at hh
      have ht := TreeR.add_le_add_right (-(f (prod U (prod (clock p g) (star U))))) hh
      rw [add_assoc,add_neg_cancel,add_zero] at ht
      exact (ground_iff hf).mpr (state_from_tail hf (TreeR.le_antisymm ht (hf.pos (star U))))
    · intro h
      exact h (star U)

omit hf in
theorem character_bottom_zero (f : Op p g → F) (h : State f)
    (hm : ∀ a b, f (prod a b) = f a * f b) : f P = 𝟘 := by
    have hq : f Q = 𝟙 := by
        unfold tail
        rw [hm,mul_comm,← hm,shift_isometry,h.norm]
    have ha := congrArg f (bottom_tail p g)
    rw [h.add,hq,h.norm] at ha
    exact add_right_cancel (ha.trans (zero_add _).symm)

end LocalStar.Rootless.PaperG.Dynamics
