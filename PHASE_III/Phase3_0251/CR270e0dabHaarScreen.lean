import Phase3_0220.CL218StarCompression

open CSR CRing TField TOField TreeR ListOps LocalStar LocalStar.Rootless PolyId
open LocalStar.Rootless.StarCompression
namespace CNNA.HaarScreen

local notation "o" => TreeN.zero
local notation "k" => TreeN.one
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "Z" => omegaHaarCompletion_zero
local notation "C" => Child (r248Arity k)
local notation "e" => UnitChild.only
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

def c₀ : C := Child.zeroC e (s k)
def c₁ : C := Child.shift e (Child.zeroC e k)
def c₂ : C := Child.last e (s k)

theorem enum : Child.enum (r248Arity k) = [c₀,c₁,c₂] := rfl
theorem n01 : c₀ ≠ c₁ := fun h => TreeN.succ_ne_zero o (congrArg Child.idx h.symm)
theorem n02 : c₀ ≠ c₂ := fun h => TreeN.succ_ne_zero k (congrArg Child.idx h.symm)
theorem n12 : c₁ ≠ c₂ := fun h => TreeN.succ_ne_zero o
    (TreeN.succ_injective (congrArg Child.idx h.symm))

def root := r84C_sqrtR (ofQ (inv (r249P k)))
def half : F := ofQ (inv (r249M k))
def three : F := ofQ (r249P k)

theorem half_sum : half + half = 𝟙 := by
    unfold half
    rw [← ofQ_add,← ofQ_one]
    apply congrArg ofQ
    exact of_decide_eq_true (inst := decEqK _ _) rfl

theorem three_eq : three = 𝟙+𝟙+𝟙 := by
    unfold three
    rw [← ofQ_one,← ofQ_add,← ofQ_add]
    apply congrArg ofQ
    exact of_decide_eq_true (inst := decEqK _ _) rfl

theorem normalized : root*root*three = 𝟙 := by
    have hp : (𝟘 : QStar) < r249P k := TOField.natCast_pos (TreeN.zero_lt_succ (s k))
    have hn : (𝟘 : F) ≤ ofQ (inv (r249P k)) := by
        rw [← ofQ_zero]
        exact ofQ_le_ofQ (TOField.le_of_lt (TOField.inv_pos hp))
    unfold root three
    rw [r84C_sqrtR_square _ hn,← ofQ_mul,inv_mul_cancel' (LocalStar.ne_zero_of_pos hp),ofQ_one]

variable (p : N)
local notation "V" => ffMCSibV p k

def axisX := V c₀
def axisY := S p root (D p (V c₁) (V c₂))
def put (x y : F) : H p := A p (S p x (axisX p)) (S p y (axisY p))
def readX (z : H p) := B p (axisX p) z
def readY (z : H p) := B p (axisY p) z

theorem axisXX : B p (axisX p) (axisX p) = 𝟙 := r249_eval_unit p k [] c₀
theorem axisXY : B p (axisX p) (axisY p) = 𝟘 := by
    unfold axisX axisY
    rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_difference_right,
        ff_ew_sibling_visible_gram p k c₀ c₁ n01,ff_ew_sibling_visible_gram p k c₀ c₂ n02,
        add_neg_cancel,mul_zero]

theorem axisYX : B p (axisY p) (axisX p) = 𝟘 :=
    (omegaHaarCompletion_pair_comm _ _ _).trans (axisXY p)

theorem axisYY : B p (axisY p) (axisY p) = 𝟙 := by
    unfold axisY
    rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_difference_right,ff_ew_sibling_visible_gram p k c₁ c₂ n12,
        ff_ew_sibling_visible_gram p k c₂ c₁ n12.symm,r249_eval_unit,r249_eval_unit,ofQ_neg,
        ← mul_assoc,neg_neg,neg_add,neg_neg,neg_neg]
    change root * root * (𝟙 + half + (half + 𝟙)) = 𝟙
    rw [← add_assoc,add_assoc 𝟙 half half,half_sum,← three_eq,normalized]

theorem read_put (x y : F) : readX p (put p x y) = x ∧ readY p (put p x y) = y := by
    unfold readX readY put
    simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        axisXX,axisXY,axisYX,axisYY,mul_one,mul_zero,add_zero,zero_add]
    exact ⟨True.intro,True.intro⟩

theorem gram (x y u v : F) : B p (put p x y) (put p u v) = x*u+y*v := by
    have hr := read_put p u v
    unfold readX readY at hr
    change B p (A p (S p x (axisX p)) (S p y (axisY p))) (put p u v) = _
    rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
        omegaHaarCompletion_pair_scale_left,hr.1,hr.2]

def modes (x y : F) (i : C) : F :=
    if i = c₀ then x else if i = c₁ then root*y else -(root*y)

theorem visible_pair (w : C → F) (z : H p) :
    B p z (visible p k w) =
        w c₀*B p z (V c₀) + (w c₁*B p z (V c₁) + w c₂*B p z (V c₂)) := by
    unfold visible
    rw [enum]
    change B p z (A p (S p (w c₀) (V c₀)) (A p (S p (w c₁) (V c₁))
        (A p (S p (w c₂) (V c₂)) (Z p)))) = _
    rw [omegaHaarCompletion_add_zero,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right]

theorem balanced (z : H p) : B p z (V c₀) + (B p z (V c₁) + B p z (V c₂)) = 𝟘 := by
    have hh : visible p k (fun _ => 𝟙) = Z p := by
        have h := c103_full_collective_zero p k
        unfold ffMCSiblingChart at h
        simp only [ofQ_one] at h
        exact h
    have hu := visible_pair p (fun _ => 𝟙) z
    rw [hh,omegaHaarCompletion_pair_zero_right,one_mul,one_mul,one_mul] at hu
    exact hu.symm

theorem chart_put (x y : F) : visible p k (modes x y) = put p x y := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [visible_pair,put,axisX,axisY,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_difference_right]
    change x*B p z (V c₀) + (root*y*B p z (V c₁)+ -(root*y)*B p z (V c₂)) = _
    rw [neg_mul,mul_comm root y,mul_assoc,mul_assoc,← mul_neg,← left_distrib,← mul_neg,← left_distrib]

private theorem split (a b c t u v : F) (hz : t+(u+v) = 𝟘) :
    a*t+(b*u+c*v) =
        (a + -(half*(b+c)))*t + (half*(b+ -c)*u + -(half*(b+ -c))*v) := by
    have ht := add_eq_zero_iff_eq_neg hz
    rw [ht]
    let i := PE.var o
    let j := PE.var k
    let l := PE.var (s k)
    let m := PE.var (s (s k))
    let n := PE.var (s (s (s k)))
    let h := PE.var (s (s (s (s k))))
    let d := h*(j+ -l)
    have hh := polyCheck_sound (lookup [a,b,c,u,v,half]) (show polyCheck
        ((i+ -(h*(j+l)))* (-(m+n)) + (d*m+ -d*n)) (i*(-(m+n))+(h+h)*(j*m+l*n))
        = true from by decide +kernel)
    change (a+ -(half*(b+c)))* (-(u+v)) + (half*(b+ -c)*u+ -(half*(b+ -c))*v) =
        a*(-(u+v))+(half+half)*(b*u+c*v) at hh
    rw [half_sum,one_mul] at hh
    exact hh.symm

theorem span (w : C → F) :
    visible p k w = put p (w c₀ + -(half*(w c₁+w c₂))) (root*three*(half*(w c₁+ -w c₂))) := by
    rw [← chart_put]
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [visible_pair,visible_pair]
    let y := root*three*(half*(w c₁+ -w c₂))
    change _ = (w c₀+ -(half*(w c₁+w c₂)))*B p z (V c₀) +
        (root*y*B p z (V c₁) + -(root*y)*B p z (V c₂))
    have ht : root*y = half*(w c₁+ -w c₂) := by
        unfold y
        rw [← mul_assoc,← mul_assoc root root three,normalized,one_mul]
    rw [ht]
    exact split _ _ _ _ _ _ (balanced p z)

theorem recover (w : C → F) :
    put p (readX p (visible p k w)) (readY p (visible p k w)) = visible p k w := by
    rw [span,(read_put p _ _).1,(read_put p _ _).2]

theorem gram_zero (x y : F) : B p (put p x y) (put p x y) = 𝟘 ↔ x = 𝟘 ∧ y = 𝟘 := by
    rw [omegaHaarCompletion_pair_definite]
    constructor
    · intro hz
      have hh := read_put p x y
      unfold readX readY at hh
      rw [hz,omegaHaarCompletion_pair_zero_right,omegaHaarCompletion_pair_zero_right] at hh
      exact ⟨hh.1.symm,hh.2.symm⟩
    · rintro ⟨rfl,rfl⟩
      rw [put,omegaHaarCompletion_scale_zero,omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero]

def triple (u v w : F) (i : C) : F :=
    if i = c₀ then u else if i = c₁ then v else w

def cycle (w : C → F) := triple (w c₂) (w c₀) (w c₁)
def mirror (w : C → F) := triple (w c₀) (w c₂) (w c₁)

def oriented (w : C → F) (i : C) : F := root*(cycle w i + -(cycle (cycle w) i))

theorem translate (w d : C → F) (t : F)
    (h₀ : w c₀ = d c₀ + t) (h₁ : w c₁ = d c₁ + t) (h₂ : w c₂ = d c₂ + t) :
    visible p k w = visible p k d := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [visible_pair,visible_pair,h₀,h₁,h₂,right_distrib,right_distrib,right_distrib,
        add_add_add_comm (d c₁*B p z (V c₁)),add_add_add_comm (d c₀*B p z (V c₀)),
        ← left_distrib,← left_distrib,balanced,mul_zero,add_zero]

theorem oriented_put (x y : F) :
    visible p k (oriented (modes x y)) = put p (-y) x := by
    rw [← chart_put]
    apply translate p _ _ (root*root*y)
    · change root*(-(root*y)+ -(root*y)) = -y + root*root*y
      have hh := normalized
      rw [three_eq,left_distrib,left_distrib,mul_one] at hh
      have hh' := congrArg (fun t => t*y) hh
      rw [right_distrib,right_distrib,one_mul] at hh'
      rw [left_distrib,mul_neg,← mul_assoc,← neg_add]
      apply add_right_cancel (c := -(root*root*y))
      rw [add_assoc (-y),add_neg_cancel,add_zero,← neg_add,hh']
    · change root*(x+ -(-(root*y))) = root*x + root*root*y
      rw [neg_neg,left_distrib,← mul_assoc]
    · change root*(root*y+ -x) = -(root*x) + root*root*y
      rw [left_distrib,mul_neg,← mul_assoc,add_comm]

theorem mirror_put (x y : F) :
    visible p k (mirror (modes x y)) = put p x (-y) := by
    rw [← chart_put]
    apply translate p _ _ 𝟘
    · exact (add_zero x).symm
    · change -(root*y) = root*(-y)+𝟘
      rw [mul_neg,add_zero]
    · change root*y = -(root*(-y))+𝟘
      rw [mul_neg,neg_neg,add_zero]

theorem oriented_mirror (x y : F) :
    visible p k (oriented (mirror (modes x y))) = put p y x ∧
    visible p k (mirror (oriented (modes x y))) = put p (-y) (-x) := by
    constructor
    · have h : mirror (modes x y) = modes x (-y) := by
          funext i
          change triple x (-(root*y)) (root*y) i = triple x (root*(-y)) (-(root*(-y))) i
          rw [mul_neg,neg_neg]
      rw [h,oriented_put,neg_neg]
    · have hn := oriented_put p x y
      rw [span] at hn
      have hx := congrArg (readX p) hn
      have hy := congrArg (readY p) hn
      rw [(read_put p _ _).1,(read_put p _ _).1] at hx
      rw [(read_put p _ _).2,(read_put p _ _).2] at hy
      rw [span]
      let w := oriented (modes x y)
      change put p (w c₀ + -(half*(w c₂+w c₁))) (root*three*(half*(w c₂+ -w c₁))) = _
      rw [add_comm (w c₂) (w c₁),hx,← hy,← mul_neg,← mul_neg,neg_add,neg_neg,add_comm (w c₂)]

private theorem cyclic_zero (a b c t : F) (hh : a+(b+c) = 𝟘)
    (hb : b = t*a) (hc : c = t*b) : a = 𝟘 := by
    rw [hc,hb,← mul_assoc,← right_distrib,← one_mul a,mul_assoc (t+t*t) 𝟙 a |>.symm,mul_one,← right_distrib] at hh
    have hu : 𝟙+(t+t*t) ≠ 𝟘 := by
        intro he
        have hle := TreeR.add_le_add (omegaReal_square_nonneg (𝟙+t)) (omegaReal_square_nonneg t)
        rw [zero_add] at hle
        have hp := TreeR.add_le_add_left (𝟙 : F) hle
        rw [add_zero] at hp
        let j := PE.var o
        have e0 := polyCheck_sound (lookup [t]) (show polyCheck
            (PE.one+((PE.one+j)*(PE.one+j)+j*j)) ((PE.one+(j+j*j))+(PE.one+(j+j*j)))
            = true from by decide +kernel)
        change 𝟙+((𝟙+t)*(𝟙+t)+t*t) = (𝟙+(t+t*t))+(𝟙+(t+t*t)) at e0
        rw [e0,he,add_zero] at hp
        exact TreeR.not_lt_of_le hp TreeR.zero_lt_one
    exact TreeR.eq_of_not_not_eq (fun hn => TreeR.mul_ne_zero' hu hn hh)


theorem cycle_reads (w : C → F) :
    B p (V c₁) (visible p k (cycle w)) = B p (V c₀) (visible p k w) ∧
    B p (V c₂) (visible p k (cycle w)) = B p (V c₁) (visible p k w) := by
    constructor
    · rw [visible_pair,visible_pair,r249_eval_unit p k [] c₁,r249_eval_unit p k [] c₀,
          ff_ew_sibling_visible_gram p k c₁ c₀ n01.symm,ff_ew_sibling_visible_gram p k c₁ c₂ n12,
          ff_ew_sibling_visible_gram p k c₀ c₁ n01,ff_ew_sibling_visible_gram p k c₀ c₂ n02,
          add_comm (cycle w c₀ * _),add_assoc]
      rfl
    · rw [visible_pair,visible_pair,r249_eval_unit p k [] c₂,r249_eval_unit p k [] c₁,
          ff_ew_sibling_visible_gram p k c₁ c₀ n01.symm,ff_ew_sibling_visible_gram p k c₁ c₂ n12,
          ff_ew_sibling_visible_gram p k c₂ c₀ n02.symm,ff_ew_sibling_visible_gram p k c₂ c₁ n12.symm,
          add_comm (cycle w c₀ * _),add_assoc]
      rfl

theorem no_cyclic_axis (w : C → F) (t : F)
    (he : visible p k (cycle w) = S p t (visible p k w)) : visible p k w = Z p := by
    obtain ⟨h₁,h₂⟩ := cycle_reads p w
    rw [he,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_comm,
        omegaHaarCompletion_pair_comm _ (V c₀)] at h₁
    rw [he,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_comm,
        omegaHaarCompletion_pair_comm _ (V c₁)] at h₂
    have hz := balanced p (visible p k w)
    rw [add_comm,add_comm (B p (visible p k w) (V c₁)),add_assoc] at hz
    have hc := cyclic_zero _ _ _ _ hz h₂.symm h₁.symm
    rw [hc,mul_zero] at h₂
    rw [← h₂,mul_zero] at h₁
    apply (omegaHaarCompletion_pair_definite p _).mp
    rw [visible_pair,← h₁,← h₂,hc,mul_zero,mul_zero,mul_zero,add_zero,add_zero]

def carry (m : TreeN) (x y : F) : H p := transfer p k m (modes x y)

theorem shadow (m : TreeN) (hm : TreeN.PathLE k m) (x y : F) :
    omegaHaarCompletion_reminimize p (r249Base p k) (star p k m (put p x y)) =
        S p (ofQ (gain k m)) (put p x y) := by
    rw [← chart_put,compression p k m hm]

theorem carry_gram (m : TreeN) (hm : TreeN.PathLT k m) (x y u v : F) :
    B p (carry p m x y) (carry p m u v) = x*u+y*v := by
    rw [carry,carry,transfer_isometry p k m hm,chart_put,chart_put,gram]

theorem carry_orthogonal (m : TreeN) (hm : TreeN.PathLT k m) (x y u v : F) :
    B p (put p x y) (carry p m u v) = 𝟘 := by
    rw [← chart_put,carry,transfer,omegaHaarCompletion_pair_scale_right,
        detail_cross p k m (TreeN.le_of_lt hm),mul_zero]

theorem carry_read (m : TreeN) (hm : TreeN.PathLT k m) (x y : F) :
    B p (carry p m 𝟙 𝟘) (carry p m x y) = x ∧ B p (carry p m 𝟘 𝟙) (carry p m x y) = y := by
    rw [carry_gram p m hm,carry_gram p m hm,one_mul,one_mul,zero_mul,zero_mul,zero_add,add_zero]
    exact ⟨rfl,rfl⟩

theorem two_planes (m : TreeN) (hm : TreeN.PathLT k m) (x y u v : F) :
    let z := A p (put p x y) (carry p m u v)
    B p z z = (x*x+y*y) + (u*u+v*v) ∧
    B p (put p 𝟙 𝟘) z = x ∧ B p (put p 𝟘 𝟙) z = y ∧
    B p (carry p m 𝟙 𝟘) z = u ∧ B p (carry p m 𝟘 𝟙) z = v := by
    dsimp only
    have hc (a b : F) : B p (carry p m a b) (put p x y) = 𝟘 :=
        (omegaHaarCompletion_pair_comm _ _ _).trans (carry_orthogonal p m hm _ _ _ _)
    simp only [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
        gram,carry_gram p m hm,carry_orthogonal p m hm,hc,zero_add,add_zero,one_mul,zero_mul,
        true_and]

end CNNA.HaarScreen
