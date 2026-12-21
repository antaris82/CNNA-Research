import Phase3_0251.CR270e0dabHaarScreen

open CSR CRing TField TOField TreeR ListOps LocalStar LocalStar.Rootless PolyId
open LocalStar.Rootless.StarCompression LocalStar.SComplex
namespace CNNA.MarkArity

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "Z" => omegaHaarCompletion_zero
local notation "C" k => Child (r248Arity k)
local notation "e" => UnitChild.only
set_option maxHeartbeats 500000
set_option maxRecDepth 8192

variable (p : N) (k : TreeN)

def twoAxes : Prop :=
    ∃ X Y : H p, (∀ w : (C k) → F, ∃ x y : F, visible p k w = A p (S p x X) (S p y Y)) ∧
        ∀ x y : F, ∃ w : (C k) → F, B p X (visible p k w) = x ∧ B p Y (visible p k w) = y

theorem ternary : twoAxes p TreeN.one := by
    refine ⟨HaarScreen.axisX p,HaarScreen.axisY p,?_,?_⟩
    · intro w
      exact ⟨_,_,HaarScreen.span p w⟩
    · intro x y
      refine ⟨HaarScreen.modes x y,?_⟩
      rw [HaarScreen.chart_put]
      exact HaarScreen.read_put p x y

def l : C o := Child.zeroC e (s o)
def r : C o := Child.last e (s o)

theorem binary_read (w : (C o) → F) (z : H p) :
    B p z (visible p o w) = (w l + -w r)*B p z (ffMCSibV p o l) := by
    have hh : visible p o (fun _ => 𝟙) = Z p := by
        have h := c103_full_collective_zero p o
        unfold ffMCSiblingChart at h
        simp only [ofQ_one] at h
        exact h
    have pair (v : (C o) → F) :
        B p z (visible p o v) = v l*B p z (ffMCSibV p o l)+v r*B p z (ffMCSibV p o r) := by
        change B p z (A p (S p (v l) _) (A p (S p (v r) _) (Z p))) = _
        rw [omegaHaarCompletion_add_zero,omegaHaarCompletion_pair_add_right,
            omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right]
        rfl
    have h := pair (fun _ => 𝟙)
    rw [hh,one_mul,one_mul,omegaHaarCompletion_pair_zero_right,add_comm] at h
    rw [pair,add_eq_zero_iff_eq_neg h.symm,right_distrib,neg_mul,mul_neg]

theorem binary : ¬ twoAxes p o := by
    rintro ⟨X,Y,_,ht⟩
    obtain ⟨w,hx,hy⟩ := ht 𝟙 𝟘
    obtain ⟨v,_,hv⟩ := ht 𝟘 𝟙
    rw [binary_read] at hx hy hv
    have hn : w l + -w r ≠ 𝟘 := by
        intro he
        rw [he,zero_mul] at hx
        exact TreeR.zero_ne_one hx
    rw [TreeR.eq_zero_of_mul_eq_zero_of_ne hn hy,mul_zero] at hv
    exact TreeR.zero_ne_one hv

def gap : F := 𝟙 + -(ofQ (-inv (r249M k)))

theorem gap_ne : gap k ≠ 𝟘 := by
    have hp : (𝟘 : QStar) < r249M k := TOField.natCast_pos (TreeN.zero_lt_succ k)
    have h : (𝟘 : F) < ofQ (inv (r249M k)) := by
        rw [← ofQ_zero]
        exact ofQ_lt_ofQ (TOField.inv_pos hp)
    have hpos : 𝟘 < gap k := by
        rw [gap,ofQ_neg,neg_neg]
        exact r177Positive_add _ _ TreeR.zero_lt_one h
    intro hz
    rw [hz] at hpos
    exact TreeR.lt_irrefl _ hpos

local notation "V" => ffMCSibV p k

theorem own (i d : C k) (hi : d ≠ i) :
    B p (D p (V i) (V d)) (V i) = gap k := by
    rw [omegaHaarCompletion_pair_difference_left,ff_ew_sibling_visible_gram p k d i hi,
        r249_eval_unit]
    rfl

theorem miss (i d j : C k) (hi : i ≠ j) (hd : d ≠ j) :
    B p (D p (V i) (V d)) (V j) = 𝟘 := by
    rw [omegaHaarCompletion_pair_difference_left,ff_ew_sibling_visible_gram p k i j hi,
        ff_ew_sibling_visible_gram p k d j hd,add_neg_cancel]

theorem point (i : C k) : visible p k (fun j => ofQ (pt i j)) = V i := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    unfold visible
    rw [p3b_finite_linear_sum_pair,sumRL_pt_mem (Child.nodup_enum _) (Child.mem_enum _ i)]

theorem determinant (a b c d x y u v : F) :
    (x*a+y*b)*(u*c+v*d) + -((x*c+y*d)*(u*a+v*b)) = (x*v+ -(y*u))*(a*d+ -(b*c)) := by
    let i := PE.var o
    let j := PE.var (s o)
    let m := PE.var (s (s o))
    let n := PE.var (s (s (s o)))
    let f := PE.var (s (s (s (s o))))
    let g := PE.var (s (s (s (s (s o)))))
    let h := PE.var (s (s (s (s (s (s o))))))
    let t := PE.var (s (s (s (s (s (s (s o)))))))
    exact polyCheck_sound (lookup [a,b,c,d,x,y,u,v]) (show polyCheck
        ((f*i+g*j)*(h*m+t*n)+ -((f*m+g*n)*(h*i+t*j)))
        ((f*t+ -(g*h))*(i*n+ -(j*m))) = true from by decide +kernel)

theorem four (i j m d : C k) (hij : i ≠ j) (him : i ≠ m) (hjm : j ≠ m)
    (hdi : d ≠ i) (hdj : d ≠ j) (hdm : d ≠ m) (X Y : H p)
    (h : ∀ t, ∃ x y : F, V t = A p (S p x X) (S p y Y)) : False := by
    obtain ⟨x,y,h1⟩ := h i
    obtain ⟨u,v,h2⟩ := h j
    obtain ⟨a,b,h3⟩ := h m
    let R := fun t => D p (V t) (V d)
    have hi := own p k i d hdi
    have hj := own p k j d hdj
    have hm := own p k m d hdm
    have h₁ := miss p k i d j hij hdj
    have h₂ := miss p k j d i hij.symm hdi
    have h₃ := miss p k m d i him.symm hdi
    have h₄ := miss p k m d j hjm.symm hdj
    have heval (t : H p) (t₁ f : F) (z : H p) (hz : z = A p (S p t₁ X) (S p f Y)) :
        B p t z = t₁*B p t X+f*B p t Y := by
        rw [hz,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
            omegaHaarCompletion_pair_scale_right]
    rw [heval _ _ _ _ h1] at hi h₂ h₃
    rw [heval _ _ _ _ h2] at hj h₁ h₄
    rw [heval _ _ _ _ h3] at hm
    have hn : x*v + -(y*u) ≠ 𝟘 := by
        have hh := determinant (B p (R i) X) (B p (R i) Y) (B p (R j) X) (B p (R j) Y) x y u v
        unfold R at hh
        rw [hi,hj,h₁,h₂,mul_zero,neg_zero,add_zero] at hh
        intro hz
        rw [hz,zero_mul] at hh
        exact TreeR.mul_ne_zero' (gap_ne k) (gap_ne k) hh
    have hz (c f : F) (h5 : x*c+y*f = 𝟘) (h6 : u*c+v*f = 𝟘) : c = 𝟘 ∧ f = 𝟘 := by
        have eq := determinant c f 𝟘 𝟙 x y u v
        have eq' := determinant 𝟙 𝟘 c f x y u v
        rw [h5,h6,zero_mul,mul_zero,neg_zero,add_zero,mul_one,mul_zero,neg_zero,add_zero] at eq
        rw [h5,h6,mul_zero,zero_mul,neg_zero,add_zero,one_mul,zero_mul,neg_zero,add_zero] at eq'
        exact ⟨TreeR.eq_zero_of_mul_eq_zero_of_ne hn eq.symm,
            TreeR.eq_zero_of_mul_eq_zero_of_ne hn eq'.symm⟩
    obtain ⟨hz₁,hz₂⟩ := hz _ _ h₃ h₄
    rw [hz₁,hz₂,mul_zero,mul_zero,add_zero] at hm
    exact gap_ne k hm.symm

theorem four_or_more (j : TreeN) : ¬ twoAxes p (s (s j)) := by
    let i₀ : C (s (s j)) := Child.zeroC e (s (s (s j)))
    let i₁ : C (s (s j)) := Child.shift e (Child.zeroC e (s (s j)))
    let i₂ : C (s (s j)) := Child.shift e (Child.shift e (Child.zeroC e (s j)))
    let i₃ : C (s (s j)) := Child.shift e (Child.shift e (Child.shift e (Child.zeroC e j)))
    have h01 : i₀ ≠ i₁ := fun hh => TreeN.succ_ne_zero o (congrArg Child.idx hh.symm)
    have h02 : i₀ ≠ i₂ := fun hh => TreeN.succ_ne_zero (s o) (congrArg Child.idx hh.symm)
    have h12 : i₁ ≠ i₂ := fun hh => TreeN.succ_ne_zero o
        (TreeN.succ_injective (congrArg Child.idx hh.symm))
    have h30 : i₃ ≠ i₀ := fun hh => TreeN.succ_ne_zero (s (s o)) (congrArg Child.idx hh)
    have h31 : i₃ ≠ i₁ := fun hh => TreeN.succ_ne_zero (s o)
        (TreeN.succ_injective (congrArg Child.idx hh))
    have h32 : i₃ ≠ i₂ := fun hh => TreeN.succ_ne_zero o
        (TreeN.succ_injective (TreeN.succ_injective (congrArg Child.idx hh)))
    rintro ⟨X,Y,hxy,_⟩
    apply four p (s (s j)) i₀ i₁ i₂ i₃ h01 h02 h12 h30 h31 h32 X Y
    intro i
    rw [← point]
    exact hxy _

theorem two_axes_iff : twoAxes p k ↔ k = TreeN.one := by
    constructor
    · intro hh
      cases k with
      | nil => exact False.elim (binary p hh)
      | cons hd n =>
        cases hd
        cases n with
        | nil => rfl
        | cons h n =>
          cases h
          exact False.elim (four_or_more p n hh)
    · intro hh
      rw [hh]
      exact ternary p

def marked (i j m : C k) (z : H p) : Prop :=
    ∃ x y : F, z = A p (S p x (D p (V i) (V m))) (S p y (D p (V j) (V m)))

theorem distinct_markings (i j m d : C k) (hdi : d ≠ i) (hdj : d ≠ j) (hdm : d ≠ m) :
    ∃ z, marked p k i j d z ∧ ¬ marked p k i j m z := by
    refine ⟨D p (V i) (V d),⟨𝟙,𝟘,?_⟩,?_⟩
    · rw [omegaHaarCompletion_scale_one,omegaHaarCompletion_scale_zero,
          omegaHaarCompletion_add_zero]
    · rintro ⟨x,y,hxy⟩
      have hh := congrArg (fun z => B p z (V d)) hxy
      change B p (D p (V i) (V d)) (V d) = B p (A p _ _) (V d) at hh
      rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
          omegaHaarCompletion_pair_scale_left,miss p k i m d hdi.symm hdm.symm,
          miss p k j m d hdj.symm hdm.symm,mul_zero,mul_zero,add_zero,
          omegaHaarCompletion_pair_difference_left,
          ff_ew_sibling_visible_gram p k i d hdi.symm,r249_eval_unit] at hh
      exact gap_ne k (by rw [gap,← neg_zero (α := F),← hh,neg_add,neg_neg,add_comm])

end CNNA.MarkArity
