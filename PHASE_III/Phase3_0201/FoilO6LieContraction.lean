import Phase3_0200.FoilRegionalNative
import Phase3_0154.ExteriorPackets

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless
open PolyId

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "T" => omegaRealTwo
local notation "U" => ffFoilAdjacentChart
local notation "J" => ffFoilAdjacentJ

private abbrev ffO6Z (p : N) (b : TreeN) := omegaHaarCompletion_reflection p (r249Base p b)
private abbrev ffO6X (p : N) (b : TreeN) (c : Child (r248Arity b)) (x : H p) :=
    J p b c (ffO6Z p b x)

private theorem ff_o6_chart_pair_right (p : N) (b : TreeN) (c : Child (r248Arity b))
    (x y : F) (z : H p) :
    B p z (U p b c x y) = x*B p z (r249Eta p b [c]) + y*B p z (J p b c (r249Eta p b [c])) := by
    unfold ffFoilAdjacentChart omegaHaarSpectralPlane
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right]
    rfl

theorem ff_o6_chart_difference (p : N) (b : TreeN) (c : Child (r248Arity b))
    (x y s t : F) :
    D p (U p b c x y) (U p b c s t) = U p b c (x + -s) (y + -t) := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    simp only [omegaHaarCompletion_pair_difference_right, ff_o6_chart_pair_right]
    let a := PE.var o
    let d := PE.var TreeN.one
    let e := PE.var (TreeN.succ TreeN.one)
    let f := PE.var (TreeN.succ (TreeN.succ TreeN.one))
    let m := PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))
    let n := PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))
    have h : polyCheck ((a*m+d*n)+-(e*m+f*n)) ((a+-e)*m+(d+-f)*n) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [x,y,s,t,B p z (r249Eta p b [c]),
        B p z (J p b c (r249Eta p b [c]))]) h

theorem ff_o6_chart_scale (p : N) (b : TreeN) (c : Child (r248Arity b))
    (r x y : F) :
    S p r (U p b c x y) = U p b c (r*x) (r*y) := by
    unfold ffFoilAdjacentChart omegaHaarSpectralPlane
    rw [omegaHaarCompletion_scale_add,omegaHaarCompletion_scale_mul,omegaHaarCompletion_scale_mul]

theorem ff_o6_reflection_chart (p : N) (b : TreeN) (c : Child (r248Arity b)) (x y : F) :
    ffO6Z p b (U p b c x y) = U p b c x (-y) := by
    unfold ffO6Z omegaHaarCompletion_reflection
    rw [ff_foil_base_cut_on_chart,ff_o6_chart_scale,mul_zero,ff_o6_chart_difference,
        omegaRealTwo_mul_eq_add,add_assoc,add_neg_cancel,add_zero,zero_add]

theorem ff_o6_swap_chart (p : N) (b : TreeN) (c : Child (r248Arity b)) (x y : F) :
    ffO6X p b c (U p b c x y) = U p b c y x := by
    unfold ffO6X
    rw [ff_o6_reflection_chart,ff_foil_adjacent_chart_complex,neg_neg]

def ffO6Bracket (p : N) (f g : H p → H p) (x : H p) : H p :=
    D p (f (g x)) (g (f x))

theorem ff_o6_adjacent_lie_relations (p : N) (b : TreeN) (c : Child (r248Arity b)) (x y : F) :
    let z := ffO6Z p b
    let s := ffO6X p b c
    let j := J p b c
    let u := U p b c x y
    ffO6Bracket p z s u = S p (-T) (j u) ∧
        ffO6Bracket p s j u = S p T (z u) ∧
        ffO6Bracket p j z u = S p T (s u) := by
    dsimp only
    simp only [ffO6Bracket,ff_o6_reflection_chart,ff_o6_swap_chart,ff_foil_adjacent_chart_complex,
        ff_o6_chart_difference,ff_o6_chart_scale,neg_neg,neg_mul,omegaRealTwo_mul_eq_add,mul_neg,neg_add]
    exact ⟨True.intro,True.intro,True.intro⟩

def ffO6Scaled (p : N) (r : F) (f : H p → H p) (x : H p) : H p := S p r (f x)

private theorem ff_o6_scaled_bracket (p : N) (a b : F) (f g : H p → H p)
    (hf : ∀ (r : F) (z : H p), f (S p r z) = S p r (f z))
    (hg : ∀ (r : F) (z : H p), g (S p r z) = S p r (g z)) (x : H p) :
    ffO6Bracket p (ffO6Scaled p a f) (ffO6Scaled p b g) x =
        S p (a*b) (ffO6Bracket p f g x) := by
    unfold ffO6Bracket ffO6Scaled
    rw [hf,hg,omegaHaarCompletion_scale_mul,omegaHaarCompletion_scale_mul,mul_comm b a]
    apply omegaHaarCompletion_pair_ext p
    intro t
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_difference_right,left_distrib,mul_neg]

private theorem ff_o6_j_scale (p : N) (b : TreeN) (c : Child (r248Arity b)) (r : F) (x : H p) :
    J p b c (S p r x) = S p r (J p b c x) :=
    omegaHaarSkewOperator_scale p _ (omegaHaarSpectralComplex_skew p _ _ _) x r

theorem ff_o6_rescaled_lie_relations (p : N) (b : TreeN) (c : Child (r248Arity b))
    (x y r : F) :
    let u := U p b c x y
    let z := ffO6Scaled p r (ffO6Z p b)
    let s := ffO6Scaled p r (ffO6X p b c)
    let j := ffO6Scaled p (r*r) (J p b c)
    ffO6Bracket p z s u = S p (-T) (j u) ∧
        ffO6Bracket p s j u = S p (T*(r*r)) (z u) ∧
        ffO6Bracket p j z u = S p (T*(r*r)) (s u) := by
    dsimp only
    let u := U p b c x y
    have hz : ∀ (s : F) (z : H p), ffO6Z p b (S p s z) = S p s (ffO6Z p b z) :=
        ff_reflection_scale p (r249Base p b)
    have hj := ff_o6_j_scale p b c
    have hs (r : F) (x : H p) : ffO6X p b c (S p r x) = S p r (ffO6X p b c x) := by
        unfold ffO6X
        rw [hz,hj]
    have h := ff_o6_adjacent_lie_relations p b c x y
    have h₁ := h.1
    have h₂ := h.2.1
    have h₃ := h.2.2
    constructor
    · rw [ff_o6_scaled_bracket p r r _ _ hz hs,h₁,ffO6Scaled,
          omegaHaarCompletion_scale_mul,omegaHaarCompletion_scale_mul,mul_comm (r*r)]
    · constructor
      · rw [ff_o6_scaled_bracket p r (r*r) _ _ hs hj,h₂,ffO6Scaled,
            omegaHaarCompletion_scale_mul,omegaHaarCompletion_scale_mul]
        rw [mul_comm (r*(r*r)) T, mul_comm (T*(r*r)) r, ← mul_assoc T r (r*r),
            mul_comm T r, mul_assoc]
      · rw [ff_o6_scaled_bracket p (r*r) r _ _ hj hz,h₃,ffO6Scaled,
            omegaHaarCompletion_scale_mul,omegaHaarCompletion_scale_mul]
        rw [mul_comm ((r*r)*r) T,← mul_assoc T (r*r) r]

theorem ff_o6_rescaled_energy_rates (p : N) (b : TreeN) (c : Child (r248Arity b))
    (x y r : F) :
    let u := U p b c x y
    let E := omegaHaarCompletion_energy p
    E (ffO6Scaled p r (ffO6Z p b) u) = (r*r)*E u ∧
        E (ffO6Scaled p r (ffO6X p b c) u) = (r*r)*E u ∧
        E (ffO6Scaled p (r*r) (J p b c) u) = ((r*r)*(r*r))*E u := by
    dsimp only
    simp only [ffO6Scaled,omegaHaarCompletion_energy_scale,ff_o6_reflection_chart,
        ff_o6_swap_chart,ff_foil_adjacent_chart_complex]
    simp only [← omegaHaarCompletion_pair_self,ff_foil_adjacent_chart_pair,neg_mul_neg]
    rw [add_comm (y*y) (x*x)]
    exact ⟨True.intro,rfl,rfl⟩

def ffO6ActsInChart (p : N) (b : TreeN) (c : Child (r248Arity b))
    (f : H p → H p) (a00 a01 a10 a11 : F) : Prop :=
    ∀ x y, f (U p b c x y) = U p b c (a00*x+a01*y) (a10*x+a11*y)

theorem ff_o6_no_nonzero_scalar_commutator (p : N) (b : TreeN) (c : Child (r248Arity b))
    (f h : H p → H p) (a00 a01 a10 a11 b00 b01 b10 b11 k : F)
    (hf : ffO6ActsInChart p b c f a00 a01 a10 a11)
    (hh : ffO6ActsInChart p b c h b00 b01 b10 b11)
    (hk : ∀ x y, ffO6Bracket p f h (U p b c x y) = S p k (U p b c x y)) :
    k = 𝟘 := by
    have h0 := hk 𝟙 𝟘
    have h1 := hk 𝟘 𝟙
    unfold ffO6ActsInChart at hf hh
    unfold ffO6Bracket at h0 h1
    rw [hh,hf,hf,hh,ff_o6_chart_difference,ff_o6_chart_scale] at h0
    rw [hh,hf,hf,hh,ff_o6_chart_difference,ff_o6_chart_scale] at h1
    have d0 := congrArg (fun u => (ffFoilAdjacentRead p b c u).1) h0
    have d1 := congrArg (fun u => (ffFoilAdjacentRead p b c u).2) h1
    simp only [ff_foil_adjacent_read_chart,mul_one,mul_zero,add_zero,zero_add] at d0 d1
    have htrace : (a00*b00+a01*b10 + -(b00*a00+b01*a10)) +
        (a10*b01+a11*b11 + -(b10*a01+b11*a11)) = 𝟘 := by
        let a := PE.var o
        let b := PE.var TreeN.one
        let c := PE.var (TreeN.succ TreeN.one)
        let d := PE.var (TreeN.succ (TreeN.succ TreeN.one))
        let e := PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))
        let f := PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))
        let g := PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))))
        let h := PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))))
        have cert : polyCheck ((a*e+b*g+-(e*a+f*c))+(c*f+d*h+-(g*b+h*d))) PE.zero = true := by decide +kernel
        exact polyCheck_sound (ρ := lookup [a00,a01,a10,a11,b00,b01,b10,b11]) cert
    have hn : (T : F) ≠ 𝟘 := by
        intro he
        change ofQ (𝟙 : QStar) + ofQ (𝟙 : QStar) = ofQ (𝟘 : QStar) at he
        rw [← ofQ_add] at he
        exact LocalStar.two_ne_zero' (ofQ_injective he)
    rw [d0,d1,← omegaRealTwo_mul_eq_add] at htrace
    exact TreeR.eq_of_not_not_eq (fun h => TreeR.mul_ne_zero' hn h htrace)

private theorem ff_o6_chart_add (p : N) (b : TreeN) (c : Child (r248Arity b))
    (x y u v : F) :
    omegaHaarCompletion_add p (U p b c x y) (U p b c u v) = U p b c (x+u) (y+v) := by
    apply omegaHaarCompletion_pair_ext p
    intro w
    simp only [omegaHaarCompletion_pair_add_right,ff_o6_chart_pair_right,right_distrib]
    rw [add_assoc,add_left_comm (y*B p w (J p b c (r249Eta p b [c]))) _ _,← add_assoc]

def ffO6LinearTriple (p : N) (b : TreeN) (c : Child (r248Arity b))
    (a d e : F) (x : H p) : H p :=
    omegaHaarCompletion_add p (S p a (ffO6Z p b x))
        (omegaHaarCompletion_add p (S p d (ffO6X p b c x)) (S p e (J p b c x)))

theorem ff_o6_linear_triple_chart (p : N) (b : TreeN) (c : Child (r248Arity b)) (a d e x y : F) :
    ffO6LinearTriple p b c a d e (U p b c x y) =
        U p b c (a*x+(d+-e)*y) ((d+e)*x+-(a*y)) := by
    unfold ffO6LinearTriple
    simp only [ff_o6_reflection_chart,ff_o6_swap_chart,ff_foil_adjacent_chart_complex,
        ff_o6_chart_scale,ff_o6_chart_add,mul_neg,right_distrib,neg_mul]
    rw [add_comm (-(a*y)),add_assoc]

theorem ff_o6_every_traceless_chart_action (p : N) (b : TreeN) (c : Child (r248Arity b)) (a u v : F) :
    ∃ d e : F, ffO6ActsInChart p b c (ffO6LinearTriple p b c a d e) a u v (-a) := by
    let h := ofQ (eps (K := QStar) TreeN.one)
    let d := h*(u+v)
    let e := h*(v+-u)
    have h2 : (𝟙+𝟙 : F)*h = 𝟙 := by
        change ((ofQ (𝟙 : QStar)+ofQ (𝟙 : QStar))*ofQ (eps TreeN.one)) = ofQ (𝟙 : QStar)
        rw [← ofQ_add,← ofQ_mul]
        exact congrArg ofQ (of_decide_eq_true (inst := decEqK _ _) rfl)
    have hd : d + -e = u := by
        calc
            _ = ((𝟙+𝟙)*h)*u := by
                let h := PE.var o
                let Ue := PE.var TreeN.one
                let Ve := PE.var (TreeN.succ TreeN.one)
                have ce : polyCheck (h*(Ue+Ve)+-(h*(Ve+-Ue))) (((PE.one+PE.one)*h)*Ue) = true := by decide +kernel
                exact polyCheck_sound (ρ := lookup [ofQ (eps (K := QStar) TreeN.one),u,v]) ce
            _ = _ := by rw [h2,one_mul]
    have he : d + e = v := by
        calc
            _ = ((𝟙+𝟙)*h)*v := by
                let h := PE.var o
                let Ue := PE.var TreeN.one
                let Ve := PE.var (TreeN.succ TreeN.one)
                have ce : polyCheck (h*(Ue+Ve)+h*(Ve+-Ue)) (((PE.one+PE.one)*h)*Ve) = true := by decide +kernel
                exact polyCheck_sound (ρ := lookup [ofQ (eps (K := QStar) TreeN.one),u,v]) ce
            _ = _ := by rw [h2,one_mul]
    refine ⟨d,e,?_⟩
    intro x y
    rw [ff_o6_linear_triple_chart,hd,he,neg_mul]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_o6_chart_difference
#print axioms LocalStar.Rootless.ff_o6_chart_scale
#print axioms LocalStar.Rootless.ff_o6_reflection_chart
#print axioms LocalStar.Rootless.ff_o6_swap_chart
#print axioms LocalStar.Rootless.ff_o6_adjacent_lie_relations
#print axioms LocalStar.Rootless.ff_o6_rescaled_lie_relations

#print axioms LocalStar.Rootless.ff_o6_rescaled_energy_rates
#print axioms LocalStar.Rootless.ff_o6_no_nonzero_scalar_commutator

#print axioms LocalStar.Rootless.ff_o6_linear_triple_chart
#print axioms LocalStar.Rootless.ff_o6_every_traceless_chart_action
