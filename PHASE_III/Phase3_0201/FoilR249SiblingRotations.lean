import RESEARCH_R249_GENERAL_BLOCKS.R249C_PathProjectors
import Phase3_0148.GenesisEdgePreparation
import Phase3_0152.PrimitiveWordEval

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless
open PolyId

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "G" => omegaHaarCompletion_add
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "R" => omegaHaarCompletion_reflection
local notation "D" => omegaHaarCompletion_difference
local notation "T" => omegaRealTwo

def ffSiblingSum (p : N) (a b : OmegaHaarAnchorIndex) (x : H p) : H p :=
    G p (P p a x) (P p b x)

theorem ff_r249_sibling_reflection_product (p : N) (a b : OmegaHaarAnchorIndex)
    (hd : R251EdgeDisjoint a b) (x : H p) :
    R p b (R p a x) = D p x (S p T (ffSiblingSum p a b x)) := by
    have hz : P p b (P p a x) = Z p :=
        omegaHaarCompletion_reminimize_disjoint_zero p b a x (fun e => (hd e).symm)
    apply omegaHaarCompletion_pair_ext p
    intro y
    rw [omegaHaarCompletion_pair_reflection_right p b y,omegaHaarCompletion_pair_reflection_right p a y,
        omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right]
    have h : B p y (P p b (R p a x)) = -B p y (P p b x) := by
        unfold omegaHaarCompletion_reflection
        rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_scale,hz,
            omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_pair_difference_right,
            omegaHaarCompletion_pair_zero_right,zero_add]
    rw [h,ffSiblingSum,omegaHaarCompletion_pair_add_right]
    let t := PE.var o
    let u := PE.var TreeN.one
    let v := PE.var (TreeN.succ TreeN.one)
    let w := PE.var (TreeN.succ (TreeN.succ TreeN.one))
    have cert : polyCheck (t*(-v) + -(t*u + -w)) (w + -(t*(u+v))) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [T,B p y (P p a x),B p y (P p b x),B p y x]) cert

theorem ff_r249_sibling_sum_idem (p : N) (a b : OmegaHaarAnchorIndex)
    (hd : R251EdgeDisjoint a b) (x : H p) :
    ffSiblingSum p a b (ffSiblingSum p a b x) = ffSiblingSum p a b x := by
    have ha := omegaHaarCompletion_reminimize_disjoint_zero p a b x hd
    have hb := omegaHaarCompletion_reminimize_disjoint_zero p b a x (fun e => (hd e).symm)
    unfold ffSiblingSum
    rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_add,
        omegaHaarCompletion_reminimize_idem,omegaHaarCompletion_reminimize_idem,ha,hb,
        omegaHaarCompletion_add_zero]
    apply omegaHaarCompletion_pair_ext p
    intro y
    simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_zero_right,zero_add]

theorem ff_r249_sibling_dark_eigenlift (p : N) (q a b : OmegaHaarAnchorIndex)
    (hd : R251EdgeDisjoint a b) (v : H p) (l : F)
    (he : P p q (ffSiblingSum p a b v) = S p l v) :
    let x := omegaHaarCompletion_residual p q (ffSiblingSum p a b v)
    P p q x = Z p ∧
        P p q (p3psWord p [a,b] x) = S p (-(T*(l + -(l*l)))) v := by
    dsimp only
    let A := ffSiblingSum p a b
    let x := omegaHaarCompletion_residual p q (A v)
    have hx : P p q x = Z p := by
        change P p q (D p (A v) (P p q (A v))) = Z p
        rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_idem]
        exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl
    refine ⟨hx,?_⟩
    have hAx : P p q (A x) = D p (S p l v) (S p (l*l) v) := by
        have hform : A x = D p (A (A v)) (A (P p q (A v))) := by
            apply omegaHaarCompletion_pair_ext p
            intro y
            change B p y (G p (P p a (D p (A v) (P p q (A v)))) (P p b (D p (A v) (P p q (A v))))) = _
            rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_difference]
            change B p y _ = B p y (D p (G p (P p a (A v)) (P p b (A v))) (G p (P p a (P p q (A v))) (P p b (P p q (A v)))))
            simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right]
            rw [neg_add,add_assoc,add_left_comm (-B p y (P p a (P p q (ffSiblingSum p a b v)))) _ _,
                ← add_assoc]
        have hscale : A (S p l v) = S p l (A v) := by
            unfold A ffSiblingSum
            rw [omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_reminimize_scale,
                omegaHaarCompletion_scale_add]
        have hid : A (A v) = A v := ff_r249_sibling_sum_idem p a b hd v
        change P p q (A v) = S p l v at he
        rw [hform,hid,omegaHaarCompletion_reminimize_difference]
        change D p (P p q (A v)) (P p q (A (P p q (A v)))) = _
        rw [he,hscale,omegaHaarCompletion_reminimize_scale,he,omegaHaarCompletion_scale_mul]
    change P p q (R p b (R p a x)) = _
    rw [ff_r249_sibling_reflection_product p a b hd,omegaHaarCompletion_reminimize_difference,
        omegaHaarCompletion_reminimize_scale,hx,hAx]
    apply omegaHaarCompletion_pair_ext p
    intro y
    simp only [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_zero_right,zero_add]
    let t := PE.var o
    let u := PE.var TreeN.one
    let w := PE.var (TreeN.succ TreeN.one)
    have cert : polyCheck (-(t*(u*w + -((u*u)*w)))) ((-(t*(u + -(u*u))))*w) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [T,l,B p y v]) cert

private abbrev ffSibThree : TreeN := TreeN.one
private abbrev ffSibFour : TreeN := TreeN.succ TreeN.one
private abbrev ffSibC0 : Child (r248Arity ffSibThree) := Child.first (TreeN.zero_lt_succ _)
private abbrev ffSibC1 : Child (r248Arity ffSibThree) :=
    Child.second (TreeN.lt_succ_of_le (TreeN.succ_le_of_lt (TreeN.zero_lt_succ _)))
private abbrev ffSibA (p : N) (c : Child (r248Arity ffSibThree)) := r249Deep p ffSibThree ffSibFour [c]
private abbrev ffSibV (p : N) (c : Child (r248Arity ffSibThree)) := r249Eval p ffSibThree [] c
private abbrev ffSibQ (p : N) := r249Base p ffSibThree
private abbrev ffSibEnergy : QStar := r248CEnergy ffSibThree ffSibFour
private abbrev ffSibCross : QStar := (-inv (r249M ffSibThree))*ffSibEnergy
private abbrev ffSibSmall : QStar := ffSibEnergy + ffSibCross
private abbrev ffSibLarge : QStar := ffSibEnergy + -ffSibCross

private theorem ff_sib_distinct : ffSibC0 ≠ ffSibC1 := Child.first_ne_second _ _

private theorem ff_sib_eta (p : N) (c : Child (r248Arity ffSibThree)) :
    r249Eta p ffSibThree [c] = ffSibV p c := by
    rw [r249_eta_cons]
    change G p (S p _ (Z p)) (ffSibV p c) = ffSibV p c
    rw [omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_zero_add]

private theorem ff_sib_compressed (p : N) (c j : Child (r248Arity ffSibThree)) (r : QStar)
    (hr : r249Amplitude ffSibThree j c.idx * r248CEnergy ffSibThree ffSibFour = r) :
    P p (ffSibQ p) (P p (ffSibA p c) (ffSibV p j)) = S p (ofQ r) (ffSibV p c) := by
    have h := r249_ancestor_action p ffSibThree ffSibFour
        (TreeN.le_of_lt (TreeN.lt_succ_self _)) [] c [] (r249Amplitude ffSibThree j)
        (r249_amp_balanced ffSibThree j)
    change omegaHaarAngle p (ffSibQ p) (ffSibA p c) (ffSibV p j) =
        S p (ofQ (r249Coeff ffSibThree (r249Amplitude ffSibThree j) c []) *
            ofQ (r248CEnergy ffSibThree ffSibFour)) (r249Eta p ffSibThree [c]) at h
    unfold omegaHaarAngle r249Coeff at h
    rw [r249_eval_fixed p ffSibThree [] j,ff_sib_eta,← ofQ_mul] at h
    change P p (ffSibQ p) (P p (ffSibA p c) (ffSibV p j)) =
        S p (ofQ ((r249Amplitude ffSibThree j c.idx * (𝟙 : QStar)) *
            r248CEnergy ffSibThree ffSibFour)) (ffSibV p c) at h
    rwa [mul_one,hr] at h

private theorem ff_sib_same (p : N) (c : Child (r248Arity ffSibThree)) :
    P p (ffSibQ p) (P p (ffSibA p c) (ffSibV p c)) = S p (ofQ ffSibEnergy) (ffSibV p c) := by
    apply ff_sib_compressed
    rw [r249_amp_selected,one_mul]

private theorem ff_sib_cross (p : N) (c j : Child (r248Arity ffSibThree)) (hne : c ≠ j) :
    P p (ffSibQ p) (P p (ffSibA p c) (ffSibV p j)) = S p (ofQ ffSibCross) (ffSibV p c) := by
    apply ff_sib_compressed
    rw [r249_amp_other _ _ _ hne]

private theorem ff_sib_eigen (p : N) :
    let a := ffSibA p ffSibC0
    let b := ffSibA p ffSibC1
    let e := ffSibV p ffSibC0
    let f := ffSibV p ffSibC1
    P p (ffSibQ p) (ffSiblingSum p a b (G p e f)) = S p (ofQ ffSibSmall) (G p e f) ∧
    P p (ffSibQ p) (ffSiblingSum p a b (D p e f)) = S p (ofQ ffSibLarge) (D p e f) := by
    dsimp only
    have h1 : ofQ ffSibSmall = (ofQ ffSibEnergy)+(ofQ ffSibCross) := ofQ_add _ _
    have h2 : ofQ ffSibLarge = (ofQ ffSibEnergy)+ -(ofQ ffSibCross) := by
        change ofQ (ffSibEnergy + -ffSibCross) = _
        rw [ofQ_add,ofQ_neg]
    let t := PE.var o
    let u := PE.var TreeN.one
    let x := PE.var (TreeN.succ TreeN.one)
    let y := PE.var (TreeN.succ (TreeN.succ TreeN.one))
    constructor
    · apply omegaHaarCompletion_pair_ext p
      intro z
      unfold ffSiblingSum
      simp only [omegaHaarCompletion_reminimize_add,ff_sib_same,
          ff_sib_cross p ffSibC0 ffSibC1 ff_sib_distinct,
          ff_sib_cross p ffSibC1 ffSibC0 (Ne.symm ff_sib_distinct),
          omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,h1]
      have cert : polyCheck ((t*x+u*x)+(u*y+t*y)) ((t+u)*(x+y)) = true := by decide +kernel
      exact polyCheck_sound (ρ := lookup [ofQ ffSibEnergy,ofQ ffSibCross,B p z (ffSibV p ffSibC0),B p z (ffSibV p ffSibC1)]) cert
    · apply omegaHaarCompletion_pair_ext p
      intro z
      unfold ffSiblingSum
      simp only [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_difference,ff_sib_same,
          ff_sib_cross p ffSibC0 ffSibC1 ff_sib_distinct,
          ff_sib_cross p ffSibC1 ffSibC0 (Ne.symm ff_sib_distinct),
          omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,
          omegaHaarCompletion_pair_scale_right,h2]
      have cert : polyCheck ((t*x+-(u*x))+(u*y+-(t*y))) ((t+-u)*(x+-y)) = true := by decide +kernel
      exact polyCheck_sound (ρ := lookup [ofQ ffSibEnergy,ofQ ffSibCross,B p z (ffSibV p ffSibC0),B p z (ffSibV p ffSibC1)]) cert

theorem ff_r249_ternary_quaternary_sibling_lift (p : N) :
    let a := ffSibA p ffSibC0
    let b := ffSibA p ffSibC1
    let e := ffSibV p ffSibC0
    let f := ffSibV p ffSibC1
    let v := G p e f
    let w := D p e f
    let q := ffSibQ p
    ∃ x y : H p, P p q x = Z p ∧ P p q y = Z p ∧
        P p q (p3psWord p [a,b] x) = S p (-(T*(ofQ ffSibSmall + -(ofQ ffSibSmall*ofQ ffSibSmall)))) v ∧
        P p q (p3psWord p [a,b] y) = S p (-(T*(ofQ ffSibLarge + -(ofQ ffSibLarge*ofQ ffSibLarge)))) w := by
    dsimp only
    let a := ffSibA p ffSibC0
    let b := ffSibA p ffSibC1
    let q := ffSibQ p
    let e := ffSibV p ffSibC0
    let f := ffSibV p ffSibC1
    let v := G p e f
    let w := D p e f
    have hd : R251EdgeDisjoint a b :=
        p3gp_sibling_disjoint p ffSibFour ffSibFour o TreeN.one (by decide)
    have h := ff_sib_eigen p
    have hv := ff_r249_sibling_dark_eigenlift p q a b hd v (ofQ ffSibSmall) h.1
    have hw := ff_r249_sibling_dark_eigenlift p q a b hd w (ofQ ffSibLarge) h.2
    exact ⟨_,_,hv.1,hw.1,hv.2,hw.2⟩

private theorem ff_sib_factor_bounds (k : QStar) (hk0 : (𝟘 : QStar) < k)
    (hk1 : k ≤ 𝟙+r242HalfQ) :
    (𝟘 : QStar) < k*ffSibEnergy ∧ k*ffSibEnergy < 𝟙 := by
    have ep := r249C_energy_pos ffSibThree ffSibFour (TreeN.lt_succ_self _)
    have eb := r249C_energy_le_half ffSibThree ffSibFour (TreeN.le_of_lt (TreeN.lt_succ_self _))
    exact ⟨TOField.mul_pos hk0 ep,TOField.lt_of_le_of_lt
        (TOField.mul_le_mul (TOField.le_of_lt hk0) hk1 (TOField.le_of_lt ep) eb)
        (by decide +kernel : (𝟙+r242HalfQ)*r242HalfQ < (𝟙 : QStar))⟩

private theorem ff_sib_lambda_bounds :
    ((𝟘 : QStar) < ffSibSmall ∧ ffSibSmall < 𝟙) ∧
    ((𝟘 : QStar) < ffSibLarge ∧ ffSibLarge < 𝟙) := by
    let k := -inv (r249M ffSibThree)
    have hs : ffSibSmall = (𝟙+k)*ffSibEnergy := by
        change ffSibEnergy + k*ffSibEnergy = _
        rw [right_distrib,one_mul]
    have hl : ffSibLarge = (𝟙 + -k)*ffSibEnergy := by
        change ffSibEnergy + -(k*ffSibEnergy) = _
        rw [right_distrib,one_mul]; exact congrArg (fun z : QStar => ffSibEnergy + z) (neg_mul k ffSibEnergy).symm
    rw [hs,hl]
    constructor
    · exact ff_sib_factor_bounds (𝟙+k) (by decide +kernel) (by decide +kernel)
    · exact ff_sib_factor_bounds (𝟙 + -k) (by decide +kernel) (by decide +kernel)

private theorem ff_sib_gain_ne_zero (l : QStar) (h0 : (𝟘 : QStar) < l) (h1 : l < 𝟙) :
    -(T*(ofQ l + -(ofQ l*ofQ l))) ≠ 𝟘 := by
    let t := PE.var o
    let u := PE.var TreeN.one
    have cert : polyCheck (-(t*(u + -(u*u)))) ((-t)*(u*(PE.one+-u))) = true := by decide +kernel
    have he : -(T*(ofQ l + -(ofQ l*ofQ l))) = (-T)*(ofQ l*(𝟙 + -ofQ l)) := polyCheck_sound (ρ := lookup [T,ofQ l]) cert
    rw [he]
    apply TreeR.mul_ne_zero'
    · intro he
      have hh := congrArg (fun x : F => -x) he
      rw [neg_neg,neg_zero] at hh
      have hb := congrArg (fun x : F => x*𝟙) hh
      rw [omegaRealTwo_mul_eq_add,zero_mul,← ofQ_one,← ofQ_add] at hb
      exact LocalStar.two_ne_zero' (ofQ_injective hb)
    · apply TreeR.mul_ne_zero'
      · exact fun h => LocalStar.ne_zero_of_pos h0 (ofQ_injective h)
      · intro hh
        have h : (𝟙 : F) = ofQ l := CRing.eq_of_add_neg_eq_zero hh
        exact TOField.lt_irrefl _ ((ofQ_injective h) ▸ h1)

private theorem ff_sib_contrast_grams (p : N) :
    let e := ffSibV p ffSibC0
    let f := ffSibV p ffSibC1
    let v := G p e f
    let w := D p e f
    B p v w = 𝟘 ∧ B p v v = 𝟙 ∧ B p w w = 𝟙+(𝟙+𝟙) := by
    dsimp only
    let e := ffSibV p ffSibC0
    let f := ffSibV p ffSibC1
    have he : B p e e = 𝟙 := r249_eval_unit p _ [] _
    have hf : B p f f = 𝟙 := r249_eval_unit p _ [] _
    let k : QStar := -inv (r249M ffSibThree)
    have h : B p e f = ofQ k := by
        change B p (r249Block p ffSibThree [] (r249Amplitude ffSibThree ffSibC0)) f = _
        rw [r249_eval_pair p ffSibThree [] ffSibC1 _ (r249_amp_balanced _ _),
            r249_amp_other _ _ _ (Ne.symm ff_sib_distinct)]
    have h' : B p f e = ofQ k := (omegaHaarCompletion_pair_comm p f e).trans h
    constructor
    · change B p (G p e f) (D p e f) = 𝟘
      rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_difference_right,
          omegaHaarCompletion_pair_difference_right,he,hf,h,h']
      rw [add_assoc, ← add_assoc (-(ofQ k)),neg_add_cancel,zero_add,add_neg_cancel]
    · constructor
      · change B p (G p e f) (G p e f) = 𝟙
        rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
            omegaHaarCompletion_pair_add_right,he,hf,h,h',← ofQ_one,← ofQ_add,← ofQ_add,← ofQ_add]
        exact congrArg ofQ (of_decide_eq_true (inst := decEqK _ _) rfl)
      · change B p (D p e f) (D p e f) = 𝟙+(𝟙+𝟙)
        rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
            omegaHaarCompletion_pair_difference_right,he,hf,h,h',← ofQ_one,← ofQ_neg,
            ← ofQ_neg,← ofQ_add,← ofQ_add,← ofQ_neg,← ofQ_add,← ofQ_add,← ofQ_add]
        exact congrArg ofQ (of_decide_eq_true (inst := decEqK _ _) rfl)

theorem ff_r249_ternary_quaternary_two_independent_channels (p : N) :
    let a := ffSibA p ffSibC0
    let b := ffSibA p ffSibC1
    let q := ffSibQ p
    ∃ x y : H p, P p q x = Z p ∧ P p q y = Z p ∧
        let image := fun z => P p q (p3psWord p [a,b] z)
        B p (image x) (image y) = 𝟘 ∧
        B p (image x) (image x) ≠ 𝟘 ∧ B p (image y) (image y) ≠ 𝟘 := by
    dsimp only
    obtain ⟨x,y,hx,hy,hv,hw⟩ := ff_r249_ternary_quaternary_sibling_lift p
    refine ⟨x,y,hx,hy,?_⟩
    rw [hv,hw]
    have hc := ff_sib_contrast_grams p
    have hn0 := ff_sib_gain_ne_zero ffSibSmall ff_sib_lambda_bounds.1.1 ff_sib_lambda_bounds.1.2
    have hn1 := ff_sib_gain_ne_zero ffSibLarge ff_sib_lambda_bounds.2.1 ff_sib_lambda_bounds.2.2
    have h3 : (𝟙+(𝟙+𝟙) : F) ≠ 𝟘 := by
        intro h
        rw [← ofQ_one,← ofQ_add,← ofQ_add,← ofQ_zero] at h
        have hne : ¬ ((𝟙+(𝟙+𝟙) : QStar) ≤ 𝟘) := by decide +kernel
        exact hne ((ofQ_injective h).symm ▸ TOField.le_refl (𝟘 : QStar))
    simp only [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,hc.1,
        hc.2.1,hc.2.2,mul_zero,mul_one]
    exact ⟨True.intro,TreeR.mul_ne_zero' hn0 hn0,TreeR.mul_ne_zero' hn1 (TreeR.mul_ne_zero' hn1 h3)⟩

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_r249_sibling_reflection_product
#print axioms LocalStar.Rootless.ff_r249_sibling_sum_idem
#print axioms LocalStar.Rootless.ff_r249_sibling_dark_eigenlift

#print axioms LocalStar.Rootless.ff_r249_ternary_quaternary_sibling_lift

#print axioms LocalStar.Rootless.ff_r249_ternary_quaternary_two_independent_channels
namespace LocalStar.Rootless
open PolyId

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "G" => omegaHaarCompletion_add
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "R" => omegaHaarCompletion_reflection
local notation "D" => omegaHaarCompletion_difference
local notation "T" => omegaRealTwo

theorem ff_r249_sibling_defect_plane (p : N) (q a b : OmegaHaarAnchorIndex)
    (hd : R251EdgeDisjoint a b) (v : H p) (l : F)
    (hv : P p q v = v) (he : P p q (ffSiblingSum p a b v) = S p l v) :
    let x := omegaHaarCompletion_residual p q (ffSiblingSum p a b v)
    let u := p3psWord p [a,b,q]
    B p v x = 𝟘 ∧ B p x x = (l + -(l*l))*B p v v ∧
        u v = G p (S p (𝟙 + -(T*l)) v) (S p T x) ∧
        u x = G p (S p (-(T*(l + -(l*l)))) v) (S p (𝟙 + -(T*l)) x) := by
    dsimp only
    let A := ffSiblingSum p a b
    let x := omegaHaarCompletion_residual p q (A v)
    change P p q (A v) = S p l v at he
    have hsplit : G p (S p l v) x = A v := by
        rw [← he]
        exact omegaHaarCompletion_residual_decompose p q (A v)
    have hdark : P p q x = Z p := (ff_r249_sibling_dark_eigenlift p q a b hd v l he).1
    have hself (y z : H p) : B p (A y) z = B p y (A z) := by
        unfold A ffSiblingSum
        rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
            omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarCompletion_reminimize_selfAdjoint]
    have hsc (s : F) (z : H p) : A (S p s z) = S p s (A z) := by
        unfold A ffSiblingSum
        rw [omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_scale_add]
    have hvx : B p v x = 𝟘 := by
        calc
            B p v x = B p (P p q v) x := by rw [hv]
            _ = B p v (P p q x) := omegaHaarCompletion_reminimize_selfAdjoint p q v x
            _ = 𝟘 := by rw [hdark,omegaHaarCompletion_pair_zero_right]
    have hxx : B p x x = (l + -(l*l))*B p v v := by
        have h : B p (A v) (A v) = l*B p v v := by
            rw [hself v (A v)]
            change B p v (A (A v)) = _
            rw [show A (A v) = A v from ff_r249_sibling_sum_idem p a b hd v]
            calc
                B p v (A v) = B p (P p q v) (A v) := by rw [hv]
                _ = B p v (P p q (A v)) := omegaHaarCompletion_reminimize_selfAdjoint p q v (A v)
                _ = _ := by rw [he,omegaHaarCompletion_pair_scale_right]
        have hxl : B p x v = 𝟘 := (omegaHaarCompletion_pair_comm p x v).trans hvx
        rw [← hsplit,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
            omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_left,
            omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
            omegaHaarCompletion_pair_scale_left,hvx,hxl,
            mul_zero,add_zero,zero_add,← mul_assoc] at h
        have hb := congrArg (fun k : F => -(l*l*B p v v)+k) h
        rw [← add_assoc,neg_add_cancel,zero_add,add_comm (-(l*l*B p v v)),← neg_mul,← right_distrib] at hb
        exact hb
    have ax : A x = S p (𝟙 + -l) (A v) := by
        have hxd : x = D p (A v) (S p l v) := by
            change D p (A v) (P p q (A v)) = _
            rw [he]
        apply omegaHaarCompletion_pair_ext p
        intro y
        rw [hxd,← hself y,omegaHaarCompletion_pair_difference_right,
            omegaHaarCompletion_pair_scale_right,hself y (A v),hself y v,
            show A (A v) = A v from ff_r249_sibling_sum_idem p a b hd v,
            omegaHaarCompletion_pair_scale_right,right_distrib,one_mul,neg_mul]
    refine ⟨hvx,hxx,?_,?_⟩
    · change R p q (R p b (R p a v)) = _
      rw [ff_r249_sibling_reflection_product p a b hd v]
      apply omegaHaarCompletion_pair_ext p
      intro y
      rw [omegaHaarCompletion_pair_reflection_right,
          omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_scale,hv,he]
      change T * B p y (D p v (S p T (S p l v))) + -B p y (D p v (S p T (A v))) = _
      rw [← hsplit]
      simp only [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
          omegaHaarCompletion_pair_add_right]
      let t := PE.one+PE.one
      let k := PE.var o
      let a := PE.var TreeN.one
      let b := PE.var (TreeN.succ TreeN.one)
      have c : polyCheck (t*(a+-(t*(k*a))) + -(a+-(t*(k*a+b))))
          ((PE.one + -(t*k))*a+t*b) = true := by decide +kernel
      exact polyCheck_sound (ρ := lookup [l,B p y v,B p y x]) c
    · change R p q (R p b (R p a x)) = _
      have hp := (ff_r249_sibling_dark_eigenlift p q a b hd v l he).2
      change P p q (R p b (R p a x)) = _ at hp
      apply omegaHaarCompletion_pair_ext p
      intro y
      rw [omegaHaarCompletion_pair_reflection_right,hp,
          ff_r249_sibling_reflection_product p a b hd x]
      change T * B p y (S p (-(T*(l+-(l*l)))) v) + - B p y (D p x (S p T (A x))) = _
      rw [ax,← hsplit]
      simp only [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
          omegaHaarCompletion_pair_add_right]
      let t := PE.one+PE.one
      let k := PE.var o
      let a := PE.var TreeN.one
      let b := PE.var (TreeN.succ TreeN.one)
      have c : polyCheck (t*((-(t*(k+-(k*k))))*a) + -(b+-(t*((PE.one+-k)*(k*a+b)))))
          ((-(t*(k+-(k*k))))*a+(PE.one+-(t*k))*b) = true := by decide +kernel
      exact polyCheck_sound (ρ := lookup [l,B p y v,B p y x]) c

theorem ff_r249_ternary_quaternary_shared_rotation (p : N) (side : Bool) :
    let a := ffSibA p ffSibC0
    let b := ffSibA p ffSibC1
    let q := ffSibQ p
    let e := ffSibV p ffSibC0
    let f := ffSibV p ffSibC1
    let v := if side then D p e f else G p e f
    let l := if side then ofQ ffSibLarge else ofQ ffSibSmall
    let x := omegaHaarCompletion_residual p q (ffSiblingSum p a b v)
    let u := p3psWord p [a,b,q]
    B p v x = 𝟘 ∧ B p x x = (l + -(l*l))*B p v v ∧
        u v = G p (S p (𝟙 + -(T*l)) v) (S p T x) ∧
        u x = G p (S p (-(T*(l + -(l*l)))) v) (S p (𝟙 + -(T*l)) x) := by
    dsimp only
    let a := ffSibA p ffSibC0
    let b := ffSibA p ffSibC1
    let q := ffSibQ p
    let e := ffSibV p ffSibC0
    let f := ffSibV p ffSibC1
    have hd : R251EdgeDisjoint a b :=
        p3gp_sibling_disjoint p ffSibFour ffSibFour o TreeN.one (by decide)
    have h := ff_sib_eigen p
    have he : P p q e = e := r249_eval_fixed p ffSibThree [] ffSibC0
    have hf : P p q f = f := r249_eval_fixed p ffSibThree [] ffSibC1
    cases side
    · simp only [Bool.false_eq_true,ite_false]
      exact ff_r249_sibling_defect_plane p q a b hd (G p e f) (ofQ ffSibSmall)
          (by rw [omegaHaarCompletion_reminimize_add,he,hf]) h.1
    · simp only [ite_true]
      exact ff_r249_sibling_defect_plane p q a b hd (D p e f) (ofQ ffSibLarge)
          (by rw [omegaHaarCompletion_reminimize_difference,he,hf]) h.2

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_r249_sibling_defect_plane

#print axioms LocalStar.Rootless.ff_r249_ternary_quaternary_shared_rotation
