import GapCheck
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.Occupation.GapCheck
namespace CNNA.Resonant
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "A" => omegaHaarCompletion_add
local notation "Z" => omegaHaarCompletion_zero
local notation "W" => omegaHaarCompletion_responseStep
local notation "I" => OmegaHaarAnchorIndex
variable (p : N) (a b : I)
def energyOp (x : H p) := A p (S p omegaRealTwo x) (levelOp p a b x)
theorem self (x y : H p) : B p (energyOp p a b x) y = B p x (energyOp p a b y) := by
    rw [energyOp,energyOp,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,levelSelf]
theorem square (x : H p) :
    B p x (energyOp p a b x) = omegaHaarCompletion_energy p (A p x (W p a b x)) := by
    rw [← omegaHaarCompletion_pair_self,energyOp,levelOp,omegaHaarCompletion_pair_add_left,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_responseStep_pair,
        ← omegaHaarCompletion_responseStep_reverseAdjoint p a b x x,omegaRealTwo,right_distrib,one_mul]
    rw [add_assoc,add_assoc,add_comm (B p (W p a b x) x) (B p x x),add_left_comm]
    rw [add_left_comm (B p x x) (B p x (W p a b x))]
theorem positive (x : H p) : 𝟘 ≤ B p x (energyOp p a b x) := by
    rw [square]
    exact omegaHaarCompletion_energy_nonneg _ _
theorem conserved (x y : H p) :
    B p (W p a b x) (energyOp p a b (W p a b y)) = B p x (energyOp p a b y) := by
    rw [energyOp,energyOp,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,levelComm,
        omegaHaarCompletion_responseStep_pair,omegaHaarCompletion_responseStep_pair]
def cost (l : F) := omegaRealTwo * omegaRealTwo * l
theorem mode {x : H p} {l : F} (h : OmegaHaarAngleMode p a b l x) :
    Sharp p (energyOp p a b) x (cost l) := by
    have e := responseLevel p h
    unfold Sharp at *
    apply omegaHaarCompletion_pair_ext p
    intro u
    rw [energyOp,e,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_scale_right,← right_distrib,level,add_comm omegaRealTwo,
        add_assoc,add_comm (-omegaRealTwo),add_neg_cancel,add_zero]
    rw [omegaHaarCompletion_pair_scale_right]; rfl
def half : F := TreeR.ofQ (eps (K := QStar) TreeN.one)
def four : F := omegaRealTwo * omegaRealTwo
theorem prices :
    cost 𝟘 = 𝟘 ∧ cost omegaHaarBinarySpectralLambda = half ∧ cost 𝟙 = four := by
    refine ⟨mul_zero _,?_,mul_one _⟩
    unfold cost omegaRealTwo omegaHaarBinarySpectralLambda half
    rw [← ofQ_one,← ofQ_add,← ofQ_mul,← ofQ_mul]
    apply congrArg TreeR.ofQ
    rw [mul_assoc,right_distrib _ _ (eps (s (s TreeN.one))),one_mul,eps_succ_add,right_distrib,one_mul,eps_succ_add]
theorem halfUnit : half + half = 𝟙 := by
    rw [half,← ofQ_add,← ofQ_one]
    exact congrArg TreeR.ofQ ((eps_succ_add o).trans eps_zero)
theorem sorted : (𝟘 : F) < half ∧ half < four := by
    unfold half four omegaRealTwo
    rw [← ofQ_zero,← ofQ_one,← ofQ_add,← ofQ_mul]
    exact ⟨ofQ_lt_ofQ (by decide +kernel),ofQ_lt_ofQ (by decide +kernel)⟩
def free := energyOp p (omegaHaarWitnessBinaryIndex p) (omegaHaarWitnessTernaryIndex p)
def low := r227BranchVector p TreeN.one
def mid := omegaHaarBinarySpectralVector p
def high := r227BranchVector p o
theorem ground : Sharp p (free p) (low p) 𝟘 := prices.1 ▸ mode p _ _ (r227_angle_mode_zero p).1
theorem first : Sharp p (free p) (mid p) half := prices.2.1 ▸ mode p _ _ (r96E_P55 p).1
theorem upper : Sharp p (free p) (high p) four := prices.2.2 ▸ mode p _ _ (r227_angle_mode_one p).1

local notation "D" => omegaHaarCompletion_difference
def value (x : H p) := B p x (energyOp p a b x)
def norm (x : H p) := B p x x
def next (x : H p × H p) := (W p a b x.1,W p b a x.2)
def light (x : H p × H p) := A p x.1 x.2
def matter (x : H p × H p) := D p x.1 x.2
theorem inverse (x : H p × H p) : next p b a (next p a b x) = x := by
    dsimp only [next]
    rw [omegaHaarCompletion_responseStep_inverse,omegaHaarCompletion_responseStep_inverse]
theorem reverseValue (x : H p) : value p a b (W p b a x) = value p a b x := by
    have e := conserved p a b (W p b a x) (W p b a x)
    rw [omegaHaarCompletion_responseStep_inverse] at e
    exact e.symm
theorem plus (x y : H p) :
    energyOp p a b (A p x y) = A p (energyOp p a b x) (energyOp p a b y) := by
    apply omegaHaarCompletion_pair_ext p
    intro u
    rw [← self,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,self,self]
theorem minus (x y : H p) :
    energyOp p a b (D p x y) = D p (energyOp p a b x) (energyOp p a b y) := by
    apply omegaHaarCompletion_pair_ext p
    intro u
    rw [← self,omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,self,self]
theorem rectangle (x y u v : F) :
    (x + -y + -(u + -v)) + (x+y+(u+v)) = (x+x)+(v+v) := by
    rw [Traces.rearrange,add_comm u v,neg_add,neg_neg,add_comm (-u),
        Traces.rearrange x,Traces.rearrange v,add_comm (-y),add_comm (-u),
        add_neg_cancel,add_neg_cancel,add_zero,add_zero]
theorem splitValue (x : H p × H p) :
    value p a b (matter p x) + value p a b (light p x) =
        (value p a b x.1 + value p a b x.1) + (value p a b x.2 + value p a b x.2) := by
    unfold value matter light
    rw [minus,plus,omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_left,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right]
    exact rectangle _ _ _ _
theorem exchange (x : H p × H p) :
    value p a b (matter p (next p a b x)) + value p a b (light p (next p a b x)) =
    value p a b (matter p x) + value p a b (light p x) := by
    rw [splitValue,splitValue]
    have h : value p a b (W p a b x.1) = value p a b x.1 := conserved p a b _ _
    dsimp only [next]
    rw [h,reverseValue]
theorem quiet (x : H p) : matter p (x,x) = Z p :=
    (omegaHaarCompletion_difference_zero_iff p x x).mpr rfl
theorem debit (x : H p) :
    value p a b (matter p (next p a b (x,x))) + value p a b (light p (next p a b (x,x))) =
        value p a b (light p (x,x)) := by
    rw [exchange,quiet,show value p a b (Z p) = 𝟘 from omegaHaarCompletion_pair_zero_left _ _,zero_add]
theorem reflectEnergy (x : H p) :
    value p a b x + omegaHaarCompletion_energy p (D p x (W p a b x)) = four * norm p x := by
    unfold value
    rw [square,add_comm,omegaHaarCompletion_parallelogram,← omegaHaarCompletion_pair_self,
        ← omegaHaarCompletion_pair_self,omegaHaarCompletion_responseStep_pair]
    unfold norm four omegaRealTwo
    rw [mul_assoc,right_distrib _ _ (B p x x),one_mul,right_distrib,one_mul]
theorem powerOnMode {x : H p} {l : F} (h : OmegaHaarAngleMode p a b l x) :
    value p a b x = cost l * norm p x := by
    have e := mode p a b h
    unfold Sharp at e
    rw [value,e,omegaHaarCompletion_pair_scale_right]; rfl
theorem block (x : H p) :
    norm p (matter p (next p a b (x,x))) + norm p (light p (next p a b (x,x))) =
        four * norm p x := by
    dsimp only [norm,matter,light,next]
    rw [omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self,
        omegaHaarCompletion_parallelogram,← omegaHaarCompletion_pair_self,
        ← omegaHaarCompletion_pair_self,omegaHaarCompletion_responseStep_pair,
        omegaHaarCompletion_responseStep_pair,four,omegaRealTwo,mul_assoc,
        right_distrib _ _ (B p x x),one_mul,right_distrib,one_mul]
theorem aperture {x : H p} {l : F} (h : OmegaHaarAngleMode p a b l x) :
    norm p (matter p (next p a b (x,x))) + (level l * level l) * norm p x =
        four * norm p x := by
    have e : light p (next p a b (x,x)) = S p (level l) x := responseLevel p h
    have f := block p a b x
    unfold norm at f
    rw [e,omegaHaarCompletion_pair_scale_left,
        omegaHaarCompletion_pair_scale_right,← mul_assoc] at f
    exact f

theorem blind {x : H p} {l : F} (h : OmegaHaarAngleMode p a b l x)
        (e : level l * level l = four) : matter p (next p a b (x,x)) = Z p := by
    have q := aperture p a b h
    rw [e] at q
    have t : norm p (matter p (next p a b (x,x))) = 𝟘 :=
        add_right_cancel (q.trans (zero_add _).symm)
    apply omegaHaarNamedEnergyCompletion_pinned_injective p
    exact ((omegaHaarCompletion_pair_self_zero p _).mp t).trans (omegaHaarCompletion_zero_pinned p).symm
local notation "α₀" => omegaHaarWitnessBinaryIndex
local notation "β₀" => omegaHaarWitnessTernaryIndex
def out (x : H p) := matter p (next p (α₀ p) (β₀ p) (x,x))
theorem endpoints : out p (low p) = Z p ∧ out p (high p) = Z p := by
    refine ⟨blind p _ _ (r227_angle_mode_zero p).1 ?_,blind p _ _ (r227_angle_mode_one p).1 ?_⟩
    · rw [levelValues.2,neg_mul,mul_neg,neg_neg]; rfl
    · rw [levelValues.1]; rfl
def three : F := omegaRealTwo + 𝟙
def seven : F := four + three
def nine : F := three * three
theorem doubleLevel :
    omegaRealTwo * level omegaHaarBinarySpectralLambda = -three := by
    rw [level,show omegaRealTwo * omegaRealTwo * omegaHaarBinarySpectralLambda = half from prices.2.1,
        omegaRealTwo,right_distrib,one_mul,Traces.rearrange,halfUnit,neg_add,three,omegaRealTwo]
    rw [← neg_add,← neg_add,add_assoc 𝟙 𝟙 (𝟙 + 𝟙),neg_add,← add_assoc,add_neg_cancel,zero_add,add_assoc]
theorem nineSquare :
    four * (level omegaHaarBinarySpectralLambda * level omegaHaarBinarySpectralLambda) = nine := by
    rw [four,mul_mul_mul_comm,doubleLevel,neg_mul,mul_neg,neg_neg]; rfl
theorem sixteen : four * four = seven + nine := by
    unfold seven nine three four omegaRealTwo
    simp only [right_distrib,one_mul,add_assoc]
theorem exactShare : four * norm p (out p (mid p)) = seven * norm p (mid p) := by
    have e := aperture p _ _ (r96E_P55 p).1
    have q := congrArg (fun t => four * t) e
    rw [left_distrib,← mul_assoc four (level _ * level _),nineSquare,← mul_assoc four four,
        sixteen,right_distrib] at q
    exact add_right_cancel q
theorem reaches : out p (mid p) ≠ Z p := by
    intro h
    have e := exactShare p
    rw [h,norm,omegaHaarCompletion_pair_zero_left,mul_zero] at e
    have z : seven ≠ 𝟘 := by
        have q : 𝟘 < seven := by
            unfold seven four three omegaRealTwo
            rw [← ofQ_zero,← ofQ_one,← ofQ_add,← ofQ_mul,← ofQ_add,← ofQ_add]
            exact ofQ_lt_ofQ (by decide +kernel)
        intro hz
        rw [hz] at q
        exact TreeR.lt_irrefl _ q
    have t := TreeR.eq_zero_of_mul_eq_zero_of_ne z e.symm
    apply (r96E_P55 p).2
    apply omegaHaarNamedEnergyCompletion_pinned_injective p
    exact ((omegaHaarCompletion_pair_self_zero p _).mp t).trans (omegaHaarCompletion_zero_pinned p).symm

theorem intertwine (x : H p) :
    energyOp p a b (W p a b x) = W p a b (energyOp p a b x) := by
    apply omegaHaarCompletion_pair_ext p
    intro u
    have e := conserved p a b (W p b a u) x
    rw [omegaHaarCompletion_responseStep_inverse] at e
    rw [e,omegaHaarCompletion_responseStep_reverseAdjoint]
theorem carry {x : H p} {r : F} (h : Sharp p (energyOp p a b) x r) :
    Sharp p (energyOp p a b) (W p a b x) r := by
    unfold Sharp at *
    rw [intertwine,h]
    apply omegaHaarCompletion_pair_ext p
    intro u
    rw [← omegaHaarCompletion_responseStep_reverseAdjoint p b a,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_responseStep_reverseAdjoint]
theorem backwards {x : H p} {r : F} (h : Sharp p (energyOp p a b) x r) :
    Sharp p (energyOp p a b) (W p b a x) r := by
    have e (u : H p) : energyOp p b a u = energyOp p a b u := by
        rw [energyOp,energyOp,levelOp,levelOp,omegaHaarCompletion_add_comm p (W p b a u)]
    unfold Sharp at *
    rw [← e]
    apply carry
    rw [Sharp,e,h]
theorem channelLevel {x : H p} {r : F} (h : Sharp p (energyOp p a b) x r) :
    Sharp p (energyOp p a b) (matter p (next p a b (x,x))) r := by
    have e := carry p a b h
    have f := backwards p a b h
    unfold Sharp at *
    dsimp only [matter,next]
    rw [minus,e,f]
    apply omegaHaarCompletion_pair_ext p
    intro u
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_difference_right,left_distrib,mul_neg]
theorem materialPrice : value p (α₀ p) (β₀ p) (out p (mid p)) = half * norm p (out p (mid p)) := by
    have e : free p (out p (mid p)) = S p half (out p (mid p)) := channelLevel p _ _ (first p)
    unfold free at e
    rw [value,e,omegaHaarCompletion_pair_scale_right]; rfl
theorem initialNorm (x : H p) : norm p (light p (x,x)) = four * norm p x := by
    dsimp only [light,norm]
    rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
        four,omegaRealTwo,mul_assoc,right_distrib _ _ (B p x x),one_mul,right_distrib,one_mul]
theorem fraction :
    (four * four) * norm p (out p (mid p)) = seven * norm p (light p (mid p,mid p)) := by
    rw [mul_assoc,exactShare,initialNorm,mul_left_comm]
theorem inputPrice (x : H p) :
    value p a b (light p (x,x)) = four * value p a b x := by
    have e := splitValue p a b (x,x)
    rw [quiet,show value p a b (Z p) = 𝟘 from omegaHaarCompletion_pair_zero_left _ _,zero_add] at e
    dsimp only at e
    rw [e,four,omegaRealTwo,mul_assoc,right_distrib _ _ (value p a b x),one_mul,right_distrib,one_mul]
theorem energyShare :
    (four * four) * value p (α₀ p) (β₀ p) (out p (mid p)) =
        seven * value p (α₀ p) (β₀ p) (light p (mid p,mid p)) := by
    have e : value p (α₀ p) (β₀ p) (mid p) = half * norm p (mid p) := by
        have h := first p
        unfold Sharp free at h
        rw [value,h,omegaHaarCompletion_pair_scale_right]; rfl
    rw [materialPrice,inputPrice,e,mul_left_comm (four * four) half,mul_assoc four four,
        exactShare,mul_left_comm four seven,mul_left_comm four half,mul_left_comm half seven]
theorem echo (x : H p) :
    matter p (next p a b (next p a b (x,x))) =
        levelOp p a b (matter p (next p a b (x,x))) := by
    apply omegaHaarCompletion_pair_ext p
    intro u
    dsimp only [matter,next]
    rw [← levelSelf,levelOp,omegaHaarCompletion_pair_add_left,
        omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_responseStep_pair,
        omegaHaarCompletion_responseStep_pair,omegaHaarCompletion_responseStep_reverseAdjoint,
        omegaHaarCompletion_responseStep_reverseAdjoint,add_comm (B p u x),
        Traces.rearrange,add_neg_cancel,add_zero,add_comm]
def again (x : H p) := matter p (next p (α₀ p) (β₀ p) (next p (α₀ p) (β₀ p) (x,x)))
theorem secondShare : four * norm p (again p (mid p)) = nine * norm p (out p (mid p)) := by
    have e : energyOp p (α₀ p) (β₀ p) (out p (mid p)) = S p half (out p (mid p)) :=
        channelLevel p _ _ (first p)
    have t : again p (mid p) = S p (level omegaHaarBinarySpectralLambda) (out p (mid p)) := by
        rw [again,echo]
        apply omegaHaarCompletion_pair_ext p
        intro u
        have j := congrArg (B p u) e
        rw [energyOp,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
            omegaHaarCompletion_pair_scale_right] at j
        rw [omegaHaarCompletion_pair_scale_right,level,show omegaRealTwo * omegaRealTwo * omegaHaarBinarySpectralLambda = half from prices.2.1, right_distrib,neg_mul]
        change B p u (levelOp p (α₀ p) (β₀ p) (out p (mid p))) = _
        rw [← j,add_comm (omegaRealTwo * _),add_assoc,add_neg_cancel,add_zero]
    rw [t,norm,omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
        ← mul_assoc (level _),← mul_assoc four,nineSquare]; rfl
theorem twiceReached : again p (mid p) ≠ Z p := by
    intro h
    have e := secondShare p
    rw [h,norm,omegaHaarCompletion_pair_zero_left,mul_zero] at e
    have z : nine ≠ 𝟘 := by
        have q : 𝟘 < nine := by
            unfold nine three omegaRealTwo
            rw [← ofQ_zero,← ofQ_one,← ofQ_add,← ofQ_add,← ofQ_mul]
            exact ofQ_lt_ofQ (by decide +kernel)
        intro hz
        rw [hz] at q
        exact TreeR.lt_irrefl _ q
    have t := TreeR.eq_zero_of_mul_eq_zero_of_ne z e.symm
    apply reaches p
    apply omegaHaarNamedEnergyCompletion_pinned_injective p
    exact ((omegaHaarCompletion_pair_self_zero p _).mp t).trans (omegaHaarCompletion_zero_pinned p).symm

def alternative (x : H p) := omegaHaarCompletion_energy p (D p x (W p a b x))
theorem otherInvariant (x : H p) :
    𝟘 ≤ alternative p a b x ∧ alternative p a b (W p a b x) = alternative p a b x := by
    refine ⟨omegaHaarCompletion_energy_nonneg _ _,?_⟩
    have e := reflectEnergy p a b (W p a b x)
    unfold value norm at e
    rw [conserved,omegaHaarCompletion_responseStep_pair] at e
    exact add_left_cancel (e.trans (reflectEnergy p a b x).symm)
theorem otherZero :
    value p (α₀ p) (β₀ p) (low p) = 𝟘 ∧
    alternative p (α₀ p) (β₀ p) (high p) = 𝟘 := by
    constructor
    · have h := ground p
      unfold Sharp free at h
      rw [value,h,omegaHaarCompletion_pair_scale_right,zero_mul]
    have h := upper p
    unfold Sharp free at h
    have e := reflectEnergy p (α₀ p) (β₀ p) (high p)
    rw [value,h,omegaHaarCompletion_pair_scale_right] at e
    exact add_left_cancel (e.trans (add_zero _).symm)
end CNNA.Resonant
