import Phase3_0212.CL104Outlet
import Phase3_0184.GenesisDRPProtectedBridge
import Phase3_0185.GenesisDRPReservoirPhase

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open Energy
namespace CNNA.AutoPhase

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "i2" => s (s o)
local notation "i4" => s (s i2)
local notation "R" => TreeR QStar
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "Z" => omegaHaarCompletion_zero
local notation "E" => omegaHaarCompletion_energy
local notation "W" => ffDRPProtectedRound
local notation "C" => ffDRPRegisterCut
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable (p : N) (g : FFLateralSite)

theorem dark (f : TreeN) (h : g.arity = o) (a t : R) (xs bs : List R) (b : Bool) :
    P p (C g b) (ffDRPState p g f a t xs bs) = Z p := by
    let l := ffDRPRegisterLane g b
    have hr : TreeN.PathLE i2 l.out.idx := by
        cases b
        · exact TreeN.le_refl _
        · change TreeN.PathLE i2 i4
          decide
    have hn (a : Child (r248Arity g.arity)) : l.out.idx ≠ a.idx := by
        have ha : TreeN.PathLT a.idx (s (s g.arity)) := a.lt
        have hb : TreeN.PathLT a.idx i2 :=
            (congrArg (fun k => TreeN.PathLT a.idx (s (s k))) h) ▸ ha
        exact fun e => TreeN.lt_irrefl _ (e ▸ TreeN.lt_of_lt_of_le hb hr)
    have hd (a : Child (r248Arity g.arity)) :
        R251EdgeDisjoint (C g b) (ffBufferRead g.node g.arity a) := by
        cases b <;> apply r188SeparatedCones_disjoint <;>
            exact omega_distinct_child_cones o g.node _ _ (hn a)
    have ho : P p (C g b) (ffLateralOut p g o) = Z p := by
        have e : P p (ffBufferRead g.node g.arity g.out) (ffLateralOut p g o) =
            ffLateralOut p g o := ff_buffer_read_same p g.node g.arity g.out o
        rw [← e]
        exact omegaHaarCompletion_reminimize_disjoint_zero p _ _ _ (hd g.out)
    have ht (j : TreeN) (xs : List R) : P p (C g b) (ffDRPTrain p g j xs) = Z p := by
        induction xs generalizing j with
        | nil => exact omegaHaarCompletion_reminimize_zero p _
        | cons a xs ih =>
            have hm : P p (C g b) (ffLateralIn p g j) = Z p := by
                have e : P p (ffBufferRead g.node g.arity g.inlet) (ffLateralIn p g j) =
                    ffLateralIn p g j := ff_buffer_read_same p g.node g.arity g.inlet j
                rw [← e]
                exact omegaHaarCompletion_reminimize_disjoint_zero p _ _ _ (hd g.inlet)
            rw [ffDRPTrain,omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
                hm,omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_zero_add,ih]
    have hf : R251EdgeDisjoint (C g b) (ffRecordForeign g f) := by
        have hs (c : Child (r248Arity i4)) (hc : c.idx ≠ g.out.idx) :
            R251EdgeDisjoint (ffBufferRead g.node i4 c) (ffRecordForeign g f) := by
            apply r188SeparatedCones_disjoint
            intro v hv
            obtain ⟨t,he⟩ := hv.2
            let a : Child (r248Arity g.arity) := Child.first (TreeN.zero_lt_succ (s g.arity))
            have he' : OmegaInCone o (omegaStep o g.node g.out.idx) v := by
                refine ⟨t ++ [a.idx],?_⟩
                rw [← omega_descend_comp]
                exact he
            exact omega_distinct_child_cones o g.node _ _ hc v ⟨hv.1,he'⟩
        cases b
        · exact hs (ffDRPRegisterLane g false).out (hn g.out)
        · exact hs (ffDRPRegisterLane g true).out (hn g.out)
    have hv : P p (C g b) (ffRecordTransverse p g f) = Z p := by
        unfold ffRecordTransverse omegaHaarAngleTransverse
        rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_disjoint_zero p _ _ _ hf,
            omegaHaarCompletion_reminimize_scale,ho,omegaHaarCompletion_scale_zeroVector]
        exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl
    have hb (j : TreeN) (ys : List R) : P p (C g b) (ffDRPBank p g j ys) = Z p := by
        induction ys generalizing j with
        | nil => exact omegaHaarCompletion_reminimize_zero p _
        | cons u us ih =>
            have hm : P p (C g b) (ffLateralOut p g (s j)) = Z p := by
                have e : P p (ffBufferRead g.node g.arity g.out) (ffLateralOut p g (s j)) =
                    ffLateralOut p g (s j) := ff_buffer_read_same p g.node g.arity g.out _
                rw [← e]
                exact omegaHaarCompletion_reminimize_disjoint_zero p _ _ _ (hd g.out)
            rw [ffDRPBank,omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
                hm,omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_zero_add,ih]
    unfold ffDRPState
    simp only [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,ho,hv,ht,hb,
        omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_add_zero]

def c : QStar := ffDRPCQ
def d : QStar := ffDRPDQ
def a : QStar := c*d
def u : QStar := d+(d+d)*d
def plus : QStar := a*c+c*d
def minus : QStar := -(a*c+(-c)*d)

def initial (t : QStar) : H p :=
    ffDRPState p g TreeN.one (ofQ a) (ofQ t) [ofQ u,𝟘,𝟘,𝟘] [𝟘,𝟘]

def pairOut (t : QStar) : R × R :=
    (ffDRPEmit g TreeN.one (ofQ u) (ffDRPNext g TreeN.one (ofQ a) (ofQ t)),
      ffDRPEmit g TreeN.one (ofQ a) (ofQ t))

theorem values (h : g.arity = o) (t : QStar) :
    pairOut g t = (ofQ (u*c+(a*(-(𝟙+𝟙))+t*c)*d),ofQ (a*c+t*d)) := by
    obtain ⟨v,w⟩ := ff_drp_binary_ternary_coeffs g h
    unfold pairOut ffDRPEmit ffDRPNext
    rw [v,w]
    simp only [ofQ_add,ofQ_mul,ofQ_neg,ofQ_one,omegaRealTwo,c,d]

open PolyId
local notation "X" => PE.var TreeN.zero
local notation "Y" => PE.var (TreeN.succ TreeN.zero)
theorem signs (h : g.arity = o) :
    pairOut g c = (ofQ plus,ofQ plus) ∧ pairOut g (-c) = (ofQ minus,-ofQ minus) := by
    rw [values g h,values g h,minus,← ofQ_neg,neg_neg]
    refine ⟨Prod.ext ?_ rfl,Prod.ext ?_ rfl⟩
    · have h1 : polyCheck ((Y+(Y+Y)*Y)*X+(X*Y*(-(PE.one+PE.one))+X*X)*Y)
          (X*Y*X+X*Y) = true := by decide +kernel
      simp only [u,a,plus,ofQ_add,ofQ_mul,ofQ_neg,ofQ_one]
      exact polyCheck_sound (ρ := lookup [ofQ c,ofQ d]) h1
    · have h2 : polyCheck ((Y+(Y+Y)*Y)*X+(X*Y*(-(PE.one+PE.one))+(-X)*X)*Y)
          (-(X*Y*X+(-X)*Y)) = true := by decide +kernel
      simp only [u,a,ofQ_add,ofQ_mul,ofQ_neg,ofQ_one]
      exact polyCheck_sound (ρ := lookup [ofQ c,ofQ d]) h2

theorem nonzero : plus ≠ 𝟘 ∧ minus ≠ 𝟘 := by
    have hc : c ≠ 𝟘 := of_decide_eq_false (inst := decEqK _ _) rfl
    have hd : d ≠ 𝟘 := of_decide_eq_false (inst := decEqK _ _) rfl
    have ha : a ≠ 𝟘 := mul_ne_zero' hc hd
    constructor
    · change a*c+a ≠ 𝟘
      rw [show a*c+a=a*(c+𝟙) by rw [left_distrib,mul_one]] 
      exact mul_ne_zero' ha (of_decide_eq_false (inst := decEqK _ _) rfl)
    · unfold minus
      rw [neg_mul,neg_add,neg_neg]
      change -(a*c)+a ≠ 𝟘
      rw [show -(a*c)+a=a*(-c+𝟙) by rw [left_distrib,mul_one,mul_neg]]
      exact mul_ne_zero' ha (of_decide_eq_false (inst := decEqK _ _) rfl)
theorem ready (h : g.arity = o) : TreeN.PathLE g.arity TreeN.one := by
    rw [h]
    exact TreeN.zero_le _

def scan (t : QStar) := W p g TreeN.one (initial p g t)

def result (t : QStar) (b : Bool) :=
    E p (P p (C g b) (W p g TreeN.one (scan p g t)))

theorem stage (h : g.arity = o) (t : QStar) :
    ∃ r : R, scan p g t = ffDRPState p g TreeN.one 𝟘 r [𝟘,𝟘] [(pairOut g t).1,(pairOut g t).2] := by
    have e := ff_drp_protected_driven_block p g h TreeN.one (ready g h)
      (ofQ a) (ofQ t) (ofQ u) 𝟘 𝟘 𝟘 [𝟘,𝟘]
    dsimp only at e
    rw [neg_zero,add_zero,ffDRPStored,omegaHaarCompletion_scale_zero,
      omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero,omegaHaarCompletion_add_zero] at e
    exact ⟨_,e⟩

theorem silent (h : g.arity = o) (t : QStar) (b : Bool) :
    P p (C g b) (initial p g t) = Z p ∧ P p (C g b) (scan p g t) = Z p := by
    obtain ⟨r,e⟩ := stage p g h t
    rw [e]
    exact ⟨dark p g _ h _ _ _ _ b,dark p g _ h _ _ _ _ b⟩

theorem write (h : g.arity = o) (t : QStar) (l r : R)
    (matchPair : pairOut g t = (l+r,l + -r)) :
    result p g t false = l*l*(𝟙+𝟙) ∧ result p g t true = r*r*(𝟙+𝟙) := by
    obtain ⟨m,e⟩ := stage p g h t
    rw [matchPair] at e
    dsimp only at e
    unfold result
    rw [e,ff_drp_protected_driven_block p g h TreeN.one (ready g h) 𝟘 m 𝟘 𝟘 l r [],
      omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_add,
      dark p g _ h, dark p g _ h,omegaHaarCompletion_zero_add,omegaHaarCompletion_zero_add]
    exact ff_drp_protected_fixed_energy p g l r i2

theorem energyPos (q : QStar) (h : q ≠ 𝟘) : 𝟘 < ofQ q*ofQ q*(𝟙+𝟙) := by
    rw [← ofQ_mul,← ofQ_zero]
    apply TreeR.mul_pos
    · exact TreeR.ofQ_lt_ofQ (mul_self_pos h)
    · have e := TreeR.add_lt_add_right (𝟙 : R) TreeR.zero_lt_one
      rw [zero_add] at e
      exact TreeR.lt_trans TreeR.zero_lt_one e

theorem opposite (h : g.arity = o) :
    (𝟘 < result p g c false ∧ result p g c true = 𝟘) ∧
    (result p g (-c) false = 𝟘 ∧ 𝟘 < result p g (-c) true) := by
    have v := write p g h c (ofQ plus) 𝟘 (by rw [neg_zero,add_zero]; exact (signs g h).1)
    have w := write p g h (-c) 𝟘 (ofQ minus) (by rw [zero_add,zero_add]; exact (signs g h).2)
    rw [v.1,v.2,w.1,w.2,zero_mul,zero_mul]
    exact ⟨⟨energyPos _ nonzero.1,rfl⟩,
      ⟨rfl,energyPos _ nonzero.2⟩⟩

def inlet := ffBufferRead g.node g.arity g.inlet
def packet := S p (ofQ u) (ffLateralIn p g o)
def cell (t : QStar) := ffDRPFuelCell p g TreeN.one o (ofQ a) (ofQ t)

theorem decomposition (t : QStar) : initial p g t = A p (cell p g t) (packet p g) := by
    simp only [initial,ffDRPState,ffDRPTrain,ffDRPBank,omegaHaarCompletion_scale_zero,
      omegaHaarCompletion_add_zero]
    rfl

theorem source (t : QStar) : P p (inlet g) (initial p g t) = packet p g := by
    rw [decomposition,omegaHaarCompletion_reminimize_add]
    have v : P p (inlet g) (cell p g t) = Z p := ff_drp_fuel_inlet_dark p g _ _ _
    rw [v,omegaHaarCompletion_zero_add,packet,omegaHaarCompletion_reminimize_scale]
    exact congrArg (S p (ofQ u)) (ff_buffer_read_same p g.node g.arity g.inlet o)

theorem ledger (t : QStar) : E p (initial p g t) = E p (packet p g) + E p (cell p g t) := by
    rw [omegaHaarCompletion_reminimize_pythagoras p (inlet g) (initial p g t),source]
    have v : omegaHaarCompletion_residual p (inlet g) (initial p g t) = cell p g t := by
        unfold omegaHaarCompletion_residual
        rw [source,decomposition]
        apply omegaHaarCompletion_pair_ext p
        intro z
        rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_add_right,
          add_assoc,add_neg_cancel,add_zero]
    rw [v]

theorem same (h : g.arity = o) :
    P p (inlet g) (initial p g c) = P p (inlet g) (initial p g (-c)) ∧
    P p (ffDRPFuelVisible g) (initial p g c) = P p (ffDRPFuelVisible g) (initial p g (-c)) ∧
    E p (initial p g c) = E p (initial p g (-c)) := by
    refine ⟨(source p g c).trans (source p g (-c)).symm,
      ff_drp_same_local_initial p g _ (ready g h) _ _ _ _ _,?_⟩
    rw [ledger,ledger,cell,cell,ofQ_neg]
    exact congrArg (fun r : R => E p (packet p g) + r)
      (ff_drp_fuel_phase_equal_preparation p g _ o (ready g h) (ofQ a) (ofQ c)).2.2

theorem distinct :
    R251EdgeDisjoint (C g true) (C g false) := by
    apply r188SeparatedCones_disjoint
    exact omega_distinct_child_cones o g.node _ _ (Ne.symm (ffDRPRegisterSite g).outOut)

theorem conserved (h : g.arity = o) (x : H p) :
    E p (W p g TreeN.one x) = E p x := by
    rw [← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self]
    exact ff_drp_protected_round_isometry p g h TreeN.one x x

def memory (t : QStar) :=
    ffDRPNext g TreeN.one (ofQ u) (ffDRPNext g TreeN.one (ofQ a) (ofQ t))

def later (t : QStar) (b : Bool) :=
    E p (P p (C g b) (W p g TreeN.one (W p g TreeN.one (scan p g t))))

theorem afterTwo (h : g.arity = o) (t : QStar) (l r : R)
    (matchPair : pairOut g t = (l+r,l + -r)) :
    ∃ z : R, W p g TreeN.one (scan p g t) =
      A p (ffDRPState p g TreeN.one 𝟘 z [𝟘,𝟘]
        [ffDRPEmit g TreeN.one 𝟘 (ffDRPNext g TreeN.one 𝟘 (memory g t)),
         ffDRPEmit g TreeN.one 𝟘 (memory g t)]) (ffDRPStored p g l r i2) := by
    have e := ff_drp_protected_driven_block p g h TreeN.one (ready g h)
      (ofQ a) (ofQ t) (ofQ u) 𝟘 𝟘 𝟘 [𝟘,𝟘]
    dsimp only at e
    rw [neg_zero,add_zero,ffDRPStored,omegaHaarCompletion_scale_zero,
      omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero,omegaHaarCompletion_add_zero] at e
    change scan p g t = ffDRPState p g TreeN.one 𝟘 (memory g t) [𝟘,𝟘]
        [(pairOut g t).1,(pairOut g t).2] at e
    rw [matchPair] at e
    dsimp only at e
    rw [e,ff_drp_protected_driven_block p g h TreeN.one (ready g h) 𝟘 (memory g t) 𝟘 𝟘 l r []]
    refine ⟨ffDRPNext g TreeN.one 𝟘 (ffDRPNext g TreeN.one 𝟘 (memory g t)),?_⟩
    simp only [ffDRPState,ffDRPTrain,omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero]

theorem third (h : g.arity = o) (t : QStar) (l r v w : R)
    (first : pairOut g t = (l+r,l + -r))
    (x : ffDRPEmit g TreeN.one 𝟘 (ffDRPNext g TreeN.one 𝟘 (memory g t)) = v+w)
    (y : ffDRPEmit g TreeN.one 𝟘 (memory g t) = v + -w) :
    (l = 𝟘 → later p g t false = v*v*(𝟙+𝟙)) ∧
    (r = 𝟘 → later p g t true = w*w*(𝟙+𝟙)) := by
    obtain ⟨z,e⟩ := afterTwo p g h t l r first
    unfold later
    rw [e,x,y,ff_drp_protected_round_add,ff_drp_protected_retains p g h,
      ff_drp_protected_driven_block p g h TreeN.one (ready g h) 𝟘 z 𝟘 𝟘 v w []]
    simp only [omegaHaarCompletion_reminimize_add,dark p g _ h,omegaHaarCompletion_zero_add]
    constructor
    · intro hl
      rw [(ff_drp_fixed_register_reads p g l r i4).1,hl,omegaHaarCompletion_scale_zero,
        omegaHaarCompletion_add_zero]
      exact (ff_drp_protected_fixed_energy p g v w i2).1
    · intro hr
      rw [(ff_drp_fixed_register_reads p g l r i4).2,hr,omegaHaarCompletion_scale_zero,
        omegaHaarCompletion_add_zero]
      exact (ff_drp_protected_fixed_energy p g v w i2).2

theorem path (j : TreeN) :
    UnaryPath.iterate (ffRecordMixedStep p g TreeN.one) (s j) (ffLateralIn p g j) =
      ffLateralOut p g o := by
    induction j with
    | nil => exact (ff_drp_inlet_transport p g TreeN.one o).1
    | cons k n ih =>
      cases k
      change UnaryPath.iterate _ (s (s n)) (ffLateralIn p g (s n)) = _
      rw [cl104_orbit_succ_right p _ (s n),(ff_drp_inlet_transport p g TreeN.one n).2]
      exact ih

def site : FFLateralSite where
    z := TreeZ.zeroZ
    height := s o
    side := by decide
    address := []
    arity := o
    out := ⟨o, by decide⟩
    inlet := ⟨s o, by decide⟩
    separate := by decide

theorem exampleSite :
    (𝟘 < result p site c false ∧ result p site c true = 𝟘) ∧
    (result p site (-c) false = 𝟘 ∧ 𝟘 < result p site (-c) true) :=
    opposite p site rfl

end CNNA.AutoPhase
