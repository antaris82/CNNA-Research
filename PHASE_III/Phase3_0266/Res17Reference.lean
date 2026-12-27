import Phase3_0264.LiveLedger

open CSR CRing TField TOField TreeR ListOps LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent (mode)
open CNNA.SixArm (Site)
open CNNA.ClosedReturn
open CNNA.LoadedContact (pilot inlet_orth loaded)
open CNNA.ContactTreeN (turn turn_one)

namespace CNNA.Radiative.Echo

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "A" => omegaHaarCompletion_add
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "E" => omegaHaarCompletion_energy
local notation "P" => omegaHaarCompletion_reminimize
local notation "Z" => omegaHaarCompletion_zero
set_option maxHeartbeats 75000
set_option maxRecDepth 4096

variable (p : N) (c : Site) (b : TreeN)
local notation "g" => c.g.first
local notation "h" => c.g.second
local notation "L" => mode p g c.l
local notation "W" => ffLateralIn p h
local notation "J" => ffLateralOut p h o
local notation "Y" => ffLateralOut p h
local notation "R" => ffBufferRead c.g.second.node c.g.second.arity c.g.second.inlet
local notation "I" => slot p c.toPorts
local notation "H" => bank p c.toPorts
local notation "D" => record p c.toPorts
local notation "M" => fresh p c.toPorts
local notation "G" => step p c b
local notation "O" => orbit p c b
local notation "a" => cl104A b
local notation "q" => cl104Beta b

def input (r u t w : F) := A p (S p w (W o)) (arrived p c r u t)

theorem split (r u t w : F) :
    P p R (S p w (W o)) = S p w (W o) ∧ P p R (arrived p c r u t) = Z p := by
    have hl (j : TreeN) : P p R (L j) = Z p :=
        ff_buffer_read_cross p c.g.first.node c.g.first.arity c.g.secondIn c.l (Ne.symm c.si) j
    have hj : P p R J = Z p :=
        ff_buffer_read_cross p c.g.second.node c.g.second.arity c.g.second.inlet c.g.second.out (Ne.symm c.g.second.separate) o
    constructor
    · rw [omegaHaarCompletion_reminimize_scale,show P p R (W o) = W o from ff_buffer_read_same p c.g.second.node c.g.second.arity c.g.second.inlet o]
    · simp only [arrived,loaded,omegaHaarCompletion_reminimize_add,
          omegaHaarCompletion_reminimize_scale,hl,hj,omegaHaarCompletion_scale_zeroVector,
          omegaHaarCompletion_add_zero]

theorem blind (r u t w : F) (z : List OmegaHaarAnchorIndex)
    (hz : ∀ i, InL i z → p3accBoundaryAlphabet R i) (x : R181ResponseExpr)
    (hx : r185RegionExpr (r185ConeRegion R) x) :
    let obs := r181AlgebraClass p (p3dmPullWord z x)
    r185VectorState p (input p c r u t w) obs =
        r185VectorState p (input p c r u t (-w)) obs := by
    have hh (v : F) := p3dp_boundary_coherence_equal p R z hz x hx _ _
        (split p c r u t v).1 (split p c r u t v).2 𝟙
    simp only [cnna113CoherentRead,cnna113MixtureRead,one_mul] at hh
    dsimp only [input]
    rw [hh w,hh (-w)]
    simp only [r185VectorState,r181AlgebraRep_scale,omegaHaarCompletion_pair_scale_left,
        omegaHaarCompletion_pair_scale_right,neg_mul,mul_neg,neg_neg]

theorem initial (r u t w : F) :
    let z := input p c r u t w
    B p (L o) z = r ∧ pilot p c z = u ∧ I z = t ∧ H z = 𝟘 ∧ D z = 𝟘 ∧
        B p (W o) z = w := by
    obtain ⟨hl,hp,hi,hb,hr,hw⟩ := at_slot p c r u t
    have hv : B p (ffLateralOut p g (s o)) (W o) = 𝟘 :=
        ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.g.first.out c.g.secondIn
            (fun he => c.g.outIn (congrArg Child.idx he)) (s o) o
    have hm (j : TreeN) : B p (L j) (W o) = 𝟘 :=
        (omegaHaarCompletion_pair_comm _ _ _).trans (inlet_orth p c o j)
    have hu : B p (cl104U p g c.k) (W o) = 𝟘 := cl104_gUW p h c.k c.li o
    unfold pilot at hp
    unfold slot at hi
    unfold bank at hb
    unfold record at hr
    simp only [input,pilot,slot,bank,record,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_right,hm,hv,hu,cl104_gVW,cl104_gWW,
        hl,hp,hi,hb,hr,hw,mul_zero,zero_add,mul_one,add_zero,true_and]

theorem first (r u t w : F) (ht : u*t = 𝟙) :
    let z := G (input p c r u t w)
    B p (L o) z = 𝟘 ∧ pilot p c z = u ∧ I z = w ∧ D z = q*r ∧
        M z = q*(a*r)+a*t := by
    let x := input p c r u t w
    obtain ⟨hl,hp,hi,hb,hr,hw⟩ := initial p c r u t w
    have hh := read p c x
    unfold x at hh
    rw [LoadedContact.control,hp,hi,hl,hb,ht,turn_one] at hh
    change (_,_) = (𝟘*r + -(𝟙*𝟘),𝟙*r+𝟘*𝟘) at hh
    rw [zero_mul,one_mul,one_mul,zero_mul,neg_zero,add_zero,add_zero] at hh
    have hg : H (contact p c x) = r := congrArg Prod.snd hh
    obtain ⟨hy,hj,hk⟩ := preserve p c x
    obtain ⟨hd,hm,_⟩ := round_reads p c.toPorts b (contact p c x)
    refine ⟨?_,(pilot_orbit p c b x (s o)).trans hp,?_,?_,?_⟩
    · rw [step,LoadedContact.stationary]
      exact congrArg Prod.fst hh
    · exact (right_slot p c.toPorts b (contact p c x)).trans ((hk o).trans hw)
    · rw [hg,hy.trans hr,mul_zero,add_zero] at hd
      exact hd
    · rw [drive,hg,hy.trans hr,hj.trans hi,mul_zero,neg_zero,add_zero] at hm
      exact hm

theorem second (r u t w : F) (ht : u*t = 𝟙) (hw : (u*w)*(u*w) = 𝟙) :
    M (O (input p c r u t w) (s (s o))) = -(q*(q*(q*r)))+a*w := by
    let x := G (input p c r u t w)
    obtain ⟨hl,hp,hi,hd,_⟩ := first p c b r u t w ht
    have hh := congrArg Prod.snd (read p c x)
    unfold x at hh
    dsimp only at hh
    rw [LoadedContact.control,hp,hi,hl] at hh
    change H (contact p c x) =
        (turn (u*w)).2*𝟘 + ((𝟙+ -((u*w)*(u*w)))*ContactTreeN.recip (u*w))*H x at hh
    rw [hw,add_neg_cancel,zero_mul,zero_mul,mul_zero,zero_add] at hh
    obtain ⟨hy,hj,_⟩ := preserve p c x
    have hm := (round_reads p c.toPorts b (contact p c x)).2.1
    rw [drive,hh,hy.trans hd,hj.trans hi,mul_zero,zero_add,mul_neg] at hm
    exact hm

theorem equal_cost (r u t w : F) (n : TreeN) :
    E p (O (input p c r u t w) n) = E p (O (input p c r u t (-w)) n) := by
    have hw := (at_slot p c r u t).2.2.2.2.2 o
    have hy := (omegaHaarCompletion_pair_comm _ _ _).trans hw
    rw [orbit_energy,orbit_energy,← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self]
    simp only [input,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
        hw,hy,cl104_gWW,mul_one,mul_zero,zero_add,add_zero,neg_mul_neg]

def weight (x : V p) (j : TreeN) : F :=
    let v := B p (Y (s j)) (O x (s (s o) + j))
    v*v

private theorem interference (v y : F) :
    (-v + -y)*(-v + -y) + -((-v+y)*(-v+y)) = (v+v)*(y+y) := by
    let i := PE.var o
    let k := PE.var (s o)
    exact polyCheck_sound (lookup [v,y]) (show polyCheck
        ((-i + -k)*(-i + -k) + -((-i+k)*(-i+k))) ((i+i)*(k+k)) = true from by decide +kernel)

theorem cross_term (r u t : F) (ht : u*t = 𝟙) (j : TreeN) :
    let v := q*(q*(q*r))
    let y := a*t
    weight p c b (input p c r u t (-t)) j + -(weight p c b (input p c r u t t) j) =
        (v+v)*(y+y) := by
    have hh : (u*(-t))*(u*(-t)) = 𝟙 := by rw [mul_neg,neg_mul_neg,ht,one_mul]
    have hk : (u*t)*(u*t) = 𝟙 := by rw [ht,one_mul]
    dsimp only [weight]
    rw [permanent,permanent,second p c b r u t (-t) ht hh,second p c b r u t t ht hk,mul_neg]
    exact interference _ _

private theorem nz {x : F} (hx : 𝟘 < x) : x ≠ 𝟘 := by
    intro he
    rw [he] at hx
    exact TreeR.lt_irrefl _ hx

private theorem twice {x : F} (hx : x ≠ 𝟘) : x+x ≠ 𝟘 := by
    have hh := TreeR.add_lt_add_right 𝟙 (TreeR.zero_lt_one (K := QStar))
    rw [zero_add] at hh
    have hh' := TreeR.mul_ne_zero' (nz (TreeR.lt_trans TreeR.zero_lt_one hh)) hx
    rwa [right_distrib,one_mul] at hh'

theorem distinguish (r u t : F) (ht : u*t = 𝟙) (hr : r ≠ 𝟘) (j : TreeN) :
    weight p c b (input p c r u t (-t)) j ≠ weight p c b (input p c r u t t) j := by
    have hq : q ≠ 𝟘 := by
        have hq' : 𝟘 < q*q := by
            rw [cl104_beta_sq_rational,← ofQ_zero]
            exact TreeR.ofQ_lt_ofQ (cl104_beta_sq_pos b)
        intro he
        rw [he,zero_mul] at hq'
        exact TreeR.lt_irrefl _ hq'
    have hv := TreeR.mul_ne_zero' hq (TreeR.mul_ne_zero' hq (TreeR.mul_ne_zero' hq hr))
    have ht' : t ≠ 𝟘 := by
        intro he
        rw [he,mul_zero] at ht
        exact nz TreeR.zero_lt_one ht.symm
    have hy := TreeR.mul_ne_zero' (nz (CNNA.PaperFNativeSampling.native_outlet_amplitude_pos b)) ht'
    intro he
    have hc := cross_term p c b r u t ht j
    rw [he,add_neg_cancel] at hc
    exact TreeR.mul_ne_zero' (twice hv) (twice hy) hc.symm

end CNNA.Radiative.Echo
