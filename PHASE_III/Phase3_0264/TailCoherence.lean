import Phase3_0264.TailLedger
import Phase3_0118.RegionalAutonomy

open CSR CRing TField TOField TreeR ListOps LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent (Ports)
open CNNA.ClosedReturn CNNA.TailLedger

namespace CNNA.TailCoherence

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "A" => omegaHaarCompletion_add
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "P" => omegaHaarCompletion_reminimize
local notation "Z" => omegaHaarCompletion_zero

set_option maxHeartbeats 180000
set_option maxRecDepth 4096

variable (p : N) (c : Ports) (b : TreeN)

local notation "g" => c.g.second
local notation "f" => c.g.first
local notation "W" => ffLateralIn p g
local notation "Y" => ffLateralOut p g o
local notation "a" => cl104A b
local notation "q" => cl104Beta b
local notation "T" => round p c b
local notation "U" => UnaryPath.iterate T
local notation "H" => hidden p c
local notation "R" => ffBufferRead c.g.second.node c.g.second.arity c.g.second.inlet
local notation "D" => ffBufferRead c.g.second.node c.g.second.arity c.g.second.out

theorem inlet_step (j : TreeN) :
    T (W j) = ewBridgeOutletStep p g c.k b (W j) := by
    have hh : P p (ffBufferRead c.g.first.node c.g.first.arity c.g.secondIn) (W j) = W j :=
        ff_buffer_read_same p c.g.first.node c.g.first.arity c.g.secondIn j
    have h (r : Bool) : ffLateralLimit p f r (W j) = W j := by
        have h₀ := ff_lateral_other_cut_fixed p f r c.g.secondIn
            (Ne.symm c.g.outIn) (Ne.symm c.g.inIn) (W j)
        rwa [hh] at h₀
    have hu : B p (cl104U p f c.k) (W j) = 𝟘 := cl104_gUW p g c.k c.li j
    have hv : B p (ffLateralOut p f o) (W j) = 𝟘 :=
        ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.g.first.out c.g.secondIn
            (fun he => c.g.outIn (congrArg Child.idx he)) o j
    have he : ewBridgeOutletStep p f c.k b (W j) = W j := by
        rw [ewBridgeOutletStep, cl104_rot_spectator p f c.k b (W j) hu hv, h]
    rw [round, PaperFO6Concurrent.run, h, he]

theorem inlet_walk (n j : TreeN) :
    U n (W (n+j)) = W j := by
    induction n with
    | nil => rfl
    | cons h n ih =>
        cases h
        change U (s n) (W (s n+j)) = _
        rw [TreeN.succ_add,← TreeN.one_add n,orbit_append]
        change U n (T (W (s (n+j)))) = W j
        rw [inlet_step,cl104_step_ws p g c.k c.li]
        exact ih

theorem load_arrives (n : TreeN) :
    U (s n) (H 𝟘 n) = W o := by
    rw [hidden,omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero]
    have h := inlet_walk p c b (s n) o
    rwa [TreeN.add_zero] at h

theorem signal_arrives (n : TreeN) (t : F) :
    U (s n) (S p t (W n)) = S p t Y := by
    have h := inlet_walk p c b n o
    rw [TreeN.add_zero] at h
    rw [orbit_scale]
    change S p t (T (U n (W n))) = _
    rw [h,inlet_step,cl104_step_w0 p g c.k c.li]

theorem actual_split (n : TreeN) (t : F) :
    U (s n) (H t n) = A p (W o) (S p t Y) := by
    rw [(independent_load p c t n).1,orbit_add,load_arrives,signal_arrives]

theorem boundary_blind (n : TreeN) (t k : F) (w : List OmegaHaarAnchorIndex)
    (hw : ∀ i, InL i w → p3accBoundaryAlphabet R i) (x : R181ResponseExpr)
    (hx : r185RegionExpr (r185ConeRegion R) x) :
    let l := U (s n) (H 𝟘 n)
    let v := U (s n) (S p t (W n))
    let obs := r181AlgebraClass p (p3dmPullWord w x)
    cnna113CoherentRead p l v k obs = cnna113MixtureRead p l v k obs := by
    dsimp only
    rw [load_arrives,signal_arrives]
    apply p3dp_boundary_coherence_equal p R w hw x hx
    · exact ff_buffer_read_same p c.g.second.node c.g.second.arity c.g.second.inlet o
    · have h : P p R Y = Z p :=
          ff_buffer_read_cross p c.g.second.node c.g.second.arity c.g.second.inlet c.g.second.out (Ne.symm c.g.second.separate) o
      rw [omegaHaarCompletion_reminimize_scale,h,omegaHaarCompletion_scale_zeroVector]

theorem regional_blind (n : TreeN) (t k : F) (x : R181ResponseAlgebra p)
    (hx : r185RegionAlgebra p (fun i => r185ConeRegion R i ∨ r185ConeRegion D i) x) :
    let l := U (s n) (H 𝟘 n)
    let v := U (s n) (S p t (W n))
    cnna113CoherentRead p l v k x = cnna113MixtureRead p l v k x := by
    dsimp only
    rw [load_arrives,signal_arrives]
    have hd : r185AnchorDisjoint R D :=
        cnna111_sibling_anchors_disjoint c.g.second.node c.g.second.arity c.g.second.inlet.idx c.g.second.out.idx (Ne.symm c.g.second.separate)
    apply cnna113_split_readout p R D hd
    · exact ff_buffer_read_same p c.g.second.node c.g.second.arity c.g.second.inlet o
    · have h : P p D Y = Y := ff_buffer_read_same p c.g.second.node c.g.second.arity c.g.second.out o
      rw [omegaHaarCompletion_reminimize_scale,h]
    · exact hx

local notation "M" => fresh p c

theorem pulse_read (n : TreeN) (t : F) :
    M (U (s (s (s n))) (S p t (W n))) = -(a * ((q*q)*t)) := by
    have h := load_contact p c b t n
    rw [(independent_load p c t n).1,output_add,load_contact p c b 𝟘 n,
        mul_zero,neg_zero,add_zero,left_distrib,mul_neg] at h
    exact CRing.add_left_cancel h

theorem recovered_cross_term (n : TreeN) (t : F) :
    let m := s (s n)
    let e := (a*a)*((q*q)*t)
    outputEnergy p c b (H t n) m =
        outputEnergy p c b (H 𝟘 n) m + outputEnergy p c b (S p t (W n)) m + -(e+e) := by
    dsimp only
    unfold outputEnergy
    have h : M (U (s (s (s n))) (H 𝟘 n)) = a := by
        rw [load_contact,mul_zero,neg_zero,add_zero,mul_one]
    rw [(independent_load p c t n).1,output_add,h,pulse_read]
    let r := (q*q)*t
    change (a+ -(a*r))*(a+ -(a*r)) =
        a*a + (-(a*r))*(-(a*r)) + -(a*a*r + a*a*r)
    rw [left_distrib,right_distrib,right_distrib,neg_mul,mul_neg,neg_mul_neg,
        mul_comm (a*r) a,add_comm (-(a*(a*r))) ((a*r)*(a*r)),add_add_add_comm,
        neg_add,mul_assoc a a r]

theorem recovery (n : TreeN) :
    let t := -(a*a)
    let m := s (s n)
    outputEnergy p c b (H 𝟘 n) m + outputEnergy p c b (S p t (W n)) m <
        outputEnergy p c b (H t n) m := by
    have ha := CNNA.PaperFNativeSampling.native_outlet_amplitude_pos b
    have hx := TreeR.mul_pos ha ha
    have hy : 𝟘 < q*q := by
        rw [cl104_beta_sq_rational,← ofQ_zero]
        exact TreeR.ofQ_lt_ofQ (cl104_beta_sq_pos b)
    have h := TreeR.mul_pos hx (TreeR.mul_pos hy hx)
    let d := a*a*(q*q*(a*a))
    have hd : 𝟘 < d+d := by
        have hh := TreeR.add_lt_add_right d h
        rw [zero_add] at hh
        exact TreeR.lt_trans h hh
    dsimp only
    rw [recovered_cross_term p c b n (-(a*a)),mul_neg,mul_neg,neg_add,neg_neg]
    have gt := TreeR.add_lt_add_right
        (outputEnergy p c b (H 𝟘 n) (s (s n)) +
            outputEnergy p c b (S p (-(a*a)) (W n)) (s (s n))) hd
    rw [zero_add,add_comm (d+d)] at gt
    exact gt

theorem next_pair (z : V p) (n : TreeN) :
    outputEnergy p c b (U (s n) z) (s o) = outputEnergy p c b z (s (s n)) := rfl

theorem no_regional_representation (n : TreeN) :
    let t := -(a*a)
    let l := U (s n) (H 𝟘 n)
    let v := U (s n) (S p t (W n))
    let read := fun z => outputEnergy p c b z (s o)
    ¬ ∃ x : R181ResponseAlgebra p,
        r185RegionAlgebra p (fun i => r185ConeRegion R i ∨ r185ConeRegion D i) x ∧
        r185VectorState p l x = read l ∧ r185VectorState p v x = read v ∧
        r185VectorState p (A p l v) x = read (A p l v) := by
    let t := -(a*a)
    dsimp only
    rintro ⟨x,hx,hl,hv,hb⟩
    have h := regional_blind p c b n t 𝟙 x hx
    dsimp only [cnna113CoherentRead,cnna113MixtureRead] at h
    rw [one_mul,one_mul,hb,hl,hv,← orbit_add,← (independent_load p c t n).1,
        next_pair,next_pair,next_pair] at h
    have hr := recovery p c b n
    dsimp only at hr
    rw [h] at hr
    exact TreeR.lt_irrefl _ hr

theorem same_level (n : TreeN) (t r : F) (hr : 𝟘 ≤ r) (m : TreeN) (hm : TreeN.PathLT o m) :
    let z := U (s n) (H t n)
    ffO6MirroredEnergy p g r m z = S p r z := by
    have h := CNNA.PaperFO6Seam.pair_level p g r hr m hm 𝟙 t
    rw [CNNA.PaperFO6Seam.pairStart,omegaHaarCompletion_scale_one] at h
    dsimp only
    rw [actual_split]
    exact h

end CNNA.TailCoherence
