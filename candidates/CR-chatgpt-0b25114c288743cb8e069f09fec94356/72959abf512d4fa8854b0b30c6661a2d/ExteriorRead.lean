import LateObserver

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperETemporal LocalStar.Rootless.PortBridge

namespace CNNA.JointTransport

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "u" => TreeN.one
local notation "s" => TreeN.succ
local notation "four" => s (s TreeN.two)
local notation "g" => apparatus
local notation "c" => ffRecordSelfAmplitude g u
variable (p : OmegaNode o)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "D" => ffDRPRecordCoordinates p g
local notation "T" => ffDRPProtectedRound p g u
local notation "W" => ffDRPProtectedRounds p g u
local notation "A" => omegaHaarCompletion_add p
local notation "B" => omegaHaarCompletion_pair p
local notation "E" => omegaHaarCompletion_energy p
set_option maxHeartbeats 450000
set_option maxRecDepth 4096

open Energy
local notation "h2" => ofQ (eps (K := QStar) u)

theorem packet_size (b : Bool) (j : TreeN) :
    B (ffDRPRegisterPacket p g b j) (ffDRPRegisterPacket p g b j) = 𝟙+𝟙 := by
    have hg : ffCycleGram p (ffDRPRegisterMode p g b) :=
        ff_buffer_arm_gram p (ffDRPRegisterLane g b).node (ffDRPRegisterLane g b).arity
            (ffDRPRegisterLane g b).out
    have hn := TreeN.ne_of_lt (TreeN.lt_succ_self j)
    simp only [ffDRPRegisterPacket,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
        hg.1,hg.2 _ _ hn,hg.2 _ _ (Ne.symm hn),add_zero,zero_add]

theorem half_read (a : F) : h2 * (a+a) = a := by
    have h : h2 + h2 = 𝟙 := by
        rw [← ofQ_add]
        exact (congrArg (fun q : QStar => ofQ q) CNNA.PaperFNativeBinary.half_double).trans ofQ_one
    rw [left_distrib,← right_distrib,h,one_mul]

private theorem packet_bound (b : Bool) (j : TreeN) (x : H) :
    let a := h2 * B (ffDRPRegisterPacket p g b j) x
    a*a+a*a ≤ E x := by
    have h := r61C_haarPair_cauchySchwarz p (ffDRPRegisterPacket p g b j) x
    rw [packet_size,omegaHaarCompletion_pair_self,right_distrib,one_mul] at h
    have hp : (𝟘 : F) ≤ h2 := by
        rw [← ofQ_zero]
        exact ofQ_le_ofQ (eps_nonneg _)
    have q := TreeR.mul_le_mul_of_nonneg_left hp h
    rw [half_read] at q
    let a := B (ffDRPRegisterPacket p g b j) x
    change (h2*a)*(h2*a)+(h2*a)*(h2*a) ≤ E x
    rw [← left_distrib,← left_distrib h2 a a,half_read,mul_assoc]
    exact q

theorem tap_bound (b : Bool) (j : TreeN) (x : H) :
    D x b j * D x b j + D x b j * D x b j ≤ E x := by
    unfold ffDRPRecordCoordinates
    apply packet_bound

def intensity (x y : H) (j : TreeN) :=
    D x false j * D x false j + D y true j * D y true j

def level := h2 * ((c*c*c)*(c*c*c))

def detected (x y : H) (j : TreeN) : Prop :=
    level < intensity p x y j ∧ level < intensity p x y (s j)

theorem exterior_small (x y : H) (hx : E x < level) (hy : E y < level) (j : TreeN) :
    intensity p x y j < level := by
    have a := TreeR.lt_of_le_of_lt (tap_bound p false j x) hx
    have b := TreeR.lt_of_le_of_lt (tap_bound p true j y) hy
    let f := D x false j * D x false j
    let t := D y true j * D y true j
    have hh := TreeR.lt_trans (TreeR.add_lt_add_right (t+t) a)
        (show level + (t+t) < level + level by rw [add_comm]; exact TreeR.add_lt_add_right level b)
    change (f+f)+(t+t) < level+level at hh
    rw [add_add_add_comm] at hh
    have hp : (𝟘 : F) < h2 := by
        rw [← ofQ_zero]
        exact ofQ_lt_ofQ (eps_pos _)
    have e := TreeR.mul_lt_mul_of_pos_left hp hh
    rw [half_read,half_read] at e
    exact e

theorem recover_size (a e : F) : a*a ≤ ((a+e)*(a+e)+(a+e)*(a+e)) + (e*e+e*e) := by
    have r := TreeR.add_le_add_left (a*a) (omegaReal_square_nonneg (a+(e+e)))
    rw [add_zero] at r
    have he : a*a+(a+(e+e))*(a+(e+e)) = ((a+e)*(a+e)+(a+e)*(a+e)) + (e*e+e*e) := by
        let X := PE.var o
        let Y := PE.var u
        exact polyCheck_sound (lookup [a,e]) (show polyCheck
            (X*X+(X+(Y+Y))*(X+(Y+Y))) (((X+Y)*(X+Y)+(X+Y)*(X+Y))+(Y*Y+Y*Y)) = true from by decide +kernel)
    rw [he] at r
    exact r

theorem survives (x y w : H) (j : TreeN) (hx : E x < level) (hy : E y < level)
    (hw : (level+level)+(level+level) ≤ intensity p w w j) :
    level < intensity p (A w x) (A w y) j := by
    let t := intensity p (A w x) (A w y) j
    let d := intensity p x y j
    have h : intensity p w w j ≤ (t+t)+(d+d) := by
        have a := recover_size (D w false j) (D x false j)
        have b := recover_size (D w true j) (D y true j)
        have e := TreeR.add_le_add a b
        rw [add_add_add_comm,add_add_add_comm ((D w false j+D x false j)*(D w false j+D x false j)),
            add_add_add_comm (D x false j * D x false j)] at e
        unfold t d intensity
        rw [read_add,read_add]
        exact e
    have hd := exterior_small p x y hx hy j
    have q : level+level < t+t := by
        have r := TreeR.add_le_add_right (-(d+d)) (TreeR.le_trans hw h)
        rw [add_assoc (t+t),add_neg_cancel,add_zero] at r
        have v := TreeR.lt_trans (TreeR.add_lt_add_right d hd)
            (show level+d < level+level by rw [add_comm]; exact TreeR.add_lt_add_right _ hd)
        have e := TreeR.add_lt_add_right (-(d+d))
            (show (level+level)+(d+d) < (level+level)+(level+level) by
                rw [add_comm]; exact TreeR.add_lt_add_right _ v)
        rw [add_assoc _ (d+d),add_neg_cancel,add_zero] at e
        exact TreeR.lt_of_lt_of_le e r
    have hp : (𝟘 : F) < h2 := by
        rw [← ofQ_zero]
        exact ofQ_lt_ofQ (eps_pos _)
    have e := TreeR.mul_lt_mul_of_pos_left hp q
    rw [half_read,half_read] at e
    exact e

end CNNA.JointTransport
