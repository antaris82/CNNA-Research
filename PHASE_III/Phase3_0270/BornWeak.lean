import Phase3_0270.BornClock

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.JointStep CNNA.SixArmBudget CNNA.SixArmDecision CNNA.FiniteGain CNNA.ReducedScores
namespace CNNA.BornWeak

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "W" => omegaHaarCompletion_energy
local notation "Δ" => omegaHaarCompletion_difference
local notation "D" => r173RotationNorm
local notation "M" => r173RotationMul
local notation "R" => nativeOutletSurvival
local notation "H" => c109Half
local notation "E" => (fun k => (ofQ (eps k) : F))
local infix:50 " ≤ₚ " => TreeN.PathLE
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
open CNNA.BornLimit CNNA.BornAction CNNA.BornEffect CNNA.JointReduction
open CNNA.BornEscape CNNA.EarlyInlet CNNA.ReducedDecision
open CNNA.BornReadout CNNA.BornTerminal
local notation "Q" => r73HaarSqDist
open CNNA.BornApprox
local notation "J" => restrictInput
open CNNA.BornWindow
open CNNA.BornDistance CNNA.BornConclusion CNNA.NativeEuler

theorem adjoint (p : N) (c : SixArm.Site) (l : TreeN) (x y : V p) :
        B p (J p c l x) y = B p x (J p c l y) := by
    unfold restrictInput
    induction l with
    | nil =>
        change B p (SixArm.prepare p c (SixArm.bank p c x)) y =
            B p x (SixArm.prepare p c (SixArm.bank p c y))
        rw [omegaHaarCompletion_pair_comm,probe,probe]
        unfold BornCompression.dot
        rw [mul_comm,mul_comm (SixArm.bank p c x).2]
    | cons h n ih =>
        cases h
        change B p (preparePrefix p c _ _ (s n)) y = B p x (preparePrefix p c _ _ (s n))
        rw [StreamSynthesis.add_one,StreamSynthesis.add_one,
            omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,ih,
            omegaHaarCompletion_pair_comm p x (r169Frame _ _ _ _ _),
            r169Frame_pair_left,r169Frame_pair_left,SixArm.incoming_coords,SixArm.incoming_coords]
        dsimp only
        rw [mul_comm,mul_comm (B p _ x) (B p _ y)]

theorem pair_zero (p : N) (x y : TreeN → V p) {a : F}
        (hx : ConvergesTo (fun i => W p (x i)) 𝟘)
        (hy : ConvergesTo (fun i => W p (y i)) a) :
        ConvergesTo (fun i => B p (x i) (y i)) 𝟘 := by
    have h := TreeR.converges_mul hx hy
    rw [zero_mul] at h
    apply sq_small _ h
    intro i
    have hh := r61C_haarPair_cauchySchwarz p (x i) (y i)
    rw [omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self] at hh
    exact hh

theorem invisible (p : N) (x : V p) (c : SixArm.Site) (d : Bool)
        (z y : TreeN → V p) (hz : Fits p x (fun _ => c) d z)
        (hy : ∀ i, Graph p c i (rotor i) d (z i) (y i))
        (l : TreeN → TreeN) (hl : Deep l) (v : V p) :
        ConvergesTo (fun i => B p v (y i) + -B p v (J p c (l i) (y i))) 𝟘 := by
    obtain ⟨w,hw⟩ := StreamSynthesis.synthesis p c (SixArm.bank p c v) _
        (StreamSynthesis.admissible_inlet p c v)
    obtain ⟨hb,ha,_⟩ := StreamSynthesis.limit_read p c _ _ w hw
    have h0 : ConvergesTo (fun i => Q p w (J p c (l i) v)) 𝟘 := by
        apply small (fun _ => r73_sqDist_nonneg _ _ _)
        intro k
        obtain ⟨j,hj⟩ := (r73_haarConverges_iff_sqDist _ _ _).mp hw k
        obtain ⟨r,hr⟩ := hl j
        exact ⟨r,fun i hi => hj _ (hr i hi)⟩
    have h1 := (finish p x (fun _ => c) d z y hz hy _ _
        (omegaRealConverges_constant _) (omegaRealConverges_constant _)).1
    apply change_limit (pair_zero p _ _ h0 h1)
    intro i
    have e := pair_equal p c i _ (rotor_unit i) d _ _ w v (hy i)
        (BornTerminal.ignore p c i _ (rotor_unit i) d v w hb ha)
    rw [omegaHaarCompletion_pair_difference_left,e,adjoint]

theorem weak (p : N) (x : V p) (c : SixArm.Site) (d : Bool)
        (z y : TreeN → V p) (hz : Fits p x (fun _ => c) d z)
        (hy : ∀ i, Graph p c i (rotor i) d (z i) (y i)) (v : V p) :
        ConvergesTo (fun i => B p v (y i)) (B p v (target p c x d)) := by
    let u := target p c x d
    have h := cut_error p x c d z y hz hy (fun i => i) diagonal_deep 𝟘 diagonal_gain
    rw [zero_mul,zero_mul] at h
    have h1 := pair_zero p _ (fun _ => v) h (omegaRealConverges_constant _)
    have h2 := TreeR.converges_add (invisible p x c d z y hz hy _ diagonal_deep v)
        (TreeR.converges_add h1 (omegaRealConverges_constant (B p v u)))
    rw [zero_add,zero_add] at h2
    apply change_limit h2
    intro i
    rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_comm p _ v,
        omegaHaarCompletion_pair_comm p (target _ _ _ _) v]
    unfold u
    rw [add_assoc _ (-(B p v (target _ _ _ _))),neg_add_cancel,add_zero,add_assoc,neg_add_cancel,add_zero]

theorem weak_cut (p : N) (x : V p) (c : SixArm.Site) (d : Bool)
        (z y : TreeN → V p) (hz : Fits p x (fun _ => c) d z)
        (hy : ∀ i, Graph p c i (rotor i) d (z i) (y i))
        (l : TreeN → TreeN) (hl : Deep l) (v : V p) :
        ConvergesTo (fun i => B p v (J p c (l i) (y i))) (B p v (target p c x d)) := by
    have h := TreeR.converges_add (weak p x c d z y hz hy v)
        (TreeR.converges_neg (invisible p x c d z y hz hy l hl v))
    rw [neg_zero,add_zero] at h
    apply change_limit h
    intro i
    rw [neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add]

end CNNA.BornWeak
