import Phase3_0270.BornWindow
import Phase3_0270.TargetInlet
import Phase3_0270.AtomTests
import Phase3_0270.BornFamily

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.JointStep CNNA.SixArmBudget CNNA.SixArmDecision CNNA.FiniteGain CNNA.ReducedScores
namespace CNNA.BornDistance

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

theorem expand (p : N) (x y : V p) :
        Q p x y = W p x + -B p x y + -(B p y x + -W p y) := by
    unfold r73HaarSqDist
    rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_difference_left,
        omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self]

theorem test (p : N) (c : SixArm.Site) (b : TreeN) (u : C) (hu : r173RotationUnit u)
        (d : Bool) (x v : V p) (n : TreeN) :
        Q p (effect p c b u d n x) v =
        SixArm.score p c b u (weight d) (Δ p x v) n + W p v + -SixArm.score p c b u (weight d) v n := by
    let y := effect p c b u d n x
    let w := effect p c b u d n v
    have h : B p y w = B p y v := by
        unfold y w
        rw [← BornEffect.self p c b u hu,idem p c b u hu]
    rw [← BornEffect.energy p c b u hu,← BornEffect.energy p c b u hu,BornEffect.diff p c b u hu]
    change Q p y v = Q p y w + W p v + -W p w
    rw [expand,expand,omegaHaarCompletion_pair_comm p v y,
        omegaHaarCompletion_pair_comm p w y,h,neg_add,neg_add,neg_neg,neg_neg,
        ← add_assoc,← add_assoc,add_assoc _ (W p w),add_comm (W p w),← add_assoc,
        add_assoc _ (W p w),add_neg_cancel,add_zero]

theorem test_limit (p : N) (c : SixArm.Site) (x : V p) (d : Bool)
        (l : TreeN → TreeN) (hl : Deep l) (hg : ConvergesTo (fun i => gain i (l i)) 𝟙) :
        ConvergesTo (fun i => Q p (effect p c i (rotor i) d (l i) x) (target p c x d))
            (D (SixArm.bank p c x)*(H*H)) := by
    let v := target p c x d
    have h (z : V p) := scalar_limit p z (fun _ => c) l d _ _ _ hl
        (omegaRealConverges_constant _) hg (omegaRealConverges_constant _)
    have h1 := h (Δ p x v)
    have h2 := h v
    unfold v at h1 h2
    rw [mass_sub_target,bank_sub_target,one_mul,zero_add] at h1
    rw [mass_target,bank_target,one_mul] at h2
    have h3 := TreeR.converges_add (TreeR.converges_add h1
        (omegaRealConverges_constant (W p (target p c x d)))) (TreeR.converges_neg h2)
    rw [target_energy,← add_assoc,add_comm _ (H*H*D _),add_assoc (H*H*D _),
        add_comm (_ * H) (mass _ _ _ _),add_assoc,add_neg_cancel,add_zero,mul_comm (H*H) (D _)] at h3
    apply change_limit h3
    intro i
    rw [test p c i _ (rotor_unit i),target_energy,mul_comm (H*H)]

theorem cancel (p : N) (x y z : V p) : Δ p (Δ p x z) (Δ p y z) = Δ p x y := by
    rw [delta]
    apply omegaHaarCompletion_pair_ext p
    intro w
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right p w z z,
        add_neg_cancel,neg_zero,add_zero]

theorem distance (p : N) (x : V p) (c : SixArm.Site) (d : Bool)
        (z y : TreeN → V p) (hz : Fits p x (fun _ => c) d z)
        (hy : ∀ i, Graph p c i (rotor i) d (z i) (y i)) :
        ConvergesTo (fun i => Q p (y i) (target p c x d)) (D (SixArm.bank p c x)*(H*H)) := by
    obtain ⟨n,hn,hd⟩ := bridge p x (fun _ => c) d z y hz hy (fun i => i)
    have h := test_limit p c x d (fun i => i+n i) (later _ n diagonal_deep)
        (long_gain _ (enlarge (fun i => i) n hn))
    apply energy_move p _ _ h
    apply change_limit hd
    intro i
    rw [cancel]
    rfl

theorem target_close (p : N) (c : SixArm.Site) (x : V p) (d : Bool)
        (l : TreeN → TreeN) (hl : Deep l) :
        let v := target p c x d
        ConvergesTo (fun i => Q p v (J p c (l i) v)) 𝟘 := by
    intro v
    apply small (fun _ => r73_sqDist_nonneg _ _ _)
    intro k
    obtain ⟨j,hj⟩ := (r73_haarConverges_iff_sqDist p _ v).mp (target_limit p c x d) k
    obtain ⟨m,hm⟩ := hl j
    refine ⟨m,fun i hi => ?_⟩
    unfold restrictInput v
    rw [target_bank,target_inlet]
    exact hj _ (hm i hi)

theorem cut_error (p : N) (x : V p) (c : SixArm.Site) (d : Bool)
        (z y : TreeN → V p) (hz : Fits p x (fun _ => c) d z)
        (hy : ∀ i, Graph p c i (rotor i) d (z i) (y i))
        (l : TreeN → TreeN) (hl : Deep l) (g : F)
        (hg : ConvergesTo (fun i => gain i (l i)) g) :
        ConvergesTo (fun i => Q p (J p c (l i) (y i)) (target p c x d))
            ((g*D (SixArm.bank p c x))*(H*H)) := by
    let v := target p c x d
    let r := fun i a => Δ p a (J p c (l i) a)
    let w := fun i => Δ p (y i) v
    have h1 := distance p x c d z y hz hy
    have h2 := residual_limit p x (fun _ => c) d z y hz hy l hl _ _ (omegaRealConverges_constant _)
        (survival l g hg)
    have h3 := target_close p c x d l hl
    have h4 : ConvergesTo (fun i => W p (Δ p (r i (w i)) (r i (y i)))) 𝟘 := by
        apply change_limit h3
        intro i
        dsimp only [r,w]
        rw [sub,delta p (y i) v,swap p (Δ p (y i) _) _,reverse_diff]
        rfl
    have h5 := TreeR.converges_add h1 (TreeR.converges_neg (energy_move p _ _ h2 h4))
    rw [remove] at h5
    have h6 : ConvergesTo (fun i => W p (J p c (l i) (w i))) ((g*D (SixArm.bank p c x))*(H*H)) := by
        apply change_limit h5
        intro i
        change W p (J p c (l i) (w i)) = W p (w i) + -Q p (w i) (J p c (l i) (w i))
        rw [← BornWindow.balance p c (l i) (w i),add_comm (Q _ _ _),add_assoc,add_neg_cancel,add_zero]
    apply energy_move p _ _ h6
    apply change_limit h3
    intro i
    dsimp only [w]
    rw [sub,delta]
    change W p (Δ p (Δ p _ _) (Δ p v (J p c (l i) v))) = W p (Δ p v (J p c (l i) v))
    rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_difference_left,
        omegaHaarCompletion_pair_difference_left,add_neg_cancel,zero_add,
        omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
        add_neg_cancel,zero_add,neg_neg,omegaHaarCompletion_pair_self]

end CNNA.BornDistance
