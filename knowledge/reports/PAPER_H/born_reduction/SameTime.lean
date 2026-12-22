import BornCriterion

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.JointStep CNNA.SixArmBudget CNNA.SixArmDecision CNNA.FiniteGain CNNA.ReducedScores
namespace CNNA.SameTime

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
open CNNA.BornThreshold CNNA.BornClock


def horizon (i : TreeN) := i+cubicWindow i

theorem deep : Deep horizon := later _ cubicWindow diagonal_deep

theorem along {f : TreeN → F} {a : F} (h : ConvergesTo f a) :
        ConvergesTo (fun i => f (horizon i)) a := by
    intro k
    obtain ⟨j,hj⟩ := h k
    obtain ⟨m,hm⟩ := deep j
    exact ⟨m,fun i hi => hj _ (hm i hi)⟩

def spread (f : TreeN → TreeN → F) (i : TreeN) : F :=
    f i (horizon i) + -f (horizon i) (horizon i)

theorem bound {f g : TreeN → F} {a b : F} (hf : ConvergesTo f a) (hg : ConvergesTo g b)
        (m : TreeN) (h : ∀ i, m ≤ₚ i → f i ≤ g i) : a ≤ b := by
    apply TreeR.le_of_forall_le_add_eps
    intro k
    obtain ⟨l,hl⟩ := hf (s k)
    obtain ⟨j,hj⟩ := hg (s k)
    let i := TreeN.maxN m (TreeN.maxN l j)
    have hi : TreeN.maxN l j ≤ₚ i := TreeN.le_maxN_right _ _
    have h1 := (hl i (TreeN.le_of_maxN_le_left hi)).2
    have h2 := (hj i (TreeN.le_of_maxN_le_right hi)).1
    have h3 := TreeR.le_trans h1 (TreeR.add_le_add_right _
        (TreeR.le_trans (h i (TreeN.le_maxN_left _ _)) h2))
    rw [add_assoc,half] at h3
    exact h3

theorem cost (f : TreeN → TreeN → F) (a : F) (h : ConvergesTo (spread f) a)
        (v δ : TreeN → F) (d : F) (hd : ConvergesTo δ d) (m : TreeN)
        (hv : ∀ i, m ≤ₚ i → ∀ n, f i n ≤ v n+δ i ∧ v n ≤ f i n+δ i) :
        a ≤ d+d := by
    apply bound h (TreeR.converges_add (along hd) hd) m
    intro i hi
    have hh := TreeN.le_trans hi (TreeN.le_add i (cubicWindow i))
    have ht := TreeR.le_trans (hv i hi (horizon i)).1
        (TreeR.add_le_add_right _ (hv (horizon i) hh (horizon i)).2)
    have hr := TreeR.add_le_add_right (-f (horizon i) (horizon i)) ht
    rw [add_assoc (f (horizon i) _) (δ (horizon i)) (δ i),add_comm (f (horizon i) _),add_assoc,add_neg_cancel,add_zero] at hr
    exact hr

def read (p : N) (x : V p) (e : TreeN → OmegaHaarAnchorIndex) (l : TreeN → TreeN)
        (c : TreeN → SixArm.Site) (d : Bool) (i n : TreeN) : F :=
    observation p x e l c d (fun _ => n) i

theorem same_time (p : N) (x : V p) (e : TreeN → OmegaHaarAnchorIndex) (he : Exhausts e)
        (l : TreeN → TreeN) (hl : Deep l) (c : TreeN → SixArm.Site) (d : Bool) (t w : F)
        (ht : ConvergesTo (fun i => D (SixArm.bank p (c i) x)) t)
        (hw : ConvergesTo (fun i => mass p (c i) x d) w) :
        ConvergesTo (spread (read p x e l c d)) (t*H) := by
    obtain ⟨ha,hb,_⟩ := two_times p x e he l hl c d t w ht hw
    have h := TreeR.converges_add hb (TreeR.converges_neg (along ha))
    rw [add_comm w,add_assoc,add_neg_cancel,add_zero] at h
    exact h

theorem sum (p : N) (x : V p) (e : TreeN → OmegaHaarAnchorIndex) (he : Exhausts e)
        (l : TreeN → TreeN) (hl : Deep l) (c : TreeN → SixArm.Site) (t : F) (w : Bool → F)
        (ht : ConvergesTo (fun i => D (SixArm.bank p (c i) x)) t)
        (hw : ∀ d, ConvergesTo (fun i => mass p (c i) x d) (w d)) :
        let f := read p x e l c
        ConvergesTo (spread (fun i n => f false i n + f true i n)) t := by
    intro f
    have h := TreeR.converges_add (same_time p x e he l hl c false t _ ht (hw false))
        (same_time p x e he l hl c true t _ ht (hw true))
    rw [← left_distrib,c109_half_double,mul_one] at h
    apply change_limit h
    intro i
    dsimp only [spread,f]
    rw [neg_add,add_add_add_comm]

theorem obstruction (p : N) (x : V p) (e : TreeN → OmegaHaarAnchorIndex) (he : Exhausts e)
        (l : TreeN → TreeN) (hl : Deep l) (c : SixArm.Site) (hp : 𝟘 < D (SixArm.bank p c x)) :
        let f := read p x e l (fun _ => c)
        ¬ ∃ (v δ : TreeN → F) (m : TreeN), ConvergesTo δ 𝟘 ∧
            ∀ i, m ≤ₚ i → ∀ n, f false i n + f true i n ≤ v n+δ i ∧
                v n ≤ f false i n + f true i n + δ i := by
    intro f
    rintro ⟨v,δ,m,hd,hv⟩
    have h := sum p x e he l hl (fun _ => c) _ (mass p c x) (omegaRealConverges_constant _)
        (fun _ => omegaRealConverges_constant _)
    have h1 := cost _ _ h v δ _ hd m hv
    rw [zero_add] at h1
    exact TreeR.lt_irrefl _ (TreeR.lt_of_lt_of_le hp h1)

end CNNA.SameTime
