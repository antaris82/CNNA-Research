import Phase3_0270.BornReadout
import Phase3_0270.BornTerminal

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.JointStep CNNA.SixArmBudget CNNA.SixArmDecision CNNA.FiniteGain CNNA.ReducedScores
namespace CNNA.BornApprox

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

theorem graph_sub (p : N) (c : SixArm.Site) (b : TreeN) (u : C) (hu : r173RotationUnit u)
        (d : Bool) (x y z w : V p) (h : Graph p c b u d x y) (h' : Graph p c b u d z w) :
        Graph p c b u d (Δ p x z) (Δ p y w) := by
    obtain ⟨v,hv,_⟩ := exists_unique p c b u hu d (Δ p x z)
    have he : v = Δ p y w := by
        apply omegaHaarCompletion_pair_ext p
        intro q
        obtain ⟨r,hr,_⟩ := exists_unique p c b u hu d q
        rw [← symmetric p c b u hu d q r _ _ hr hv,omegaHaarCompletion_pair_difference_right,
            omegaHaarCompletion_pair_difference_right,symmetric p c b u hu d q r x y hr h,
            symmetric p c b u hu d q r z w hr h']
    exact he ▸ hv

def Fits (p : N) (x : V p) (c : TreeN → SixArm.Site) (d : Bool) (z : TreeN → V p) : Prop :=
    ∀ k, ∃ j, ∀ i, j ≤ₚ i → ∀ n, SixArm.score p (c i) i (rotor i) (weight d) (Δ p x (z i)) n ≤ E k

def restrictInput (p : N) (c : SixArm.Site) (l : TreeN) (x : V p) : V p :=
    preparePrefix p c (SixArm.bank p c x) (SixArm.inlet p c x) l

theorem fixed_fits (p : N) (x : V p) (c : TreeN → SixArm.Site) (d : Bool) :
        Fits p x c d (fun _ => x) := by
    intro k
    refine ⟨o,fun i _ n => TreeR.le_trans (score_bound p (c i) i _ (rotor_unit i) _ n d) ?_⟩
    rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_difference_left,add_neg_cancel]
    exact eps_nn k

theorem restrict_fits (p : N) (x : V p) (c : TreeN → SixArm.Site) (d : Bool)
        (l : TreeN → TreeN) (hl : Deep l) :
        Fits p x c d (fun i => restrictInput p (c i) (l i) x) := by
    intro k
    obtain ⟨m,hm⟩ := TruncatedScores.input_uniform p x k
    obtain ⟨j,hj⟩ := hl m
    exact ⟨j,fun i hi n => TreeR.le_trans (TruncatedScores.residual_score p (c i) i _
        (rotor_unit i) x _ (l i) rfl n d) (hm _ (hj i hi) _ _)⟩

theorem cut_fits (p : N) (x : V p) (c : TreeN → SixArm.Site) (d : Bool)
        (e : TreeN → OmegaHaarAnchorIndex) (he : Exhausts e)
        (l : TreeN → TreeN) (hl : Deep l) :
        Fits p x c d (fun i => cut p (c i) x (e i) (l i)) := by
    intro k
    obtain ⟨a,ha⟩ := r185Directed_response_energy p x (s k)
    obtain ⟨m,hm⟩ := TruncatedScores.input_uniform p x (s k)
    obtain ⟨r,hr⟩ := he a
    obtain ⟨j,hj⟩ := hl m
    refine ⟨TreeN.maxN r j,?_⟩
    intro i hi n
    have h := TreeR.add_le_add (ha (e i) (hr i (TreeN.le_trans (TreeN.le_maxN_left _ _) hi)))
        (hm (l i) (hj i (TreeN.le_trans (TreeN.le_maxN_right _ _) hi)) (c i) n)
    rw [half] at h
    exact TreeR.le_trans (score_error p (c i) x (e i) (l i) n i _ (rotor_unit i) d) h

theorem bridge (p : N) (x : V p) (c : TreeN → SixArm.Site) (d : Bool)
        (z y : TreeN → V p) (hz : Fits p x c d z)
        (hy : ∀ i, Graph p (c i) i (rotor i) d (z i) (y i)) (l : TreeN → TreeN) :
        ∃ n : TreeN → TreeN, LongWindow n ∧
        ConvergesTo (fun i => Q p (y i) (vector p x c l n d i)) 𝟘 := by
    obtain ⟨n,hn⟩ := BornStrong.diagonal p x cubicWindow
    refine ⟨n,?_,?_⟩
    · intro k
      obtain ⟨r,hr⟩ := cubic_long_window k
      exact ⟨r,fun i hi => TOField.le_trans (hr i hi) (TOField.natCast_le (hn i).1)⟩
    apply small (fun i => r73_sqDist_nonneg p _ _)
    intro k
    let a := s (s k)
    obtain ⟨j,hj⟩ := hz a
    refine ⟨TreeN.maxN j a,?_⟩
    intro i hi
    obtain ⟨v,hv,_⟩ := exists_unique p (c i) i _ (rotor_unit i) d x
    have hc := scores p (c i) i _ d _ _
        (graph_sub p (c i) i _ (rotor_unit i) d x v (z i) (y i) hv (hy i)) (rotor_unit i)
    have h1 : Q p (y i) v ≤ E a := by
        rw [p3g_sqdist_symm]
        apply TreeR.le_of_forall_le_add_eps
        intro r
        obtain ⟨w,hw⟩ := hc r
        exact TreeR.le_trans (hw w (TreeN.le_refl w)).2 (TreeR.add_le_add_right _
            (hj i (TreeN.le_trans (TreeN.le_maxN_left _ _) hi) w))
    have hn' : n i ≤ₚ l i+n i := by rw [TreeN.add_comm]; exact TreeN.le_add _ _
    have h2 := TreeR.le_trans ((hn i).2 _ hn' (c i) _ (rotor_unit i) d v hv)
        (ofQ_le_ofQ (eps_le_eps (TreeN.le_trans (TreeN.le_maxN_right _ _) hi)))
    rw [p3g_sqdist_symm] at h2
    have ht := TreeR.le_trans (p3j_sqdist_triangle_bound p (y i) v (vector p x c l n d i))
        (TreeR.add_le_add (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg h1)
            (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg h2))
    unfold a at ht
    rw [omegaRealTwo_mul_eq_add,half,half] at ht
    exact ht

end CNNA.BornApprox
