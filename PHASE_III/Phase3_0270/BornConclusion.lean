import Phase3_0270.BornDistance

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.JointStep CNNA.SixArmBudget CNNA.SixArmDecision CNNA.FiniteGain CNNA.ReducedScores
namespace CNNA.BornConclusion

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
open CNNA.BornDistance

theorem strong (p : N) (y : TreeN → V p) (v : V p)
        (h : ConvergesTo (fun i => Q p (y i) v) 𝟘) : OmegaHaarCompletionConverges p y v := by
    apply (r73_haarConverges_iff_sqDist _ _ _).mpr
    intro k
    obtain ⟨j,hj⟩ := h k
    refine ⟨j,fun i hi => ?_⟩
    have hh := (hj i hi).1
    dsimp only at hh
    rw [zero_add,p3g_sqdist_symm] at hh
    exact hh

theorem terminal (p : N) (x : V p) (c : TreeN → SixArm.Site) (d : Bool)
        (t w : F) (ht : ConvergesTo (fun i => D (SixArm.bank p (c i) x)) t)
        (hw : ConvergesTo (fun i => mass p (c i) x d) w) :
        ∃ y : TreeN → V p, (∀ i, Graph p (c i) i (rotor i) d x (y i)) ∧
        ConvergesTo (fun i => W p (y i)) (w+t*H) ∧
        (∀ v, ∀ k, ∃ j, ∀ i, j ≤ₚ i → t*(H*H) ≤ Q p (y i) v + E k) ∧
        (𝟘 < t → ∀ j, Deep j → ∀ v, ¬ OmegaHaarCompletionConverges p (fun i => y (j i)) v) := by
    obtain ⟨y,hy⟩ := BornFamily.simultaneous p c d x
    obtain ⟨h,n,_,hn⟩ := finish p x c d _ y (fixed_fits p x c d) hy t w ht hw
    exact ⟨y,hy,h,fun v => distance_floor p c y v _ n diagonal_deep hn,
        fun hp => no_subsequence p c y _ n diagonal_deep
            (TreeR.mul_pos hp (TreeR.mul_pos c109_half_pos c109_half_pos)) hn⟩

theorem compressed (p : N) (x : V p) (c : SixArm.Site) (d : Bool)
        (l : TreeN → TreeN) (hl : Deep l) (g : F)
        (hg : ConvergesTo (fun i => gain i (l i)) g) :
        let t := D (SixArm.bank p c x)
        ∃ y : TreeN → V p, (∀ i, Graph p c i (rotor i) d (J p c (l i) x) (y i)) ∧
        let v := fun i => J p c (l i) (y i)
        ConvergesTo (fun i => Q p (v i) (target p c x d)) ((g*t)*(H*H)) ∧
        (g*t = 𝟘 → OmegaHaarCompletionConverges p v (target p c x d)) ∧
        (𝟘 < t → 𝟘 < g → ∀ j, Deep j → ∀ u, ¬ OmegaHaarCompletionConverges p (fun i => v (j i)) u) := by
    intro t
    obtain ⟨y,hy⟩ := BornFamily.simultaneous_prefix p (fun _ => c) d x l
    have hz := restrict_fits p x (fun _ => c) d l hl
    have h := cut_error p x c d _ y hz hy l hl g hg
    refine ⟨y,hy,h,?_,excluded p x (fun _ => c) d _ y hz hy l hl t g
        (omegaRealConverges_constant _) hg⟩
    intro h0
    unfold t at h0
    rw [h0,zero_mul] at h
    exact strong p _ _ h

theorem subquadratic (p : N) (x : V p) (c : SixArm.Site) (d : Bool)
        (l : TreeN → TreeN) (hl : Deep l)
        (h : ConvergesTo (fun i => scaledTime i (l i)) 𝟘) :
        ∃ y : TreeN → V p, (∀ i, Graph p c i (rotor i) d (J p c (l i) x) (y i)) ∧
        OmegaHaarCompletionConverges p (fun i => J p c (l i) (y i)) (target p c x d) := by
    obtain ⟨y,hy,_,h0,_⟩ := compressed p x c d l hl 𝟘 ((short_iff l).mp h)
    exact ⟨y,hy,h0 (zero_mul _)⟩

theorem geometric (p : N) (x : V p) (c : SixArm.Site) (d : Bool)
        (e : TreeN → OmegaHaarAnchorIndex) (he : ∀ i, OmegaHaarAnchorLE (EnclosingCut.home c) (e i))
        (l : TreeN → TreeN) (hl : Deep l) (g : F)
        (hg : ConvergesTo (fun i => gain i (l i)) g) :
        let t := D (SixArm.bank p c x)
        ∃ y : TreeN → V p, (∀ i, Graph p c i (rotor i) d (cut p c x (e i) (l i)) (y i)) ∧
        let v := fun i => cut p c (y i) (e i) (l i)
        ConvergesTo (fun i => Q p (v i) (target p c x d)) ((g*t)*(H*H)) ∧
        (g*t = 𝟘 → OmegaHaarCompletionConverges p v (target p c x d)) ∧
        (𝟘 < t → 𝟘 < g → ∀ j, Deep j → ∀ u, ¬ OmegaHaarCompletionConverges p (fun i => v (j i)) u) := by
    intro t
    obtain ⟨y,hy,hh⟩ := compressed p x c d l hl g hg
    refine ⟨y,fun i => ?_,?_⟩
    · rw [covered p c _ _ _ (he i)]
      exact hy i
    · have eq : (fun i => cut p c (y i) (e i) (l i)) = (fun i => J p c (l i) (y i)) :=
        funext (fun i => covered p c _ _ _ (he i))
      rw [eq]
      exact hh

end CNNA.BornConclusion
