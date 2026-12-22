import BornThreshold
import EulerCut

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.JointStep CNNA.SixArmBudget CNNA.SixArmDecision CNNA.FiniteGain CNNA.ReducedScores
namespace CNNA.BornCriterion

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

theorem necessary (p : N) (x : V p) (c : TreeN → SixArm.Site) (d : Bool)
        (z y : TreeN → V p) (hz : Fits p x c d z)
        (hy : ∀ i, Graph p (c i) i (rotor i) d (z i) (y i)) (t : F)
        (ht : ConvergesTo (fun i => D (SixArm.bank p (c i) x)) t) (hp : 𝟘 < t)
        (l j : TreeN → TreeN) (hj : Deep j) (v : V p)
        (hv : OmegaHaarCompletionConverges p (fun i => J p (c (j i)) (l (j i)) (y (j i))) v) :
        ConvergesTo (fun i => scaledTime (j i) (l (j i))) 𝟘 := by
    apply small (fun _ => time_nonneg _ _)
    intro k
    let τ := eps (K := QStar) k
    have hτ : 𝟘 < τ := eps_pos _
    have ht' : (𝟘 : F) < ofQ τ := by rw [← ofQ_zero]; exact ofQ_lt_ofQ hτ
    obtain ⟨r,hr,hg⟩ := scaled_exists _ _ (EulerCut.cut_limit τ (TOField.le_of_lt hτ))
    obtain ⟨b,hb⟩ := eventually_below p x c d z y hz hy t ht hp l _
        (EulerCut.cut_deep τ hτ) _ hg (scaled_positive _ _ ht' hr).2 j hj v hv
    exact ⟨b,fun i hi => TreeR.le_of_lt ((EulerCut.before τ _ _).mp (hb i hi))⟩

theorem classification (p : N) (x : V p) (c : SixArm.Site) (d : Bool)
        (l : TreeN → TreeN) (hl : Deep l) (hp : 𝟘 < D (SixArm.bank p c x)) :
        ∃ y : TreeN → V p, (∀ i, Graph p c i (rotor i) d (J p c (l i) x) (y i)) ∧
        let z := fun i => J p c (l i) (y i)
        (∀ v, ConvergesTo (fun i => B p v (z i)) (B p v (target p c x d))) ∧
        ((∃ v, OmegaHaarCompletionConverges p z v) ↔ ConvergesTo (fun i => scaledTime i (l i)) 𝟘) ∧
        (ConvergesTo (fun i => scaledTime i (l i)) 𝟘 → OmegaHaarCompletionConverges p z (target p c x d)) := by
    obtain ⟨y,hy⟩ := BornFamily.simultaneous_prefix p (fun _ => c) d x l
    have hz := restrict_fits p x (fun _ => c) d l hl
    have h (h0 : ConvergesTo (fun i => scaledTime i (l i)) 𝟘) :
            OmegaHaarCompletionConverges p (fun i => J p c (l i) (y i)) (target p c x d) := by
        have h1 := cut_error p x c d _ _ hz hy l hl 𝟘 ((short_iff l).mp h0)
        rw [zero_mul,zero_mul] at h1
        exact strong _ _ _ h1
    refine ⟨y,hy,BornWeak.weak_cut p x c d _ _ hz hy l hl,⟨?_,fun h0 => ⟨_,h h0⟩⟩,h⟩
    rintro ⟨v,hv⟩
    exact necessary p x (fun _ => c) d _ y hz hy _ (omegaRealConverges_constant _) hp l _
        diagonal_deep v hv

theorem cumulative (p : N) (x : V p) (e : TreeN → OmegaHaarAnchorIndex) (he : Exhausts e)
        (L : TreeN → TreeN) (hL : Deep L) (c : TreeN → SixArm.Site) (d : Bool) (t w : F)
        (ht : ConvergesTo (fun i => D (SixArm.bank p (c i) x)) t)
        (hw : ConvergesTo (fun i => mass p (c i) x d) w)
        (τ : QStar) (hτ : 𝟘 < τ) (u : F) (hu : ExpNeg (ofQ sixteenQ * ofQ τ) u) :
        ConvergesTo (observation p x e L c d (EulerCut.cut τ)) (w+(𝟙 + -u)*t*H) :=
    reduced p x e he L hL c _ d t _ w (EulerCut.cut_deep τ hτ) ht
        (scaled_gain _ _ _ (EulerCut.cut_limit τ (TOField.le_of_lt hτ)) hu) hw

theorem bin (p : N) (x : V p) (e : TreeN → OmegaHaarAnchorIndex) (he : Exhausts e)
        (L : TreeN → TreeN) (hL : Deep L) (c : TreeN → SixArm.Site) (d : Bool) (t w : F)
        (ht : ConvergesTo (fun i => D (SixArm.bank p (c i) x)) t)
        (hw : ConvergesTo (fun i => mass p (c i) x d) w)
        (σ τ : QStar) (hσ : 𝟘 < σ) (hst : σ ≤ τ) (v u : F)
        (hv : ExpNeg (ofQ sixteenQ * ofQ σ) v) (hu : ExpNeg (ofQ sixteenQ * ofQ τ) u) :
        let a := EulerCut.cut σ
        let b := EulerCut.cut τ
        let z := fun i => cut p (c i) x (e i) (L i)
        let r := fun i => SixArm.path p (c i) i (rotor i) (z i) (a i)
        ConvergesTo (fun i => SixArm.score p (c i) i (rotor i) (weight d) (r i) (TreeN.diff (a i) (b i)))
            ((v + -u)*t*H) := by
    intro a b z r
    have h1 := cumulative p x e he L hL c d t w ht hw σ hσ v hv
    have h2 := cumulative p x e he L hL c d t w ht hw τ (TOField.lt_of_lt_of_le hσ hst) u hu
    have h := TreeR.converges_add h2 (TreeR.converges_neg h1)
    rw [neg_add,add_add_add_comm,add_neg_cancel,zero_add,← neg_mul,← right_distrib,← neg_mul,
        ← right_distrib,neg_add,neg_neg,add_add_add_comm,add_neg_cancel,zero_add,add_comm (-u)] at h
    apply change_limit h
    intro i
    change SixArm.score _ _ _ _ _ _ _ = SixArm.score p (c i) i (rotor i) (weight d) (z i) (b i) +
        -SixArm.score p (c i) i (rotor i) (weight d) (z i) (a i)
    have h3 := concat p (c i) (z i) i _ (rotor_unit i) d (a i) (TreeN.diff (a i) (b i))
    have h4 : a i ≤ₚ b i := EulerCut.cut_mono hst i
    rw [TreeN.add_diff h4] at h3
    rw [h3,add_assoc,add_neg_cancel,add_zero]

theorem zero_bank (p : N) (x : V p) (c : SixArm.Site) (d : Bool)
        (l : TreeN → TreeN) (hl : Deep l) (he : D (SixArm.bank p c x) = 𝟘) :
        ∃ y : TreeN → V p, (∀ i, Graph p c i (rotor i) d (J p c (l i) x) (y i)) ∧
        OmegaHaarCompletionConverges p y (target p c x d) ∧
        OmegaHaarCompletionConverges p (fun i => J p c (l i) (y i)) (target p c x d) := by
    obtain ⟨y,hy⟩ := BornFamily.simultaneous_prefix p (fun _ => c) d x l
    have hz := restrict_fits p x (fun _ => c) d l hl
    have hd := distance p x c d _ _ hz hy
    rw [he,zero_mul] at hd
    refine ⟨y,hy,strong _ _ _ hd,strong _ _ _ ?_⟩
    let v := target p c x d
    have hr := target_close p c x d l hl
    have h : ConvergesTo (fun i => Q p (J p c (l i) (y i)) (J p c (l i) v)) 𝟘 := by
        apply squeeze (fun _ => r73_sqDist_nonneg p _ _) _ hd
        intro i
        have h1 := BornWindow.balance p c (l i) (Δ p (y i) v)
        have h2 := TreeR.add_le_add_right (W p (J p c (l i) (Δ p (y i) v)))
            (r73_sqDist_nonneg p (Δ p (y i) v) (J p c (l i) (Δ p (y i) v)))
        rw [zero_add,h1,sub] at h2
        exact h2
    have ht := TreeR.converges_add (TreeR.converges_mul (omegaRealConverges_constant omegaRealTwo) h)
        (TreeR.converges_mul (omegaRealConverges_constant omegaRealTwo) hr)
    rw [mul_zero,add_zero] at ht
    apply squeeze (fun _ => r73_sqDist_nonneg p _ _) _ ht
    intro i
    rw [p3g_sqdist_symm p v]
    exact p3j_sqdist_triangle_bound p _ _ _

end CNNA.BornCriterion
