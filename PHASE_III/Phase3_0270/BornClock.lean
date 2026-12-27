import Phase3_0270.BornRefinement
import Phase3_0270.NativeEuler

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.JointStep CNNA.SixArmBudget CNNA.SixArmDecision CNNA.FiniteGain CNNA.ReducedScores
namespace CNNA.BornClock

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

def observation (p : N) (x : V p) (e : TreeN → OmegaHaarAnchorIndex)
        (L : TreeN → TreeN) (c : TreeN → SixArm.Site) (d : Bool)
        (n : TreeN → TreeN) (i : TreeN) : F :=
    SixArm.score p (c i) i (rotor i) (weight d) (cut p (c i) x (e i) (L i)) (n i)

theorem two_times (p : N) (x : V p) (e : TreeN → OmegaHaarAnchorIndex) (he : Exhausts e)
        (L : TreeN → TreeN) (hL : Deep L) (c : TreeN → SixArm.Site) (d : Bool) (t w : F)
        (ht : ConvergesTo (fun i => D (SixArm.bank p (c i) x)) t)
        (hw : ConvergesTo (fun i => mass p (c i) x d) w) :
        let f := observation p x e L c d
        ConvergesTo (f (fun i => i)) w ∧
        ConvergesTo (f (fun i => i+cubicWindow i)) (w+t*H) ∧
        (𝟘 < t → ¬ ∃ a, ∀ n, Deep n → ConvergesTo (f n) a) := by
    intro f
    have hs := reduced p x e he L hL c _ d t _ w diagonal_deep ht diagonal_gain hw
    have hd := later _ cubicWindow diagonal_deep
    have hb := reduced p x e he L hL c _ d t _ w hd ht
        (long_gain _ (enlarge (fun i => i) cubicWindow cubic_long_window)) hw
    rw [zero_mul,zero_mul,add_zero] at hs
    rw [one_mul] at hb
    refine ⟨hs,hb,?_⟩
    rintro hp ⟨a,ha⟩
    have eq := (TreeR.limit_unique hs (ha _ diagonal_deep)).trans (TreeR.limit_unique (ha _ hd) hb)
    have h := TreeR.add_lt_add_right w (TreeR.mul_pos hp c109_half_pos)
    rw [zero_add,add_comm,← eq] at h
    exact TreeR.lt_irrefl _ h

theorem finite_tail (p : N) (x : V p) (c : TreeN → SixArm.Site) (d : Bool)
        (n : TreeN → TreeN) (hn : Deep n) (t a : F)
        (ht : ConvergesTo (fun i => D (SixArm.bank p (c i) x)) t)
        (ha : ConvergesTo (fun i => gain i (n i)) a) :
        let v := fun i => effect p (c i) i (rotor i) d (n i) x
        ConvergesTo (fun i => part p (c i) (v i) (early n i) (TreeN.diff (early n i) (n i)))
            (a*t*H + -((a*H)*(a*H)*t)) := by
    intro v
    obtain ⟨hm,hml,hg⟩ := BornReadout.split n hn
    let m := early n
    let k := fun i => TreeN.diff (m i) (n i)
    have hmn : ∀ i, m i+k i=n i := fun i => TreeN.add_diff (hml i)
    have h1 := split_gain m k a hg (change_limit ha (fun i => by rw [hmn]))
    have h2 := deep_limit p x c m k d t 𝟙 a hm ht (short_survival m hg) h1
    rw [one_mul] at h2
    apply change_limit h2
    intro i
    dsimp only [vector,v]
    rw [hmn]

theorem scaled (p : N) (x : V p) (e : TreeN → OmegaHaarAnchorIndex) (he : Exhausts e)
        (L : TreeN → TreeN) (hL : Deep L) (c : TreeN → SixArm.Site) (d : Bool) (t w : F)
        (ht : ConvergesTo (fun i => D (SixArm.bank p (c i) x)) t)
        (hw : ConvergesTo (fun i => mass p (c i) x d) w)
        (n : TreeN → TreeN) (hn : Deep n) (τ : F)
        (hτ : ConvergesTo (fun i => scaledTime i (n i)) τ) :
        ∃ y, ExpNeg (ofQ sixteenQ * τ) y ∧
        let a := 𝟙 + -y
        let v := fun i => effect p (c i) i (rotor i) d (n i) x
        ConvergesTo (observation p x e L c d n) (w+a*t*H) ∧
        ConvergesTo (fun i => part p (c i) (v i) (early n i) (TreeN.diff (early n i) (n i)))
            (a*t*H + -((a*H)*(a*H)*t)) := by
    obtain ⟨y,hy,ha⟩ := scaled_exists n τ hτ
    exact ⟨y,hy,reduced p x e he L hL c n d t _ w hn ht ha hw,
        finite_tail p x c d n hn t _ ht ha⟩

theorem contrast (p : N) (x : V p) (e : TreeN → OmegaHaarAnchorIndex) (he : Exhausts e)
        (L : TreeN → TreeN) (hL : Deep L) (c : SixArm.Site)
        (n : TreeN → TreeN) (hn : Deep n) (a : F)
        (ha : ConvergesTo (fun i => gain i (n i)) a) :
        let f := fun d => observation p x e L (fun _ => c) d n
        ConvergesTo (fun i => f false i + -f true i) (mass p c x false + -mass p c x true) := by
    intro f
    have h (d : Bool) := reduced p x e he L hL (fun _ => c) n d _ a _ hn
        (omegaRealConverges_constant _) ha (omegaRealConverges_constant _)
    have h1 := TreeR.converges_add (h false) (TreeR.converges_neg (h true))
    rw [neg_add,add_add_add_comm,add_neg_cancel,add_zero] at h1
    exact h1


theorem projected_tail (p : N) (x : V p) (e : TreeN → OmegaHaarAnchorIndex) (he : Exhausts e)
        (L : TreeN → TreeN) (hL : Deep L) (c : TreeN → SixArm.Site) (d : Bool)
        (n : TreeN → TreeN) (hn : Deep n) (t a : F)
        (ht : ConvergesTo (fun i => D (SixArm.bank p (c i) x)) t)
        (ha : ConvergesTo (fun i => gain i (n i)) a) :
        let v := fun i => effect p (c i) i (rotor i) d (n i) (cut p (c i) x (e i) (L i))
        ConvergesTo (fun i => part p (c i) (v i) (early n i) (TreeN.diff (early n i) (n i)))
            (a*t*H + -((a*H)*(a*H)*t)) := by
    intro v
    apply part_close p c _ v _ _ (finite_tail p x c d n hn t a ht ha)
    apply small (fun _ => r73_sqDist_nonneg _ _ _)
    intro k
    obtain ⟨j,hj⟩ := cut_fits p x c d e he L hL k
    refine ⟨j,fun i hi => ?_⟩
    unfold v
    rw [p3g_sqdist_symm,r73HaarSqDist,← BornEffect.diff p (c i) i _ (rotor_unit i),
        BornEffect.energy p (c i) i _ (rotor_unit i)]
    exact hj i hi _

theorem positive (y t : F) (hy : 𝟘 < y) (ha : 𝟘 < 𝟙 + -y) (ht : 𝟘 < t) :
        let a := 𝟙 + -y
        𝟘 < a*t*H + -((a*H)*(a*H)*t) := by
    intro a
    have h : 𝟙 + -(a*H) = H + y*H := by
        unfold a
        rw [right_distrib,one_mul,neg_mul,neg_add,neg_neg,← add_assoc]
        have e : 𝟙 + -H = H := by rw [← c109_half_double,add_assoc,add_neg_cancel,add_zero]
        rw [e]
    have hb : 𝟘 < 𝟙 + -(a*H) := by
        rw [h]
        have hh := TreeR.add_le_add_right (y*H) (TreeR.le_of_lt c109_half_pos)
        rw [zero_add] at hh
        exact TreeR.lt_of_lt_of_le (TreeR.mul_pos hy c109_half_pos) hh
    have he := TreeR.mul_pos hb (TreeR.mul_pos (TreeR.mul_pos ha c109_half_pos) ht)
    change 𝟘 < (𝟙 + -(a*H)) * (a*H*t) at he
    rw [right_distrib,one_mul,neg_mul,← mul_assoc (a*H),mul_right_comm a H t] at he
    exact he

theorem positive_time (p : N) (x : V p) (e : TreeN → OmegaHaarAnchorIndex) (he : Exhausts e)
        (L : TreeN → TreeN) (hL : Deep L) (c : TreeN → SixArm.Site) (d : Bool)
        (n : TreeN → TreeN) (hn : Deep n) (t τ : F)
        (ht : ConvergesTo (fun i => D (SixArm.bank p (c i) x)) t)
        (hτ : ConvergesTo (fun i => scaledTime i (n i)) τ) (hp : 𝟘 < t) (hpos : 𝟘 < τ) :
        let v := fun i => effect p (c i) i (rotor i) d (n i) (cut p (c i) x (e i) (L i))
        ∀ j, Deep j → ∀ u, ¬ OmegaHaarCompletionConverges p (fun i => v (j i)) u := by
    intro v
    obtain ⟨y,hy,ha⟩ := scaled_exists n τ hτ
    obtain ⟨h1,h2⟩ := scaled_positive τ y hpos hy
    exact no_subsequence p c v _ _ (BornReadout.split n hn).1 (positive y t h1 h2 hp)
        (projected_tail p x e he L hL c d n hn t _ ht ha)

theorem positive_depth (p : N) (x : V p) (c : SixArm.Site) (d : Bool)
        (l : TreeN → TreeN) (hl : Deep l) (τ : F)
        (hτ : ConvergesTo (fun i => scaledTime i (l i)) τ) (hpos : 𝟘 < τ)
        (hp : 𝟘 < D (SixArm.bank p c x)) :
        ∃ y, ExpNeg (ofQ sixteenQ * τ) y ∧
        ∃ v : TreeN → V p, (∀ i, Graph p c i (rotor i) d (J p c (l i) x) (v i)) ∧
        let z := fun i => J p c (l i) (v i)
        ConvergesTo (fun i => Q p (z i) (target p c x d))
            (((𝟙 + -y)*D (SixArm.bank p c x))*(H*H)) ∧
        ∀ j, Deep j → ∀ u, ¬ OmegaHaarCompletionConverges p (fun i => z (j i)) u := by
    obtain ⟨y,hy,ha⟩ := scaled_exists l τ hτ
    obtain ⟨v,hv,hd,_,h⟩ := BornConclusion.compressed p x c d l hl _ ha
    exact ⟨y,hy,v,hv,hd,h hp (scaled_positive τ y hpos hy).2⟩

end CNNA.BornClock
