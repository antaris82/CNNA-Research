import Phase3_0270.BornAction
import Phase3_0270.BornTail

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.JointStep CNNA.SixArmBudget CNNA.SixArmDecision CNNA.FiniteGain CNNA.ReducedScores
namespace CNNA.BornEscape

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

def part (p : N) (c : SixArm.Site) (x : V p) (m n : TreeN) : F :=
    inputPrefix (fun j => SixArm.inlet p c x (m+j)) n

def embed (p : N) (c : SixArm.Site) (x : V p) (m n : TreeN) : V p :=
    preparePrefix p c czero (fun j => SixArm.inlet p c x (m+j)) n

theorem norm_embed (p : N) (c : SixArm.Site) (x : V p) (m n : TreeN) :
        W p (embed p c x m n) = part p c x m n := by
    rw [← omegaHaarCompletion_pair_self,embed,prefix_prepare_energy]
    have h : D czero = 𝟘 := by unfold r173RotationNorm czero; rw [zero_mul,zero_add]
    rw [h,zero_add]
    rfl

theorem diff_embed (p : N) (c : SixArm.Site) (x y : V p) (m n : TreeN) :
        embed p c (Δ p x y) m n = Δ p (embed p c x m n) (embed p c y m n) := by
    unfold embed
    induction n with
    | nil =>
        apply omegaHaarCompletion_pair_ext p
        intro z
        change B p z (SixArm.prepare p c czero) =
            B p z (Δ p (SixArm.prepare p c czero) (SixArm.prepare p c czero))
        rw [omegaHaarCompletion_pair_difference_right,add_neg_cancel,probe]
        unfold BornCompression.dot czero
        rw [zero_mul,zero_mul,zero_add]
    | cons h n ih =>
        cases h
        apply omegaHaarCompletion_pair_ext p
        intro z
        change B p z (preparePrefix p c czero _ (s n)) = B p z (Δ p (preparePrefix p c czero _ (s n)) (preparePrefix p c czero _ (s n)))
        rw [StreamSynthesis.add_one,StreamSynthesis.add_one,StreamSynthesis.add_one,ih,
            omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
            omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
            omegaHaarCompletion_pair_difference_right,r169Frame_pair_right,r169Frame_pair_right,
            r169Frame_pair_right,TruncatedScores.inlet_difference]
        simp only [c106Diff,right_distrib,neg_mul,neg_add]
        rw [add_add_add_comm _ (-_) _ (-_),add_add_add_comm]

theorem reverse_diff (p : N) (x y : V p) :
        Δ p x (Δ p x y) = y := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
        neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add]

theorem part_move (p : N) (c : TreeN → SixArm.Site) (x : TreeN → V p) (y : V p)
        (m n : TreeN → TreeN) (hm : Deep m) {a : F}
        (ha : ConvergesTo (fun i => part p (c i) (x i) (m i) (n i)) a) :
        ConvergesTo (fun i => part p (c i) (Δ p (x i) y) (m i) (n i)) a := by
    let t := fun i z => embed p (c i) z (m i) (n i)
    have h1 : ConvergesTo (fun i => W p (t i (x i))) a :=
        change_limit ha (fun _ => norm_embed _ _ _ _ _)
    have hd : ConvergesTo (fun i => W p (Δ p (t i (Δ p (x i) y)) (t i (x i)))) 𝟘 := by
        apply change_limit (missing_tail p y c m n hm)
        intro i
        rw [swap]
        unfold t
        rw [← diff_embed,reverse_diff,norm_embed]
        rfl
    have hh := energy_move p (fun i => t i (Δ p (x i) y)) (fun i => t i (x i)) h1 hd
    exact change_limit hh (fun _ => (norm_embed _ _ _ _ _).symm)

theorem distance_floor (p : N) (c : TreeN → SixArm.Site) (x : TreeN → V p) (y : V p)
        (m n : TreeN → TreeN) (hm : Deep m) {a : F}
        (ha : ConvergesTo (fun i => part p (c i) (x i) (m i) (n i)) a) (k : TreeN) :
        ∃ j, ∀ i, j ≤ₚ i → a ≤ W p (Δ p (x i) y) + E k := by
    obtain ⟨j,hj⟩ := part_move p c x y m n hm ha k
    refine ⟨j,fun i hi => TreeR.le_trans (hj i hi).2 (TreeR.add_le_add_right _ ?_)⟩
    rw [← omegaHaarCompletion_pair_self]
    exact shifted_budget p (c i) _ (m i) (n i)

theorem no_subsequence (p : N) (c : TreeN → SixArm.Site) (x : TreeN → V p)
        (m n : TreeN → TreeN) (hm : Deep m) {a : F} (hp : 𝟘 < a)
        (ha : ConvergesTo (fun i => part p (c i) (x i) (m i) (n i)) a)
        (j : TreeN → TreeN) (hj : Deep j) (y : V p) :
        ¬ OmegaHaarCompletionConverges p (fun i => x (j i)) y := by
    intro hh
    have hz : a ≤ 𝟘 := by
        apply TreeR.le_of_forall_le_add_eps
        intro k
        obtain ⟨b,hb⟩ := distance_floor p c x y m n hm ha (s k)
        obtain ⟨r,hr⟩ := hj b
        obtain ⟨l,hl⟩ := (r73_haarConverges_iff_sqDist p _ _).mp hh (s k)
        let i := TreeN.maxN r l
        have h1 := hb _ (hr i (TreeN.le_maxN_left _ _))
        have h2 := hl i (TreeN.le_maxN_right _ _)
        change W p (Δ p y (x (j i))) ≤ E (s k) at h2
        rw [swap] at h2
        have h := TreeR.le_trans h1 (TreeR.add_le_add_right (E (s k)) h2)
        rw [half] at h
        rw [zero_add]
        exact h
    exact TreeR.lt_irrefl _ (TreeR.lt_of_lt_of_le hp hz)


def vector (p : N) (x : V p) (c : TreeN → SixArm.Site) (m n : TreeN → TreeN)
        (d : Bool) (i : TreeN) : V p :=
    effect p (c i) i (rotor i) d (m i + n i) x

theorem deep_limit (p : N) (x : V p) (c : TreeN → SixArm.Site) (m n : TreeN → TreeN)
        (d : Bool) (t r a : F) (hm : Deep m)
        (ht : ConvergesTo (fun i => D (SixArm.bank p (c i) x)) t)
        (hr : ConvergesTo (fun i => cl104Pow (R i) (m i)) r)
        (ha : ConvergesTo (fun i => gain i (n i)) a) :
        ConvergesTo (fun i => part p (c i) (vector p x c m n d i) (m i) (n i))
            (a*(r*t)*H + -((a*H)*(a*H)*(r*t))) := by
    obtain ⟨hl,hh⟩ := shifted_limit p x c m n d t r a hm ht hr ha
    apply change_limit (TreeR.converges_add hl (TreeR.converges_neg hh))
    intro i
    have eq := BornTail.ledger p (c i) i (rotor i) (rotor_unit i) d (m i) (n i) x
    dsimp only at eq ⊢
    rw [← eq,add_comm (D _),add_assoc,add_neg_cancel,add_zero]
    rfl

theorem long_gain (n : TreeN → TreeN) (hn : LongWindow n) :
        ConvergesTo (fun i => gain i (n i)) 𝟙 := by
    have h := TreeR.converges_add (omegaRealConverges_constant (𝟙 : F))
        (TreeR.converges_neg (diagonal_tail_limit n hn))
    rw [neg_zero,add_zero] at h
    exact h

theorem short_survival (m : TreeN → TreeN) (hm : ConvergesTo (fun i => gain i (m i)) 𝟘) :
        ConvergesTo (fun i => cl104Pow (R i) (m i)) 𝟙 := by
    have h := TreeR.converges_add (omegaRealConverges_constant (𝟙 : F)) (TreeR.converges_neg hm)
    rw [neg_zero,add_zero] at h
    apply change_limit h
    intro i
    dsimp only [gain]
    rw [neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add]

theorem quarter (p : N) (x : V p) (c : TreeN → SixArm.Site) (m n : TreeN → TreeN)
        (d : Bool) (t r : F) (hm : Deep m)
        (ht : ConvergesTo (fun i => D (SixArm.bank p (c i) x)) t)
        (hr : ConvergesTo (fun i => cl104Pow (R i) (m i)) r)
        (hn : LongWindow n) :
        ConvergesTo (fun i => part p (c i) (vector p x c m n d i) (m i) (n i)) ((r*t)*(H*H)) := by
    have h := deep_limit p x c m n d t r 𝟙 hm ht hr (long_gain n hn)
    have h2 : H*H+H*H=H := by rw [← left_distrib,c109_half_double,mul_one]
    have h3 : H + -(H*H) = H*H := by
        conv => lhs; lhs; rw [← h2]
        rw [add_assoc,add_neg_cancel,add_zero]
    rw [one_mul,one_mul,mul_comm (H*H) (r*t),← mul_neg,← left_distrib,h3] at h
    exact h

theorem no_strong_limit (p : N) (x : V p) (c : TreeN → SixArm.Site) (m n : TreeN → TreeN)
        (d : Bool) (t : F) (hm : Deep m)
        (ht : ConvergesTo (fun i => D (SixArm.bank p (c i) x)) t) (hp : 𝟘 < t)
        (hr : ConvergesTo (fun i => gain i (m i)) 𝟘) (hn : LongWindow n)
        (j : TreeN → TreeN) (hj : Deep j) (y : V p) :
        ¬ OmegaHaarCompletionConverges p (fun i => vector p x c m n d (j i)) y := by
    have h := quarter p x c m n d t 𝟙 hm ht (short_survival m hr) hn
    rw [one_mul] at h
    exact no_subsequence p c _ m n hm (TreeR.mul_pos hp (TreeR.mul_pos c109_half_pos c109_half_pos)) h j hj y

end CNNA.BornEscape
