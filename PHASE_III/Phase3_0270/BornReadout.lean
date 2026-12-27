import Phase3_0270.BornEscape
import Phase3_0270.DiagonalInlet

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.JointStep CNNA.SixArmBudget CNNA.SixArmDecision CNNA.FiniteGain CNNA.ReducedScores
namespace CNNA.BornReadout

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

theorem concat (p : N) (c : SixArm.Site) (x : V p) (b : TreeN) (u : C)
        (hu : r173RotationUnit u) (d : Bool) (m n : TreeN) :
        SixArm.score p c b u (weight d) x (m+n) =
            SixArm.score p c b u (weight d) (SixArm.path p c b u x m) n +
            SixArm.score p c b u (weight d) x m := by
    rw [SixArm.score_eq p c b u hu,SixArm.score_eq p c b u hu,SixArm.score_eq p c b u hu,
        SixArm.read_path p c b u hu,book_concat]

theorem pow_sum (r : F) (m n : TreeN) :
        cl104Pow r (m+n) = cl104Pow r m * cl104Pow r n := by
    induction n with
    | nil =>
        change cl104Pow r (m+o) = cl104Pow r m * cl104Pow r o
        rw [TreeN.add_zero,cl104_pow_zero,mul_one]
    | cons d n ih =>
        cases d
        change cl104Pow r (m+s n) = cl104Pow r m * cl104Pow r (s n)
        rw [TreeN.add_succ,cl104_pow_succ,ih,cl104_pow_succ,mul_left_comm]

theorem split_gain (m n : TreeN → TreeN) (a : F)
        (hm : ConvergesTo (fun i => gain i (m i)) 𝟘)
        (ha : ConvergesTo (fun i => gain i (m i+n i)) a) :
        ConvergesTo (fun i => gain i (n i)) a := by
    have hz : ConvergesTo (fun i => gain i (m i) * cl104Pow (R i) (n i)) 𝟘 := by
        apply squeeze _ _ hm
        · intro i
          apply c109_mul_nonneg (gain_nonneg _ _)
          induction n i with
          | nil => exact TreeR.le_of_lt TreeR.zero_lt_one
          | cons d j ih =>
            cases d
            exact c109_mul_nonneg (TreeR.le_of_lt (native_outlet_survival_interval i).1) ih
        · intro i
          have h := TreeR.mul_le_mul_of_nonneg_left (gain_nonneg i (m i))
              (FixedOmega.pow_anti i (TreeN.zero_le (n i)))
          rw [cl104_pow_zero,mul_one] at h
          exact h
    have h := TreeR.converges_add ha (TreeR.converges_neg hz)
    rw [neg_zero,add_zero] at h
    apply change_limit h
    intro i
    dsimp only [gain]
    rw [pow_sum,right_distrib,one_mul,neg_mul,neg_add,neg_neg,add_assoc,
        add_comm (-cl104Pow _ (n i)),← add_assoc (-(cl104Pow _ (m i) * _)),neg_add_cancel,zero_add]

def early (l : TreeN → TreeN) (i : TreeN) : TreeN := if i ≤ₚ l i then i else l i

theorem split (l : TreeN → TreeN) (hl : Deep l) :
        Deep (early l) ∧ (∀ i, early l i ≤ₚ l i) ∧
        ConvergesTo (fun i => gain i (early l i)) 𝟘 := by
    refine ⟨?_,?_,squeeze (fun _ => gain_nonneg _ _) ?_ diagonal_gain⟩
    · intro k
      obtain ⟨j,hj⟩ := hl k
      refine ⟨TreeN.maxN j k,fun i hi => ?_⟩
      unfold early
      split
      · exact TreeN.le_trans (TreeN.le_maxN_right _ _) hi
      · exact hj i (TreeN.le_trans (TreeN.le_maxN_left _ _) hi)
    · intro i
      unfold early
      split
      · assumption
      · exact TreeN.le_refl _
    · intro i
      apply FixedOmega.gain_mono
      unfold early
      split
      · exact TreeN.le_refl _
      · rename_i h
        exact TreeN.le_of_not_lt (fun g => h (TreeN.le_of_lt g))

theorem scalar_limit (p : N) (x : V p) (c : TreeN → SixArm.Site) (l : TreeN → TreeN)
        (d : Bool) (t a w : F) (hl : Deep l)
        (ht : ConvergesTo (fun i => D (SixArm.bank p (c i) x)) t)
        (ha : ConvergesTo (fun i => gain i (l i)) a)
        (hw : ConvergesTo (fun i => mass p (c i) x d) w) :
        ConvergesTo (fun i => SixArm.score p (c i) i (rotor i) (weight d) x (l i)) (w+a*t*H) := by
    obtain ⟨hm,hml,hg⟩ := split l hl
    let m := early l
    let n := fun i => TreeN.diff (m i) (l i)
    have hmn : ∀ i, m i+n i=l i := fun i => TreeN.add_diff (hml i)
    have h1 := split_gain m n a hg (change_limit ha (fun i => by rw [hmn]))
    have h2 := (shifted_limit p x c m n d t 𝟙 a hm ht (short_survival m hg) h1).1
    rw [one_mul] at h2
    have h3 := TreeR.converges_add (atom_difference p x m hm hg c rotor rotor_unit d) hw
    rw [zero_add] at h3
    apply change_limit (TreeR.converges_add h3 h2)
    intro i
    dsimp only
    rw [← hmn i,concat p (c i) x i _ (rotor_unit i),add_assoc _ (-(mass _ _ _ _)),
        neg_add_cancel,add_zero,add_comm]

theorem reduced (p : N) (x : V p) (e : TreeN → OmegaHaarAnchorIndex) (he : Exhausts e)
        (L : TreeN → TreeN) (hL : Deep L) (c : TreeN → SixArm.Site) (l : TreeN → TreeN)
        (d : Bool) (t a w : F) (hl : Deep l)
        (ht : ConvergesTo (fun i => D (SixArm.bank p (c i) x)) t)
        (ha : ConvergesTo (fun i => gain i (l i)) a)
        (hw : ConvergesTo (fun i => mass p (c i) x d) w) :
        ConvergesTo (fun i => SixArm.score p (c i) i (rotor i) (weight d)
            (cut p (c i) x (e i) (L i)) (l i)) (w+a*t*H) :=
    (joint_limits p x e he L hL c (fun i => i) rotor rotor_unit l d _).mp
        (scalar_limit p x c l d t a w hl ht ha hw)

theorem enlarge (m n : TreeN → TreeN) (hn : LongWindow n) :
        LongWindow (fun i => m i+n i) := by
    intro k
    obtain ⟨b,hb⟩ := hn k
    refine ⟨b,fun i hi => TOField.le_trans (hb i hi) (TOField.natCast_le ?_)⟩
    dsimp only
    rw [TreeN.add_comm]
    exact TreeN.le_add _ _

theorem later (m n : TreeN → TreeN) (hm : Deep m) : Deep (fun i => m i+n i) := by
    intro k
    obtain ⟨b,hb⟩ := hm k
    exact ⟨b,fun i hi => TreeN.le_trans (hb i hi) (TreeN.le_add _ _)⟩


theorem calibrated (p : N) (c : SixArm.Site) (v : C) (hv : r173RotationUnit v) (d : Bool) :
        let x := SixArm.prepare p c v
        let z := vector p x (fun _ => c) (fun i => i) cubicWindow d
        ConvergesTo (fun i => W p (z i)) H ∧
        ConvergesTo (fun i => part p c (z i) i (cubicWindow i)) (H*H) ∧
        ∀ j, Deep j → ∀ y, ¬ OmegaHaarCompletionConverges p (fun i => z (j i)) y := by
    intro x z
    have ht : ConvergesTo (fun _ : TreeN => D (SixArm.bank p c x)) 𝟙 := by
        unfold x
        rw [SixArm.prepared,hv]
        exact omegaRealConverges_constant _
    have h := (pure_limit p (fun _ => c) (fun i => i+cubicWindow i)
        (fun _ => v) d 𝟙 𝟙 (long_gain _ (enlarge (fun i => i) cubicWindow cubic_long_window))
        (by rw [hv]; exact omegaRealConverges_constant _)).1
    rw [one_mul,one_mul] at h
    have h1 := quarter p x (fun _ => c) (fun i => i) cubicWindow d 𝟙 𝟙 diagonal_deep ht
        (short_survival _ diagonal_gain) cubic_long_window
    rw [one_mul,one_mul] at h1
    exact ⟨h,h1,no_strong_limit p x (fun _ => c) _ _ d 𝟙 diagonal_deep ht
        TreeR.zero_lt_one diagonal_gain cubic_long_window⟩

end CNNA.BornReadout
