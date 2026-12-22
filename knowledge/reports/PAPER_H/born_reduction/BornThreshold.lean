import BornWeak
import EulerLaw

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.JointStep CNNA.SixArmBudget CNNA.SixArmDecision CNNA.FiniteGain CNNA.ReducedScores
namespace CNNA.BornThreshold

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

theorem compare_parts (p : N) (c : SixArm.Site) (y v : V p) (m k l : TreeN)
        (hl : m+k ≤ₚ l) :
        part p c (Δ p (J p c (m+k) y) v) m k ≤ Q p (J p c l y) v := by
    have eq : part p c (Δ p (J p c (m+k) y) v) m k = part p c (Δ p (J p c l y) v) m k := by
        let a := fun n j => SixArm.inlet p c (Δ p (J p c n y) v) (m+j)
        refine (prefix_agree o r173RotationOne ⟨czero,a (m+k),fun _ => czero⟩
            ⟨czero,a l,fun _ => czero⟩ rfl k ?_).2
        intro i hi
        have h := TreeN.add_lt_add_left m hi
        have h' := TreeN.lt_of_lt_of_le h hl
        change a (m+k) i = a l i
        unfold a restrictInput
        rw [TruncatedScores.inlet_difference,TruncatedScores.inlet_difference,
            (omega_prefix_realization p c _ _ _).2.2.1 _ h,(omega_prefix_realization p c _ _ _).2.2.1 _ h']
    rw [eq,r73HaarSqDist,← omegaHaarCompletion_pair_self]
    exact shifted_budget _ _ _ _ _

theorem eventually_below (p : N) (x : V p) (c : TreeN → SixArm.Site) (d : Bool)
        (z y : TreeN → V p) (hz : Fits p x c d z)
        (hy : ∀ i, Graph p (c i) i (rotor i) d (z i) (y i)) (t : F)
        (ht : ConvergesTo (fun i => D (SixArm.bank p (c i) x)) t) (hp : 𝟘 < t)
        (l n : TreeN → TreeN) (hn : Deep n) (g : F) (hg : ConvergesTo (fun i => gain i (n i)) g)
        (hgp : 𝟘 < g) (j : TreeN → TreeN) (hj : Deep j) (v : V p)
        (hv : OmegaHaarCompletionConverges p (fun i => J p (c (j i)) (l (j i)) (y (j i))) v) :
        ∃ b, ∀ i, b ≤ₚ i → TreeN.PathLT (l (j i)) (n (j i)) := by
    obtain ⟨hm,hml,_⟩ := BornReadout.split n hn
    obtain ⟨k,hk⟩ := RealProtectedDecision.small_double
        (TreeR.mul_pos (TreeR.mul_pos hgp hp) (TreeR.mul_pos c109_half_pos c109_half_pos))
    have h := part_move p c _ v (early n) (fun i => TreeN.diff (early n i) (n i)) hm
        (interval p x c d _ _ hz hy n hn t g ht hg)
    obtain ⟨b,hb⟩ := h k
    obtain ⟨r,hr⟩ := hj b
    obtain ⟨q,hq⟩ := (r73_haarConverges_iff_sqDist _ _ _).mp hv k
    refine ⟨TreeN.maxN r q,?_⟩
    intro i hi
    rcases TreeN.le_or_lt (n (j i)) (l (j i)) with he | he
    · have h1 := (hb _ (hr i (TreeN.le_trans (TreeN.le_maxN_left _ _) hi))).2
      have h2 := hq i (TreeN.le_trans (TreeN.le_maxN_right _ _) hi)
      rw [p3g_sqdist_symm] at h2
      have h3 := compare_parts p (c (j i)) (y (j i)) v (early n (j i))
          (TreeN.diff (early n (j i)) (n (j i))) (l (j i)) (by rw [TreeN.add_diff (hml _)]; exact he)
      rw [TreeN.add_diff (hml _)] at h3
      exact False.elim (TreeR.not_lt_of_le
          (TreeR.le_trans h1 (TreeR.add_le_add_right _ (TreeR.le_trans h3 h2))) hk)
    · exact he

theorem cofinal {f : TreeN → F} {a : F} (h : ConvergesTo f a) (j : TreeN → TreeN) (hj : Deep j) :
        ConvergesTo (fun i => f (j i)) a := by
    intro k
    obtain ⟨b,hb⟩ := h k
    obtain ⟨r,hr⟩ := hj b
    exact ⟨r,fun i hi => hb _ (hr i hi)⟩


end CNNA.BornThreshold
