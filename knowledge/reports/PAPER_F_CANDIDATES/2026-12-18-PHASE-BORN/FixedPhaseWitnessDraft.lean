import FixedPhaseReadDraft
import Phase3_0212.C99Carrier
import Rootless_Global.G632HaarPositiveRationalSquareRoot

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "V" => ffMCSiblingChart
local notation "Z" => omegaHaarCompletion_zero
local notation "J" => fun k => Child (r248Arity k)
local notation "C" => r173RotationCoord

theorem ff_fixed_phase_contrast_root (k : TreeN) :
    ∃ b : F, 𝟘 < b ∧ ∀ L : List (J k),
        b*b = c107SiblingLambda k L true + -(c107SiblingLambda k L true*c107SiblingLambda k L true) := by
    let a : QStar := inv (r249P k)
    let l : QStar := a*a
    have htwo : (𝟙+𝟙 : QStar) ≤ r249P k := by
        change (𝟙+𝟙 : QStar) ≤ natCast (s (s k))
        have hle : TreeN.PathLE (s (s o)) (s (s k)) :=
            TreeN.PathLE.succ_le _ _ (TreeN.PathLE.succ_le _ _ (TreeN.zero_le k))
        have h := TOField.natCast_le (K := QStar) hle
        change natCast (TreeN.one + TreeN.one) ≤ _ at h
        rw [natCast_add,natCast_one] at h
        exact h
    have h1P : (𝟙 : QStar) < r249P k :=
        TOField.lt_of_lt_of_le (TOField.lt_add_of_pos_right (x := (𝟙 : QStar)) TOField.zero_lt_one) htwo
    have hP := TOField.lt_trans TOField.zero_lt_one h1P
    have ha : 𝟘 < a := TOField.inv_pos hP
    have ha1 : a < 𝟙 := by
        have h := TOField.mul_lt_mul_of_pos_left ha h1P
        rw [mul_one,show a*r249P k = 𝟙 from inv_mul_cancel' (LocalStar.ne_zero_of_pos hP)] at h
        exact h
    have hl : 𝟘 < l := TOField.mul_pos ha ha
    have hl1 : l < 𝟙 := by
        have h := TOField.mul_lt_mul_of_pos_left ha ha1
        rw [mul_one] at h
        exact TOField.lt_trans h ha1
    have hd : (𝟘 : QStar) < 𝟙 + -l := by
        have h := TOField.add_lt_add_right (-l) hl1
        rwa [add_neg_cancel] at h
    have hd1 : (𝟙 : QStar) + -l ≤ 𝟙 := by
        have h := TOField.add_le_add_right (𝟙 : QStar) (show -l ≤ 𝟘 from by simpa only [neg_zero] using TOField.neg_le_neg (TOField.le_of_lt hl))
        rw [zero_add,add_comm (-l)] at h
        exact h
    let t := l*(𝟙 + -l)
    have ht : 𝟘 < t := TOField.mul_pos hl hd
    have ht1 : t ≤ 𝟙 := by
        have h := TOField.mul_le_mul_of_nonneg_left (TOField.le_of_lt hl) hd1
        rw [mul_one] at h
        exact TOField.le_trans h (TOField.le_of_lt hl1)
    refine ⟨mkR (r172RootCSeq t ht ht1),r172RootUnit_pos t ht ht1,fun L => ?_⟩
    rw [r172RootUnit_square]
    change ofQ (l*(𝟙 + -l)) = ofQ l + -(ofQ l*ofQ l)
    simp only [left_distrib,mul_one,mul_neg,ofQ_add,ofQ_neg,ofQ_mul]

theorem ff_fixed_phase_nondegenerate_contrast (p : N) (k : TreeN) (L : List (J k))
    (hL : NodupL L) (hp : TreeN.PathLT (Word.depth L) (r248Arity k))
    {i j : J k} (hi : InL i L) (hj : InL j L) (hij : i ≠ j) :
    ∃ f : J k → QStar, ∃ b : F,
        sumL L f = 𝟘 ∧ 𝟘 < b ∧
        b*b = c107SiblingLambda k L true + -(c107SiblingLambda k L true*c107SiblingLambda k L true) ∧
        (b*b)*B p (V p k L f) (V p k L f) ≠ 𝟘 := by
    obtain ⟨f,hf,hv⟩ := c99_proper_contrast_witness p k L hL hp hi hj hij
    obtain ⟨b,hb,hs⟩ := ff_fixed_phase_contrast_root k
    refine ⟨f,b,hf,hb,hs L,?_⟩
    intro hz
    have hbb : b*b ≠ 𝟘 := by
        have hpos := TreeR.mul_pos hb hb
        intro h
        rw [h] at hpos
        exact TreeR.lt_irrefl _ hpos
    have h := TreeR.eq_zero_of_mul_eq_zero_of_ne hbb hz
    rw [omegaHaarCompletion_pair_self] at h
    have hpin := (omegaHaarCompletion_energy_zero_iff p _).mp h
    apply hv
    apply omegaHaarNamedEnergyCompletion_pinned_injective p
    rw [hpin,omegaHaarCompletion_zero_pinned]

end LocalStar.Rootless
