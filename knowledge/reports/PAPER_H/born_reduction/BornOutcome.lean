import BornBounds
import OneHistory

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeSampling CNNA.FiniteGain CNNA.EnclosingCut
open CNNA.BornSparse CNNA.BornQuantile CNNA.BornBounds
namespace CNNA.BornOutcome

local notation "F" => TreeR QStar
local notation "A" => TreeN → TreeR QStar
local notation "Q" => QStar
local notation "J" => (TreeR.ofQ : Q → F)
local notation "C" => r173RotationCoord
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "I" => OmegaHaarAnchorIndex
local notation "H" => (J ffDRPResidueHalf)
local notation "E" => (fun k => (ofQ (eps k) : F))
local infix:50 " ≤ₚ " => TreeN.PathLE
local infix:50 " <ₚ " => TreeN.PathLT

def profile (b n : TreeN) : Q := 𝟙 + -cl104PowQ (cl104AQ b * cl104AQ b) n
def penalty (b : TreeN) : F := gain b (s o) * H
def calendar (b k : TreeN) : A := rounds k (profile b)

theorem profile_eq (b n : TreeN) : J (profile b n) = gain b n := by
    rw [profile,ofQ_add,ofQ_one,ofQ_neg,cl104_powQ_ofQ,gain,native_outlet_survival_value]

theorem whole (b : TreeN) : (fun n => J (profile b n)) = gain b := funext (profile_eq b)

theorem gain_le (b n : TreeN) : gain b n ≤ 𝟙 := by
    have hh := TreeR.add_le_add_left (gain b n) (OmegaTerminalDecision.reserve_nonnegative b n)
    rw [add_zero,gain,OmegaTerminalDecision.reserve,add_assoc,neg_add_cancel,add_zero] at hh
    exact hh

theorem prefix_rounding (b k : TreeN) (hk : o <ₚ k) :
        Sparse (calendar b k) k ∧ Within (gain b) (calendar b k) (radius k) ∧
        ∀ n, calendar b k n ≤ calendar b k (s n) := by
    have hz : profile b o = 𝟘 := ofQ_injective ((profile_eq b o).trans (gain_zero b))
    have hn (n : TreeN) : 𝟘 ≤ profile b n := by
        apply TreeR.le_of_ofQ_le
        rw [profile_eq,ofQ_zero]
        exact gain_nonneg b n
    have hl (n : TreeN) : profile b n ≤ 𝟙 := by
        apply TreeR.le_of_ofQ_le
        rw [profile_eq,ofQ_one]
        exact gain_le b n
    have hm (n : TreeN) : profile b n ≤ profile b (s n) := by
        apply TreeR.le_of_ofQ_le
        rw [profile_eq,profile_eq]
        exact FixedOmega.gain_mono b (TreeN.le_succ n)
    have ht : ConvergesTo (fun n => J (profile b n)) 𝟙 := by
        rw [whole]
        exact OneHistory.total_limit b
    have h := BornQuantile.upper k hk (profile b) hz hn hl hm ht
    rw [whole] at h
    exact h

theorem first (b : TreeN) :
        gain b (s o) = cl104Beta b * cl104Beta b := by
    rw [gain_next,gain_zero,mul_zero,zero_add]

theorem peak (b : TreeN) : Tail (gain b) o (gain b (s o)) := by
    intro n _
    have hh := mul_right (gain_nonneg b n) (TreeR.le_of_lt (native_outlet_survival_interval b).2)
    rw [one_mul] at hh
    rw [first,gain_next]
    exact TreeR.add_le_add_right _ hh

theorem twice (b : TreeN) : penalty b + penalty b = gain b (s o) := by
    rw [penalty,← left_distrib,← ofQ_add,half_sum,ofQ_one,mul_one]

theorem penalty_zero : ConvergesTo penalty 𝟘 := FixedOmega.uniform_gain (s o) H

theorem before_limit (k b : TreeN) (hk : o <ₚ k) (q : A) (d : F)
        (hs : Sparse q k) (hd : 𝟘 ≤ d) (h : Within (gain b) q d) :
        radius k ≤ d + penalty b :=
    lower_full hk h (peak b) hs hd (gain_nonneg b _) (by rw [twice]; exact TreeR.le_refl _)

theorem single (b : TreeN) (q : A) (d : F) (hs : Sparse q TreeN.one)
        (hd : 𝟘 ≤ d) (h : Within (gain b) q d) :
        H ≤ d + cl104Beta b * cl104Beta b * H := by
    have hh := before_limit TreeN.one b (TreeN.zero_lt_succ _) q d hs hd h
    rw [radius_one,penalty,first] at hh
    exact hh

theorem realization (p : N) (c : SixArm.Site) (v : C) (hv : r173RotationUnit v)
        (a : I) (ha : OmegaHaarAnchorLE (home c) a) (L b : TreeN) (u : C)
        (hu : r173RotationUnit u) : OneHistory.amount p c v a L b u = gain b :=
    funext (OneHistory.amount_eq p c v hv a ha L b u hu)

theorem finite (k b : TreeN) (hk : o <ₚ k) (p : N) (c : SixArm.Site)
        (v : C) (hv : r173RotationUnit v) (a : I) (ha : OmegaHaarAnchorLE (home c) a)
        (L : TreeN) (u : C) (hu : r173RotationUnit u) :
        let t := OneHistory.amount p c v a L b u
        (Sparse (calendar b k) k ∧ Within t (calendar b k) (radius k) ∧
            ∀ n, calendar b k n ≤ calendar b k (s n)) ∧
        ∀ q d, Sparse q k → 𝟘 ≤ d → Within t q d → radius k ≤ d + penalty b := by
    rw [realization p c v hv a ha L b u hu]
    exact ⟨prefix_rounding b k hk,before_limit k b hk⟩

theorem asymptotic (k : TreeN) (hk : o <ₚ k) (j : TreeN) :
        ∃ m : TreeN, ∀ b, m ≤ₚ b → ∀ (p : N) (c : SixArm.Site) (v : C), r173RotationUnit v →
        ∀ a, OmegaHaarAnchorLE (home c) a → ∀ (L : TreeN) (u : C), r173RotationUnit u →
        ∀ q d, Sparse q k → 𝟘 ≤ d →
        Within (OneHistory.amount p c v a L b u) q d → radius k ≤ d + E j := by
    obtain ⟨m,hm⟩ := penalty_zero j
    refine ⟨m,?_⟩
    intro b hb p c v hv a ha L u hu q d hs hd hw
    have h := (hm b hb).1
    rw [zero_add] at h
    exact TreeR.le_trans ((finite k b hk p c v hv a ha L u hu).2 q d hs hd hw)
        (TreeR.add_le_add_left d h)

end CNNA.BornOutcome
