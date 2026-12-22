import BornMixed

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.JointStep CNNA.SixArmBudget CNNA.SixArmDecision CNNA.FiniteGain
open CNNA.BornSparse CNNA.BornBounds
open CNNA.BornMixed
namespace CNNA.BornSequence

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "D" => r173RotationNorm
local notation "E" => (fun k => (ofQ (eps k) : F))
local infix:50 " ≤ₚ " => TreeN.PathLE
local notation "A" => TreeN → TreeR QStar

theorem normalized (p : N) (c : SixArm.Site) (x : V p) (b : TreeN) (u : C)
        (hu : r173RotationUnit u) (B : F) (hB : ConvergesTo (inputPrefix (SixArm.inlet p c x)) B)
        (α : F) (ha : 𝟘 ≤ α) (hT : α*(D (SixArm.bank p c x)+B) = 𝟙) :
        ConvergesTo (observed p c x b u α) 𝟙 ∧ observed p c x b u α o = 𝟘 ∧
        ∀ n, observed p c x b u α n ≤ observed p c x b u α (s n) := by
    obtain ⟨I,_,L,S,hI,hL,hS,_,ht,_⟩ := omega_complete_decision p c b u hu x
    have e := TreeR.limit_unique hI hB
    have h := TreeR.converges_mul (omegaRealConverges_constant α) (TreeR.converges_add hL hS)
    rw [ht.1,e,hT] at h
    refine ⟨h,?_⟩
    rw [observed_eq p c x b u hu]
    refine ⟨?_,fun n => TreeR.mul_le_mul_of_nonneg_left ha (TreeR.add_le_add
        (grow b u (SixArm.read p c x) plus plus_nonneg n)
        (grow b u (SixArm.read p c x) minus minus_nonneg n))⟩
    change α*(𝟘+𝟘) = 𝟘
    rw [zero_add,mul_zero]

theorem slack (k : TreeN) (a c t e : F) (he : 𝟘 ≤ e) (hc : c ≤ a+e)
        (ht : Admissible k a t) : Admissible k c (t+ -e) := by
    have h := TreeR.add_le_add_left t (TreeR.neg_le_neg he)
    rw [neg_zero,add_zero] at h
    have hh := TreeR.add_le_add_right (t+ -e) hc
    rw [add_add_add_comm a e,add_neg_cancel,add_zero] at hh
    exact ⟨TreeR.le_trans (TreeR.mul_le_mul_of_nonneg_left (cast_nn _)
        (TreeR.add_le_add h h)) ht.1,TreeR.le_trans (TreeR.add_le_add hh
            (TreeR.mul_le_mul_of_nonneg_left (cast_nn _) (TreeR.add_le_add h h))) ht.2⟩

theorem eventually {f g : A} {x y : F} (hf : ConvergesTo f x) (hg : ConvergesTo g y)
        (h : x < y) : ∃ m : TreeN, ∀ b, m ≤ₚ b → f b ≤ g b := by
    have h0 := TreeR.add_lt_add_right (-x) h
    rw [add_neg_cancel] at h0
    obtain ⟨m,hm⟩ := OmegaTerminalDecision.eventual_positive h0
        (TreeR.converges_add hg (TreeR.converges_neg hf))
    exact ⟨m,fun b hb => (TreeR.nonneg_iff _).1 (TreeR.le_of_lt (hm b hb))⟩

theorem ratio_upper {B T : A} {v r a e : F} (hB : ConvergesTo B v) (hT : ConvergesTo T r)
        (hr : 𝟘 < r) (ha : a*r = v) (he : 𝟘 < e) :
        ∃ m : TreeN, ∀ b, m ≤ₚ b → ∀ α, 𝟘 ≤ α → α*T b = 𝟙 → α*B b ≤ a+e := by
    have h := TreeR.add_lt_add_right v (TreeR.mul_pos he hr)
    rw [zero_add,add_comm,← ha,← right_distrib] at h
    rw [ha] at h
    obtain ⟨m,hm⟩ := eventually hB (TreeR.converges_mul (omegaRealConverges_constant (a+e)) hT) h
    refine ⟨m,?_⟩
    intro b hb α hα hi
    have hk := TreeR.mul_le_mul_of_nonneg_left hα (hm b hb)
    change α*B b ≤ α*((a+e)*T b) at hk
    rw [← mul_assoc,mul_comm α (a+e),mul_assoc,hi,mul_one] at hk
    exact hk

theorem liminf (p : N) (x : V p) (c : TreeN → SixArm.Site) (B : A)
        (hI : ∀ b, ConvergesTo (inputPrefix (SixArm.inlet p (c b) x)) (B b))
        (w v : F) (hw : ConvergesTo (fun b => D (SixArm.bank p (c b) x)) w)
        (hv : ConvergesTo B v) (hr : 𝟘 < w+v) :
        ∃ a : F, a*(w+v) = v ∧
        ∀ j : TreeN, ∃ M : TreeN, ∀ b, M ≤ₚ b →
        ∃ α : F, 𝟘 ≤ α ∧ α*(D (SixArm.bank p (c b) x)+B b) = 𝟙 ∧
        ∀ u, r173RotationUnit u →
        let f := observed p (c b) x b u α
        ConvergesTo f 𝟙 ∧ f o = 𝟘 ∧ (∀ n, f n ≤ f (s n)) ∧
        ∀ k q d, Sparse q (s k) → 𝟘 ≤ d → Within f q d →
        ∀ t, Admissible k a t → t ≤ d + E j := by
    let T := fun b => D (SixArm.bank p (c b) x)+B b
    have hc : ConvergesTo T (w+v) := TreeR.converges_add hw hv
    obtain ⟨z,hz⟩ := TreeR.exists_inv_of_apart (Or.inr hr)
    have hz' : z*(w+v) = 𝟙 := (mul_comm _ _).trans hz
    let a := v*z
    have ha : a*(w+v) = v := by rw [show a = v*z from rfl,mul_assoc,hz',mul_one]
    refine ⟨a,ha,?_⟩
    intro j
    have hp : 𝟘 < E (s j) := by
        rw [← ofQ_zero]
        exact ofQ_lt_ofQ (eps_pos _)
    obtain ⟨m,hm⟩ := ratio_upper (omegaRealConverges_constant 𝟙) hc hr hz' hp
    obtain ⟨n,hn⟩ := ratio_upper hv hc hr ha hp
    obtain ⟨l,hl⟩ := OmegaTerminalDecision.eventual_positive hr hc
    obtain ⟨r,hu⟩ := uniform p x (z+E (s j)) (s j)
    refine ⟨TreeN.maxN (TreeN.maxN m n) (TreeN.maxN l r),?_⟩
    intro b hb
    have h0 := TreeN.le_trans (TreeN.le_maxN_left _ _) hb
    have h1 := TreeN.le_trans (TreeN.le_maxN_right _ _) hb
    have h2 := hl b (TreeN.le_trans (TreeN.le_maxN_left _ _) h1)
    obtain ⟨α,hα⟩ := TreeR.exists_inv_of_apart (Or.inr h2)
    have hi : α*T b = 𝟙 := (mul_comm _ _).trans hα
    have hn0 := TreeR.le_of_lt (c109_pos_of_mul_pos h2
        (by rw [hi]; exact TreeR.zero_lt_one : 𝟘 < α*T b))
    have hB := hm b (TreeN.le_trans (TreeN.le_maxN_left _ _) h0) α hn0 hi
    change α*𝟙 ≤ _ at hB
    rw [mul_one] at hB
    have hh := hn b (TreeN.le_trans (TreeN.le_maxN_right _ _) h0) α hn0 hi
    refine ⟨α,hn0,hi,?_⟩
    intro u hrot
    obtain ⟨hc0,hz0,hmon⟩ := normalized p (c b) x b u hrot (B b) (hI b) α hn0 hi
    refine ⟨hc0,hz0,hmon,?_⟩
    intro k q d hs hd he t ht
    have h := hu b (TreeN.le_trans (TreeN.le_maxN_right _ _) h1) (c b) u hrot
        (B b) (hI b) α hn0 hB hi k q d hs hd he _
        (slack k a _ t _ (TreeR.le_of_lt hp) hh ht)
    have h' := TreeR.add_le_add_right (E (s j)) h
    rw [add_assoc,neg_add_cancel,add_zero,add_assoc,ReducedScores.half] at h'
    exact h'

end CNNA.BornSequence
