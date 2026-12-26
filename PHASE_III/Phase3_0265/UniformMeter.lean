import Phase3_0265.SecondMoment
import Phase3_0265.SingleWorld

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.SixArm (Site)
open CNNA.LoadedContact
open CNNA.InfiniteBlocks (trim frozen preserved_prefix)
open CNNA.DurationBound (gap)
open CNNA.SecondMoment (moment eight eight_nonneg orbit_bound)
open CNNA.ContactTreeN (turn_unit)

namespace CNNA.UniformMeter

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "D" => r173RotationNorm
local notation "I" => (natR (K := QStar))
local notation "δ" => (eps : TreeN → QStar)
local infix:50 " ≤ₚ " => TreeN.PathLE
set_option maxHeartbeats 450000
set_option maxRecDepth 4096

variable (p : N) (c : Site) (b : TreeN) (x : V p)
local notation "O" => orbit p c b
local notation "Y" => trim p c
local notation "A" => meter p c

theorem unit_history (hu : r173RotationUnit (A x)) (n : TreeN) :
    r173RotationUnit (A (O x n)) := by
    induction n with
    | nil => exact hu
    | cons h n ih =>
        cases h
        change r173RotationUnit (A (O x (s n)))
        rw [history]
        exact r173Rotation_mul_unit _ _ (turn_unit _) ih

theorem quantitative (hp : pilot p c x = 𝟙) (hu : r173RotationUnit (A x))
    (M : F) (hM : ∀ j, moment p c x j ≤ M) (d n : TreeN) :
    I (s d) * D (gap (A (O x n)) (A (O (Y x d) n))) ≤ eight * M := by
    rcases TreeN.le_or_lt n (s d) with hn|hn
    · rw [preserved_prefix p c b x d n hn]
      simp only [gap,r173RotationNorm,add_neg_cancel,zero_add,mul_zero]
      have h := TreeR.mul_le_mul_of_nonneg_left eight_nonneg (hM o)
      change eight * 𝟘 ≤ eight * M at h
      rw [mul_zero] at h
      exact h
    · have hle := TreeN.le_of_lt hn
      rw [frozen p c b x d n hle]
      obtain ⟨j,rfl⟩ := TreeN.exists_of_le hle
      rw [TreeN.succ_add]
      exact TreeR.le_trans (orbit_bound p c b d x hp (unit_history p c b x hu (s d)) j)
          (TreeR.mul_le_mul_of_nonneg_left eight_nonneg (hM (d+j)))

theorem depth (M : F) (k q d : TreeN) (hq : eight * M ≤ I q)
    (hd : q * twoPow k ≤ₚ d) : eight * M ≤ I (s d) * ofQ (δ k) := by
    have hl := TreeN.le_trans hd (TreeN.le_succ d)
    have h := TOField.mul_le_mul_of_nonneg_right (eps_nonneg (K := QStar) k)
        (TOField.natCast_le hl)
    rw [natCast_mul,mul_assoc,natCast_twoPow_mul_eps,mul_one] at h
    have ht := TreeR.ofQ_le_ofQ h
    rw [ofQ_mul] at ht
    exact TreeR.le_trans hq ht

theorem explicit_bound (hp : pilot p c x = 𝟙) (hu : r173RotationUnit (A x))
    (M : F) (hM : ∀ j, moment p c x j ≤ M) (k q d n : TreeN)
    (hq : eight * M ≤ I q) (hd : q * twoPow k ≤ₚ d) :
    D (gap (A (O x n)) (A (O (Y x d) n))) ≤ ofQ (δ k) := by
    have hn : 𝟘 < I (s d) := TreeR.ofQ_lt_ofQ (TOField.natCast_pos (TreeN.zero_lt_succ d))
    have ht := TreeR.le_trans (quantitative p c b x hp hu M hM d n) (depth M k q d hq hd)
    exact TreeR.le_of_not_lt (fun hh => TreeR.not_lt_of_le ht
        (TreeR.mul_lt_mul_of_pos_left hn hh))

theorem uniform_stability (M : F) (k : TreeN) :
    ∃ m : TreeN, ∀ (p' : N) (c' : Site) (b' : TreeN) (x' : V p'),
        pilot p' c' x' = 𝟙 → r173RotationUnit (meter p' c' x') →
        (∀ j, moment p' c' x' j ≤ M) →
        ∀ d n : TreeN, m ≤ₚ d →
        D (gap (meter p' c' (orbit p' c' b' x' n))
            (meter p' c' (orbit p' c' b' (trim p' c' x' d) n))) ≤ ofQ (δ k) := by
    obtain ⟨q,hq⟩ := TreeR.archimedean (eight * M)
    exact ⟨q * twoPow k,fun p' c' b' x' hp hu hM d n hd =>
        explicit_bound p' c' b' x' hp hu M hM k q d n (TreeR.le_of_lt hq) hd⟩

theorem fixed_state (hp : pilot p c x = 𝟙) (hu : r173RotationUnit (A x))
    (M : F) (hM : ∀ j, moment p c x j ≤ M) (k : TreeN) :
    ∃ m : TreeN, ∀ d n : TreeN, m ≤ₚ d →
        D (gap (A (O x n)) (A (O (Y x d) n))) ≤ ofQ (δ k) := by
    obtain ⟨m,hm⟩ := uniform_stability M k
    exact ⟨m,hm p c b x hp hu hM⟩

theorem late_orbit (hp : pilot p c x = 𝟙) (hu : r173RotationUnit (A x))
    (M : F) (hM : ∀ j, moment p c x j ≤ M) (k : TreeN) :
    ∃ m : TreeN, ∀ d n : TreeN, m ≤ₚ d → s d ≤ₚ n →
        D (gap (A (O x n)) (A (O x (s d)))) ≤ ofQ (δ k) := by
    obtain ⟨m,hm⟩ := fixed_state p c b x hp hu M hM k
    refine ⟨m,?_⟩
    intro d n hd hn
    rw [← frozen p c b x d n hn]
    exact hm d n hd

end CNNA.UniformMeter
