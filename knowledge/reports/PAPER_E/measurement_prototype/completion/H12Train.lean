import H12Floor

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEWindow CNNA.PaperERegeneration CNNA.PaperEActivation
open CNNA.PaperETemporal LocalStar.Rootless.PortBridge CNNA.PaperEPrototype
open CNNA.PaperETrain CNNA.PaperEFront CNNA.SixArm CNNA.TreeCellCoordinates CNNA.OmegaCellTreeN
open CNNA.PaperFNativeSampling CNNA.DotDetectorPairTap CNNA.PaperESpace CNNA.PaperECapture
open CNNA.PaperFOutletLimit CNNA.PaperELimit CNNA.PaperETracking
namespace CNNA.PaperECompletion

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "C" => r173RotationCoord
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => CNNA.PaperEActivation.price
local notation "L" => TreeN.PathLE
local notation "num" => (TreeR.natR : TreeN → F)
local notation "D" => (𝟙+𝟙:F)

local notation "ideal" => CNNA.PaperEPrototype.ideal
local notation "U" => r173RotationOne
local notation "Z" => TreeZ.ofN
local notation "u" => TreeN.one

private theorem to_integer {k t m n : TreeN} {A : F}
    (hp : 𝟘 < A) (ha : D*(num t+num t) < A)
    (h : A*num k ≤ A*((num m + num n)+D) + D*(num t+num t)) :
    L k ((m+n)+(u+u)) := by
    rcases TreeN.le_or_lt k ((m+n)+(u+u)) with hl|hl
    · exact hl
    have hu : num (s ((m+n)+(u+u))) ≤ num k := (TreeR.natR_le_iff _ _).1 (TreeN.succ_le_of_lt hl)
    have ht := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hp) hu
    rw [← TreeN.add_one,TreeR.natR_add,TreeR.natR_add,TreeR.natR_add,TreeR.natR_add,
        TreeR.natR_one,left_distrib,mul_one] at ht
    have hb := TreeR.add_lt_add_right (A*((num m+num n)+D)) ha
    rw [add_comm (D*(num t+num t)),add_comm A (A*_)] at hb
    exact False.elim (TreeR.not_lt_of_le (TreeR.le_trans ht h) hb)

theorem later {κ : F} (hκ : 𝟙 < κ) (d j : TreeN) :
    amplifier κ d ≤ amplifier κ (d+j) := by
    induction j with
    | nil =>
        change amplifier κ d ≤ amplifier κ (d+o)
        rw [TreeN.add_zero]
        exact TreeR.le_refl _
    | cons h j ih =>
        cases h
        have uu := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt (amplifier_pos hκ (d+j)))
            (TreeR.le_of_lt hκ)
        rw [mul_one,mul_comm] at uu
        change amplifier κ d ≤ amplifier κ (d+s j)
        rw [TreeN.add_succ]
        exact TreeR.le_trans ih uu

def after (p : N) (c : Site) (g : FFLateralSite) (W : H p → H p)
    (κ K : F) (q : C) (n : TreeN) (z : TreeZ) (l r : TreeN) :=
    travel (machine p c g W κ K) (start p g (launchAt p c q n z) (l+r)) l

variable {p : N} {c : Site} {W T R : H p → H p} {q : C} {n a b : TreeN}
  {z : TreeZ} (g : FFLateralSite) {κ K : F}

theorem weighted (hA : Captures p c q n W z false a) (hB : Captures p c q n W z true b)
    (hq : ceiling q ≤ P) (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P) (hκ : 𝟙 < κ)
    {k t : TreeN} (hl : L k n) (ha : L (tick k+a) t) (hb : L (tick k+b) t)
    (d r : TreeN) :
    let v := after p c g W κ K q n z (t+s d) r
    ∃ m l : TreeN, FullSlots p g (v.used false) m ∧ FullSlots p g (v.used true) l ∧
        amplifier κ d * (num k * capacity q) ≤
          amplifier κ d * ((num m + num l) + D) + D*(num t+num t) := by
    let Y := drive p c W (launchAt p c q n z)
    obtain ⟨m,hm,hu⟩ := tape_slots p g hκ P K (Y false) t d
    obtain ⟨l,hl',hw⟩ := tape_slots p g hκ P K (Y true) t d
    have h₀ := TreeR.add_le_add hu hw
    rw [← left_distrib,add_add_add_comm,← left_distrib,← left_distrib] at h₀
    have h₁ := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt (amplifier_pos hκ d))
        (pair_floor g κ hA hB hq hk hg hl ha hb)
    rw [left_distrib] at h₁
    have h₂ := TreeR.add_le_add_right (amplifier κ d * D) h₀
    rw [add_right_comm (amplifier κ d * (num m+num l)),← left_distrib _ (num m+num l)] at h₂
    unfold after
    rw [realized]
    exact ⟨m,l,hm,hl',TreeR.le_trans h₁ h₂⟩

def Delivered (p : N) (g : FFLateralSite) (v : Bench p) (k : TreeN) :=
    ∃ m l : TreeN, FullSlots p g (v.used false) m ∧ FullSlots p g (v.used true) l ∧
      L k ((m+l)+(u+u))

theorem prefix_count (hA : Captures p c ideal n W z false a) (hB : Captures p c ideal n W z true b)
    (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P) (hκ : 𝟙 < κ)
    {k t d : TreeN} (hl : L k n) (ha : L (tick k+a) t) (hb : L (tick k+b) t)
    (hd : D*(num t+num t) < amplifier κ d) (j r : TreeN) :
    Delivered p g (after p c g W κ K ideal n z (t+s d+j) r) k := by
    obtain ⟨m,l,hm,hl',hu⟩ :=
        weighted g hA hB (TreeR.le_of_lt ceiling_lt) hk hg hκ hl ha hb (d+j) r
    rw [ideal_unit,mul_one] at hu
    rw [TreeN.add_assoc,TreeN.succ_add]
    exact ⟨m,l,hm,hl',to_integer (amplifier_pos hκ _) (TreeR.lt_of_lt_of_le hd (later hκ d j)) hu⟩

def Counts (p : N) (c : Site) (g : FFLateralSite) (W : H p → H p)
    (κ K : F) (n : TreeN) (z : TreeZ) (a b : TreeN) : Prop :=
    ∀ k t d : TreeN, L k n → L (tick k+a) t → L (tick k+b) t →
      D*(num t+num t) < amplifier κ d → ∀ j r : TreeN,
      Delivered p g (after p c g W κ K ideal n z (t+s d+j) r) k

theorem both (hh : Native p c U U T R) (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P)
    (hκ : 𝟙 < κ) (n m e : TreeN) :
    let r := m+e
    let V := recordStep p c T (Z r) (-Z r)
    Counts p c g V κ K n 𝟘 r r ∧ Counts p c g V κ K n (-Z e) m (r+e) := by
    obtain ⟨ha,hb,hc,hd⟩ := capture_switch hh ideal n m e
    exact ⟨fun _ _ _ => prefix_count g ha hb hk hg hκ,fun _ _ _ => prefix_count g hc hd hk hg hκ⟩

end CNNA.PaperECompletion
