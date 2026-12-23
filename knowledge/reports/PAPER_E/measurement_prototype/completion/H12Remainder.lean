import H12Train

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

open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant

def margin (i : Bool) (k : TreeN) := eval (book i false k).2

theorem margin_pos (i : Bool) (k : TreeN) : 𝟘 < margin i k :=
    (contact_interior apparatus.out i false k).1

theorem margin_eq (i : Bool) (k : TreeN) :
    acc i ideal (s k) = num (book i false k).1 + margin i k := by
    change crossing ideal i false k = _
    rw [crossing_input]
    exact (CNNA.PaperELimit.ledger i false k).symm

theorem margin_deadline {κ : F} (hκ : 𝟙 < κ) (i : Bool) (k t : TreeN) :
    ∃ d : TreeN, D*num t < amplifier κ d * margin i k := by
    have hs : (𝟘:F) < κ + -𝟙 := by
        have h := TreeR.add_lt_add_right (-𝟙) hκ
        rwa [add_neg_cancel] at h
    have hp := margin_pos i k
    have h₀ := TreeR.mul_pos hs hp
    obtain ⟨di,hi⟩ := TreeR.exists_inv_of_apart (Or.inr h₀ : RApart _ 𝟘)
    obtain ⟨d,hd⟩ := TreeR.archimedean (di*(D*num t))
    have ht := TreeR.mul_lt_mul_of_pos_left h₀ hd
    rw [← mul_assoc,hi,one_mul,mul_comm ((κ + -𝟙)*margin i k),← mul_assoc] at ht
    have h₁ := TreeR.add_le_add_right (num d * (κ + -𝟙)) (TreeR.le_of_lt TreeR.zero_lt_one)
    rw [zero_add] at h₁
    have h₂ := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hp)
        (TreeR.le_trans h₁ (bernoulli hκ d))
    rw [mul_comm (margin i k),mul_comm (margin i k)] at h₂
    exact ⟨d,TreeR.lt_of_lt_of_le ht h₂⟩

private theorem floor_pickup {m b t : TreeN} {A ℓ M : F}
    (hA : 𝟘 < A) (ha : D*num t < A*ℓ) (hb : num b + ℓ ≤ M+𝟙)
    (hc : A*M ≤ A*num m + D*num t) : L b m := by
    rcases TreeN.le_or_lt b m with h|h
    · exact h
    have hu : num (s m) ≤ num b := (TreeR.natR_le_iff _ _).1 (TreeN.succ_le_of_lt h)
    rw [← TreeN.add_one,TreeR.natR_add,TreeR.natR_one] at hu
    have hv := TreeR.add_le_add_right ℓ hu
    rw [add_right_comm] at hv
    have hw := TreeR.add_le_add_right (-𝟙) (TreeR.le_trans hv hb)
    rw [add_assoc,add_neg_cancel,add_zero,add_assoc,add_neg_cancel,add_zero] at hw
    have hh := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hA) hw
    rw [left_distrib] at hh
    have he := TreeR.add_lt_add_right (A*num m) ha
    rw [add_comm,add_comm (A*ℓ)] at he
    exact False.elim (TreeR.not_lt_of_le (TreeR.le_trans hh hc) he)

variable {p : N} {c : Site} {W : H p → H p} {n a b : TreeN}
  {z : TreeZ} (g : FFLateralSite) {κ K : F}

theorem arm_pickup {i : Bool} (hc : Captures p c ideal n W z i a)
    (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P) (hκ : 𝟙 < κ)
    {k t d : TreeN} (hl : L (s k) n) (ha : L (tick (s k)+a) t)
    (hd : D*num t < amplifier κ d * margin i k) (j r : TreeN) :
    let v := after p c g W κ K ideal n z (t+s d+j) r
    ∃ m : TreeN, FullSlots p g (v.used i) m ∧ L (book i false k).1 m := by
    have hp := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt (margin_pos i k)) (later hκ d j)
    rw [mul_comm (margin i k),mul_comm (margin i k)] at hp
    obtain ⟨m,hm,hu⟩ := tape_slots p g hκ P K (drive p c W (launchAt p c ideal n z) i) t (d+j)
    have h₀ := arm_floor g κ hc (TreeR.le_of_lt ceiling_lt) hk hg hl ha
    rw [margin_eq] at h₀
    rw [TreeN.add_assoc,TreeN.succ_add]
    unfold after
    rw [realized]
    exact ⟨m,hm,floor_pickup (amplifier_pos hκ _) (TreeR.lt_of_lt_of_le hd hp) h₀ hu⟩

theorem sustained (hA : Captures p c ideal n W z false a) (hB : Captures p c ideal n W z true b)
    (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P) (hκ : 𝟙 < κ)
    {k t : TreeN} (hl : L (s k) n) (ha : L (tick (s k)+a) t) (hb : L (tick (s k)+b) t) :
    ∃ d : TreeN, ∀ j r : TreeN,
        let v := after p c g W κ K ideal n z (t+s d+j) r
        ∃ m l : TreeN, FullSlots p g (v.used false) m ∧ FullSlots p g (v.used true) l ∧
          L (book false false k).1 m ∧ L (book true false k).1 l ∧ L k (m+l) := by
    obtain ⟨d₀,h₀⟩ := margin_deadline hκ false k t
    obtain ⟨d₁,h₁⟩ := margin_deadline hκ true k t
    refine ⟨d₀+d₁,fun j r => ?_⟩
    have huv (i : Bool) (d f : TreeN) (h : D*num t < amplifier κ d * margin i k) :
        D*num t < amplifier κ (d+f) * margin i k := by
        have hq := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt (margin_pos i k)) (later hκ d f)
        rw [mul_comm (margin i k),mul_comm (margin i k)] at hq
        exact TreeR.lt_of_lt_of_le h hq
    have h₂ := huv false d₀ d₁ h₀
    have h₃ := huv true d₁ d₀ h₁
    rw [TreeN.add_comm d₁] at h₃
    obtain ⟨m,hm,hm'⟩ := arm_pickup g hA hk hg hκ hl ha h₂ j r
    obtain ⟨l,hl',hl''⟩ := arm_pickup g hB hk hg hκ hl hb h₃ j r
    refine ⟨m,l,hm,hl',hm',hl'',?_⟩
    have hsum : (book false false k).1 + (book true false k).1 = k :=
        total_after_zero apparatus.out k
    have h := TreeN.le_trans (TreeN.add_le_add_right (book true false k).1 hm')
        (TreeN.add_le_add_left m hl'')
    rwa [hsum] at h

end CNNA.PaperECompletion
