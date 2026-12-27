import SelfAddress

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperETemporal LocalStar.Rootless.PortBridge

namespace CNNA.JointTransport

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "u" => TreeN.one
local notation "s" => TreeN.succ
local notation "four" => s (s TreeN.two)
local notation "g" => apparatus
local notation "c" => ffRecordSelfAmplitude g u
variable (p : OmegaNode o)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "D" => ffDRPRecordCoordinates p g
local notation "T" => ffDRPProtectedRound p g u
local notation "W" => ffDRPProtectedRounds p g u
local notation "A" => omegaHaarCompletion_add p
local notation "B" => omegaHaarCompletion_pair p
local notation "E" => omegaHaarCompletion_energy p
set_option maxHeartbeats 450000
set_option maxRecDepth 4096

open CNNA.ModeClock CNNA.RelativeClock
local notation "G" => ffDRPRecordGain g u
local notation "M" => r173RotationMul

def readingsAt (x : H) (i : TreeN) : F × F :=
    let w := strip p x i
    (total ahead w + -total behind w,total compareRate w)

theorem measured (k n i : TreeN) (b : Bool) (h : mark p (world p k n) b i) :
    readingsAt p (world p k n) i = (contrast p k n,clockRead p k n) := by
    have e := (locate p k n i b).mp h
    rw [e]
    have w := PacketTime.weights p g u rfl (TreeN.zero_le u) (lobe k) (otherLobe k) n
    change (total ahead (PacketTime.rows p g u (lobe k) (otherLobe k) n) +
        -total behind (PacketTime.rows p g u (lobe k) (otherLobe k) n),clockRead p k n) = _
    rw [w.1,w.2]
    rfl

theorem decoded (k n i : TreeN) (b : Bool) (h : mark p (world p k n) b i) :
    readingsAt p (world p k n) i = ((G+G)*(z (k+k)).2,-(G*(z (k+k)).1)) := by
    rw [measured p k n i b h,(clock_quadratures p k n).1,(clock_quadratures p k n).2]

theorem internal_lag (k t n m i j : TreeN) (b d : Bool) (q : F)
    (h : mark p (world p k n) b i) (r : mark p (world p (k+s t) m) d j) :
    (readingsAt p (world p (k+s t) m) j).1 =
      (z (s t+s t)).1 * (readingsAt p (world p k n) i).1 +
      ((z (s t+s t)).2 + (z (s t+s t)).2) * -q ↔ q = (readingsAt p (world p k n) i).2 := by
    rw [measured p k n i b h, measured p _ m j d r]
    exact two_time_recovery p k t n m q

private theorem no_period (k t : TreeN) : z ((k+s t)+(k+s t)) ≠ z (k+k) := by
    intro e
    have hi : k+s t+(k+s t) = k+k+(s t+s t) := by
        rw [TreeN.add_assoc,← TreeN.add_assoc (s t) k (s t),TreeN.add_comm (s t) k,
            TreeN.add_assoc k (s t) (s t),← TreeN.add_assoc]
    rw [hi,orbit_add (k+k),r173Rotation_mul_comm] at e
    have hu : r173RotationUnit (z (k+k)) := phase_unit apparatus.out _
    have hl := congrArg (fun x => M x (r173RotationInv (z (k+k)))) e
    rw [r173Rotation_mul_assoc,r173Rotation_mul_inv _ hu,r173Rotation_mul_one] at hl
    have hn := observable_lag t
    rw [hl] at hn
    exact hn (zero_add _)

theorem phase_injective (k l : TreeN) (e : z (k+k) = z (l+l)) : k = l := by
    have h (x y : TreeN) (t : TreeN.PathLT x y) : z (y+y) ≠ z (x+x) := by
        obtain ⟨m,hm⟩ := (TreeN.le_iff_exists_add _ _).1 (TreeN.succ_le_of_lt t)
        rw [TreeN.succ_add,← TreeN.add_succ] at hm
        rw [hm]
        exact no_period x m
    rcases TreeN.lt_or_eq_or_gt k l with t | t | t
    · exact False.elim (h _ _ t e.symm)
    · exact t
    · exact False.elim (h _ _ t e)

theorem identify_phase (k l n m i j : TreeN) (b d : Bool)
    (h : mark p (world p k n) b i) (r : mark p (world p l m) d j) :
    readingsAt p (world p k n) i = readingsAt p (world p l m) j ↔ k = l := by
    rw [decoded p k n i b h,decoded p l m j d r]
    constructor
    · intro he
      have hn : G ≠ 𝟘 := by
        intro hg
        have hp : (𝟘 : F) < G := site_gain.2
        rw [hg] at hp
        exact TreeR.lt_irrefl _ hp
      have hy : (G+G)*(z (k+k)).2 = (G+G)*(z (l+l)).2 := congrArg Prod.fst he
      have hx : -(G*(z (k+k)).1) = -(G*(z (l+l)).1) := congrArg Prod.snd he
      have hr := congrArg Neg.neg hx
      rw [neg_neg,neg_neg] at hr
      have hd : G+G ≠ 𝟘 := by
        intro e
        have hh := congrArg (fun x : F => x*c109Half) e
        rw [right_distrib,← left_distrib,c109_half_double,mul_one,zero_mul] at hh
        exact hn hh
      exact phase_injective _ _ (Prod.ext (TreeR.mul_left_cancel_of_ne hn hr)
        (TreeR.mul_left_cancel_of_ne hd hy))
    · intro e
      rw [e]

theorem identify_both (k l n m i j : TreeN) (b d : Bool)
    (h : mark p (world p k n) b i) (r : mark p (world p l m) d j) :
    (i = j ∧ readingsAt p (world p k n) i = readingsAt p (world p l m) j) ↔
      (n = m ∧ k = l) := by
    rw [identify_phase p k l n m i j b d h r,(locate p k n i b).mp h,(locate p l m j d).mp r]

end CNNA.JointTransport
