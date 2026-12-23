import Trajectory

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open CNNA.PaperELimit CNNA.PaperEPrototype LocalStar.Rootless.PortBridge
namespace CNNA.PaperESync

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "M" => r173RotationMul
local notation "I" => r173RotationInv
local notation "N" => OmegaNode o
local notation "G" => ffDRPRecordGain apparatus u

theorem coordinates_ne (k : TreeN) :
    (z (s k)).1 ≠ 𝟘 ∧ (z (s k)).2 ≠ 𝟘 := by
  have hh := observable_lag k
  rw [orbit_add] at hh
  let a := z (s k)
  change (a.2*a.1+a.1*a.2)+(a.2*a.1+a.1*a.2) ≠ 𝟘 at hh
  change a.1 ≠ 𝟘 ∧ a.2 ≠ 𝟘
  constructor
  · intro h
    apply hh
    rw [h,zero_mul,mul_zero,zero_add,zero_add]
  · intro h
    apply hh
    rw [h,zero_mul,mul_zero,zero_add,zero_add]

theorem separated (i k : TreeN) :
    (z (i+i)).2 ≠ (z ((i+s k)+(i+s k))).2 := by
  let m := i+i+s k
  have hm : (z m).1 ≠ 𝟘 := by
    unfold m
    rw [TreeN.add_succ]
    exact (coordinates_ne _).1
  have hu : M (z m) (I (z (s k))) = z (i+i) := by
    unfold m
    rw [orbit_add (i+i),r173Rotation_mul_assoc,
      r173Rotation_mul_inv (z (s k)) (phase_unit apparatus.out (s k)),r173Rotation_mul_one]
  have hv : M (z m) (z (s k)) = z (i+s k+(i+s k)) := by
    have ht : m+s k = i+s k+(i+s k) := by
      unfold m
      rw [TreeN.add_assoc,TreeN.add_assoc i i,TreeN.add_assoc i (s k),
        TreeN.add_left_comm i (s k)]
    rw [← orbit_add,ht]
  intro h
  rw [← hu,← hv] at h
  let t := (z m).1*(z (s k)).2
  have he : -t = t := by
    change (z m).2*(z (s k)).1+(z m).1* -(z (s k)).2 =
      (z m).2*(z (s k)).1+(z m).1*(z (s k)).2 at h
    rw [mul_neg] at h
    exact add_left_cancel h
  apply TreeR.mul_ne_zero' hm (coordinates_ne k).2
  change t=𝟘
  have h2 : t+t=𝟘 := (congrArg (fun x => t+x) he.symm).trans (add_neg_cancel _)
  have hc := congrArg (fun x : F => x*c109Half) h2
  change (t+t)*c109Half = 𝟘*c109Half at hc
  rwa [right_distrib,← left_distrib,c109_half_double,mul_one,zero_mul] at hc

theorem sine_injective {i j : TreeN}
    (h : (z (i+i)).2 = (z (j+j)).2) : i=j := by
  have bad {a b : TreeN} (lt : TreeN.PathLT a b) :
      (z (a+a)).2 ≠ (z (b+b)).2 := by
    obtain ⟨k,hk⟩ := (TreeN.le_iff_exists_add (s a) b).1 (TreeN.succ_le_of_lt lt)
    rw [TreeN.succ_add,← TreeN.add_succ] at hk
    rw [hk]
    exact separated a k
  rcases TreeN.lt_or_eq_or_gt i j with l|e|g
  · exact False.elim (bad l h)
  · exact e
  · exact False.elim (bad g h.symm)

theorem weight_clock (a : Bool) (i j : TreeN) :
    deposit a (turn ideal i) = deposit a (turn ideal j) ↔ i=j := by
  refine ⟨fun h => ?_,fun e => e ▸ rfl⟩
  have e : deposit false (turn ideal i) = deposit false (turn ideal j) := by
    cases a
    · exact h
    · have hq := (sum_deposit ideal i).trans (sum_deposit ideal j).symm
      rw [h] at hq
      exact add_right_cancel hq
  rw [calibrated_deposit,calibrated_deposit] at e
  change eval (weight i) = eval (weight j) at e
  rw [weight_eval,weight_eval] at e
  have ha : (z i).1*(z i).2 = (z j).1*(z j).2 := add_left_cancel e
  apply sine_injective
  rw [orbit_add,orbit_add]
  change (z i).2*(z i).1+(z i).1*(z i).2 =
    (z j).2*(z j).1+(z j).1*(z j).2
  rw [mul_comm (z i).2,mul_comm (z j).2,ha]

theorem register_clock (p : N) (a : Bool) (i j m n : TreeN) :
    ffDRPRecordE p apparatus u (turn ideal i).1 (-(turn ideal i).2) m a =
      ffDRPRecordE p apparatus u (turn ideal j).1 (-(turn ideal j).2) n a ↔ i=j := by
  rw [hardware,hardware,← weight_clock a i j]
  exact ⟨fun h => TreeR.mul_left_cancel_of_apart
    (Or.inr (CNNA.Elastic.sum_pos site_gain.2 site_gain.2)) h, fun h => by rw [h]⟩

end CNNA.PaperESync
