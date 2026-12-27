import Phase3_0267.ElasticPort

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeBinary CNNA.PaperETemporal LocalStar.Rootless.PortBridge
namespace CNNA.PaperELimit

local notation "F" => TreeR QStar
local notation "s" => TreeN.succ
local notation "M" => r173RotationMul
local notation "I" => r173RotationInv

private theorem sine_nonzero (k : TreeN) : (z (s k)).2 ≠ 𝟘 := by
  intro h
  apply observable_lag k
  rw [orbit_add]
  change ((z (s k)).2*(z (s k)).1+(z (s k)).1*(z (s k)).2) +
    ((z (s k)).2*(z (s k)).1+(z (s k)).1*(z (s k)).2) = 𝟘
  rw [h,zero_mul,mul_zero,zero_add,zero_add]

private theorem separated (i k : TreeN) : v i ≠ v (i + s k) := by
  let m := i + s i + s k
  have hm : (z m).2 ≠ 𝟘 := by
    unfold m
    rw [TreeN.add_succ]
    exact sine_nonzero _
  have hu : M (z m) (I (z (s k))) = z (i + s i) := by
    unfold m
    rw [orbit_add (i + s i),r173Rotation_mul_assoc,
      r173Rotation_mul_inv (z (s k)) (phase_unit apparatus.out (s k)),r173Rotation_mul_one]
  have hv : M (z m) (z (s k)) = z (i + s k + s (i + s k)) := by
    have ht : m + s k = i + s k + s (i + s k) := by
      unfold m
      rw [← TreeN.succ_add i (s k),TreeN.add_assoc,TreeN.add_assoc,TreeN.add_assoc,
        TreeN.add_left_comm (s i)]
    rw [← orbit_add,ht]
  intro h
  unfold v at h
  rw [← orbit_add,← orbit_add,← hu,← hv] at h
  let t := (z m).2 * (z (s k)).2
  have he : t = -t := by
    change (z m).1*(z (s k)).1 + -((z m).2* -(z (s k)).2) =
      (z m).1*(z (s k)).1 + -((z m).2*(z (s k)).2) at h
    rw [mul_neg,neg_neg] at h
    exact add_left_cancel h
  have hp : (𝟙 : F)+𝟙 ≠ 𝟘 := by
    intro hz
    have hh := CNNA.Elastic.sum_pos (TreeR.zero_lt_one (K := QStar)) TreeR.zero_lt_one
    rw [hz] at hh
    exact TreeR.lt_irrefl _ hh
  apply TreeR.mul_ne_zero' hp (TreeR.mul_ne_zero' hm (sine_nonzero k))
  change (𝟙+𝟙)*t = 𝟘
  rw [right_distrib,one_mul]
  exact (congrArg (fun u : F => t + u) he).trans (add_neg_cancel _)

private theorem ordered {i j : TreeN} (h : TreeN.PathLT i j) : v i ≠ v j := by
  obtain ⟨k,hk⟩ := (TreeN.le_iff_exists_add (s i) j).1 (TreeN.succ_le_of_lt h)
  rw [TreeN.succ_add,← TreeN.add_succ] at hk
  rw [hk]
  exact separated i k

theorem v_injective (i j : TreeN) (h : v i = v j) : i = j := by
  rcases TreeN.lt_or_eq_or_gt i j with hl|he|hg
  · exact False.elim (ordered hl h)
  · exact he
  · exact False.elim (ordered hg h.symm)

end CNNA.PaperELimit
