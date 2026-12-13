import Rootless_Global.G254NoteTreeHarmonicRatio

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

def omegaNoteDecay (arity : TreeN) : TreeN → QStar
  | [] => 𝟙
  | _ :: depth => omegaNoteChildValue arity (omegaNoteDecay arity depth)

theorem omegaNoteDecay_zero (arity : TreeN) :
    omegaNoteDecay arity TreeN.zero = 𝟙 := rfl

theorem omegaNoteDecay_succ (arity depth : TreeN) :
    omegaNoteDecay arity (TreeN.succ depth) =
      omegaNoteChildValue arity (omegaNoteDecay arity depth) := rfl

theorem omegaNoteDecay_subdivision (arity depth : TreeN) :
    omegaNoteArity arity * omegaNoteDecay arity (TreeN.succ depth) =
      omegaNoteDecay arity depth := by
  rw [omegaNoteDecay_succ]
  exact omegaNoteSubdivide_conserves arity (omegaNoteDecay arity depth)

theorem omegaNoteDecay_interior (arity depth : TreeN) :
    (omegaNoteArity arity + 𝟙) * omegaNoteDecay arity (TreeN.succ depth) =
      omegaNoteDecay arity depth +
        omegaNoteArity arity *
          omegaNoteDecay arity (TreeN.succ (TreeN.succ depth)) := by
  rw [omegaNoteDecay_succ arity (TreeN.succ depth)]
  rw [← omegaNoteDecay_subdivision arity depth]
  exact omegaNoteInterior_harmonic arity (omegaNoteDecay arity (TreeN.succ depth))

theorem omegaNoteDecay_ne_zero (arity depth : TreeN) :
    omegaNoteDecay arity depth ≠ 𝟘 := by
  induction depth with
  | nil =>
    change (𝟙 : QStar) ≠ 𝟘
    exact fun h => TField.zero_ne_one h.symm
  | cons c depth ih =>
    change inv (omegaNoteArity arity) * omegaNoteDecay arity depth ≠ 𝟘
    exact mul_ne_zero' (inv_ne_zero (omegaNoteArity_ne_zero arity)) ih

theorem omegaNoteAffineInterior_harmonic
    (arity : TreeN) (u a q : QStar) :
    (omegaNoteArity arity + 𝟙) * (a + q * u) =
      (a + q * (omegaNoteArity arity * u)) +
        omegaNoteArity arity * (a + q * omegaNoteChildValue arity u) := by
  have hc : (omegaNoteArity arity + 𝟙) * a =
      a + omegaNoteArity arity * a := by
    rw [right_distrib, one_mul, add_comm]
  have hs : (omegaNoteArity arity + 𝟙) * (q * u) =
      q * (omegaNoteArity arity * u) +
        omegaNoteArity arity * (q * omegaNoteChildValue arity u) := by
    calc
      (omegaNoteArity arity + 𝟙) * (q * u) =
          q * ((omegaNoteArity arity + 𝟙) * u) := by
            rw [← mul_assoc, mul_comm (omegaNoteArity arity + 𝟙) q, mul_assoc]
      _ = q * (omegaNoteArity arity * u +
          omegaNoteArity arity * omegaNoteChildValue arity u) := by
            rw [omegaNoteInterior_harmonic]
      _ = q * (omegaNoteArity arity * u) +
          omegaNoteArity arity * (q * omegaNoteChildValue arity u) := by
            have hh : q * (omegaNoteArity arity * omegaNoteChildValue arity u) =
                omegaNoteArity arity * (q * omegaNoteChildValue arity u) := by
              rw [← mul_assoc, mul_comm q (omegaNoteArity arity), mul_assoc]
            rw [left_distrib, hh]
  rw [left_distrib, hc, hs, left_distrib, add_add_add_comm]

def omegaNoteSectorProfile (arity depth : TreeN) (amplitude : QStar) : QStar :=
  amplitude * (𝟙 + -omegaNoteDecay arity depth)

theorem omegaNoteSectorProfile_zero (arity : TreeN) (amplitude : QStar) :
    omegaNoteSectorProfile arity TreeN.zero amplitude = 𝟘 := by
  unfold omegaNoteSectorProfile
  rw [omegaNoteDecay_zero, add_neg_cancel, mul_zero]

theorem omegaNoteSectorProfile_interior
    (arity depth : TreeN) (amplitude : QStar) :
    (omegaNoteArity arity + 𝟙) *
        omegaNoteSectorProfile arity (TreeN.succ depth) amplitude =
      omegaNoteSectorProfile arity depth amplitude +
        omegaNoteArity arity * omegaNoteSectorProfile arity
          (TreeN.succ (TreeN.succ depth)) amplitude := by
  have hp (d : TreeN) : omegaNoteSectorProfile arity d amplitude =
      amplitude + (-amplitude) * omegaNoteDecay arity d := by
    unfold omegaNoteSectorProfile
    rw [left_distrib, mul_one, mul_neg, neg_mul]
  rw [hp (TreeN.succ depth), hp depth, hp (TreeN.succ (TreeN.succ depth))]
  rw [omegaNoteDecay_succ arity (TreeN.succ depth)]
  rw [← omegaNoteDecay_subdivision arity depth]
  exact omegaNoteAffineInterior_harmonic arity
    (omegaNoteDecay arity (TreeN.succ depth)) amplitude (-amplitude)

theorem omegaNoteSectorProfile_balanced
    (arity depth : TreeN) (cs : List TreeN) (amplitude : TreeN → QStar)
    (h : sumL cs amplitude = 𝟘) :
    sumL cs (fun c => omegaNoteSectorProfile arity depth (amplitude c)) = 𝟘 := by
  have he : sumL cs (fun c => omegaNoteSectorProfile arity depth (amplitude c)) =
      (𝟙 + -omegaNoteDecay arity depth) * sumL cs amplitude := by
    rw [← sumL_mul_left]
    apply sumL_congr
    intro c _
    unfold omegaNoteSectorProfile
    exact mul_comm _ _
  rw [he, h, mul_zero]

theorem omegaNoteSectorProfile_balanced_drops
    (arity depth : TreeN) (cs : List TreeN) (amplitude : TreeN → QStar)
    (h : sumL cs amplitude = 𝟘) :
    sumL cs (fun c => omegaNoteSectorProfile arity depth (amplitude c) +
      -omegaNoteSectorProfile arity (TreeN.succ depth) (amplitude c)) = 𝟘 := by
  rw [sumL_sub, omegaNoteSectorProfile_balanced arity depth cs amplitude h,
    omegaNoteSectorProfile_balanced arity (TreeN.succ depth) cs amplitude h,
    neg_zero, add_zero]

end Rootless
end LocalStar
