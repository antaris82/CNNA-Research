import Rootless_Global.G684HaarPBFiniteOperator
import Rootless_Global.G690HaarSpectralCounting
import Rootless_Global.G602HaarActualPrefixKernel

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

open Energy PolyId

def r182RegionalKernel (q n : TreeN) : QStar :=
  inv (natCast q + 𝟙) * ((natCast q * natCast q) * (omegaWordLevelCount q n * omegaWordLevelCount q n))

theorem r182RegionalKernel_scaled_cert :
    polyCheck (PE.var TreeN.zero * ((PE.var TreeN.zero + -PE.one) * (PE.var TreeN.zero * (PE.var TreeN.one * PE.var TreeN.one) + PE.one)) +
      -(PE.var TreeN.zero * (PE.var TreeN.zero + -PE.one)))
      ((PE.var TreeN.zero + -PE.one) * ((PE.var TreeN.zero * PE.var TreeN.zero) * (PE.var TreeN.one * PE.var TreeN.one))) = true := by decide +kernel

theorem r182RegionalKernel_scaled (q n : TreeN) :
    natCast q * ((natCast q + 𝟙) * r164PrefixKernelMagnitude q n) + -(natCast q * (natCast q + -𝟙)) =
      (natCast q + -𝟙) * ((natCast q * natCast q) * (omegaWordLevelCount q n * omegaWordLevelCount q n)) := by
  rw [r164PrefixKernel_closed]
  exact polyCheck_sound (lookup [natCast q,omegaWordLevelCount q n]) r182RegionalKernel_scaled_cert

theorem r182RegionalKernel_affine (b n : TreeN) (hb : TreeN.PathLT TreeN.zero b) :
    let q := TreeN.succ b
    r182RegionalKernel q n = (natCast q * inv (natCast b)) * r164PrefixKernelMagnitude q n +
      -(natCast q * inv (natCast q + 𝟙)) := by
  dsimp only
  let q := TreeN.succ b
  let a : QStar := natCast q
  let d : QStar := natCast b
  let t : QStar := omegaWordLevelCount q n
  let J := r164PrefixKernelMagnitude q n
  have hd : d ≠ 𝟘 := ne_zero_of_pos (natCast_pos hb)
  have hp : a + 𝟙 ≠ 𝟘 := by
    have h : (𝟙 : QStar) + a = natCast (TreeN.succ q) := rfl
    rw [add_comm a 𝟙,h]
    exact natCast_succ_ne_zero q
  have hdiff : a + -𝟙 = d := r181Arity_difference b
  have h := r182RegionalKernel_scaled q n
  change a * ((a + 𝟙) * J) + -(a * (a + -𝟙)) = (a + -𝟙) * ((a*a)*(t*t)) at h
  rw [hdiff] at h
  change inv (a+𝟙)*((a*a)*(t*t)) = (a*inv d)*J + -(a*inv (a+𝟙))
  apply TField.mul_left_cancel' hp
  have h1 : (a+𝟙)*(inv (a+𝟙)*((a*a)*(t*t))) = (a*a)*(t*t) := by
    rw [← mul_assoc,TField.mul_inv_cancel' hp,one_mul]
  have h2 : (a+𝟙)*(a*inv (a+𝟙)) = a := by
    rw [mul_left_comm (a+𝟙) a,TField.mul_inv_cancel' hp,mul_one]
  rw [h1,left_distrib,mul_neg,h2]
  apply TField.mul_left_cancel' hd
  have h3 : d*((a+𝟙)*((a*inv d)*J)) = a*((a+𝟙)*J) := by
    calc
      _ = (a+𝟙)*(d*((a*inv d)*J)) := mul_left_comm _ _ _
      _ = (a+𝟙)*(a*J) := by rw [← mul_assoc d (a*inv d) J,mul_left_comm d a,TField.mul_inv_cancel' hd,mul_one]
      _ = _ := mul_left_comm _ _ _
  rw [left_distrib,h3,mul_neg,mul_comm d a]
  exact h.symm

theorem r182Regional_actual_density (b n : TreeN) (hb : TreeN.PathLT TreeN.zero b)
    (a c : Word (Child (TreeN.succ b))) (ha : Word.depth a = n) (hc : Word.depth c = n) (hne : a ≠ c) :
    r182RegionalKernel (TreeN.succ b) (r165CommonPrefixDepth a c) =
      (natCast (TreeN.succ b) * inv (natCast b)) *
        (-r165DensityMatrix (TreeN.succ b) (natCast_pos (TreeN.zero_lt_succ b)) n a c) +
      -(natCast (TreeN.succ b) * inv (natCast (TreeN.succ b) + 𝟙)) := by
  rw [r165DensityMatrix_offDiagonal _ _ _ a c ha hc hne,neg_neg]
  exact r182RegionalKernel_affine b _ hb

end Rootless
end LocalStar
