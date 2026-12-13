import Rootless_Global.G596MarkedShellProjector
import Rootless_Global.G707HaarDirectedResponseConvergence
import LocalStar.ResponseLorentzB13GramMatrix

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy

section
variable (p : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion p
abbrev cnnaGlobalEdge := OmegaOrientedEdge TreeN.zero

def cnnaGlobalFlux (F : List cnnaGlobalEdge) (X : H) : TreeR QStar :=
  SComplex.sumRL F (r164EdgeCoord p X)

private theorem cnnaGlobal_sum_constant {α : Type} (F : List α) (a : TreeR QStar) :
    SComplex.sumRL F (fun _ => a) = a * TreeR.ofQ (natCast (countL F)) := by
  calc
    _ = SComplex.sumRL F (fun _ => a * 𝟙) :=
      SComplex.sumRL_congr F (fun _ _ => (mul_one a).symm)
    _ = _ := by rw [SComplex.sumRL_mul_left,r164RealSumOnes]

theorem cnnaGlobal_flux_rebase (t : OmegaNode TreeN.zero) (F : List cnnaGlobalEdge) (X : H) :
    cnnaGlobalFlux t F (omegaHaarCompletion_rebase p t X) = cnnaGlobalFlux p F X := by
  unfold cnnaGlobalFlux
  apply SComplex.sumRL_congr
  intro e _
  rw [r164EdgeCoord_drop,r164EdgeCoord_drop,omegaHaarCompletion_rebase_pinned,
    omegaPinnedRealRebase_edgeDrop]

def cnnaGlobalUnitPacket (F : List cnnaGlobalEdge) : H :=
  r164EdgeSum p F (fun _ => TreeR.ofQ (inv (natCast (K := QStar) (countL F))))

theorem cnnaGlobal_packet_flux_energy (F : List cnnaGlobalEdge) (hn : NodupL F)
    (hN : TreeN.PathLT TreeN.zero (countL F)) :
    cnnaGlobalFlux p F (cnnaGlobalUnitPacket p F) = 𝟙 ∧
      omegaHaarCompletion_energy p (cnnaGlobalUnitPacket p F) =
        TreeR.ofQ (inv (natCast (K := QStar) (countL F))) := by
  let n : QStar := natCast (countL F)
  let a := TreeR.ofQ (inv n)
  have hc : ∀ e, InL e F → r164EdgeCoord p (cnnaGlobalUnitPacket p F) e = a :=
    fun e he => r164EdgeSum_coord_in p F hn _ e he
  have ha : a*TreeR.ofQ n = 𝟙 := by
    unfold a
    rw [← TreeR.ofQ_mul, TField.inv_mul_cancel' (LocalStar.ne_zero_of_pos (natCast_pos hN)),TreeR.ofQ_one]
  constructor
  · unfold cnnaGlobalFlux
    rw [SComplex.sumRL_congr F hc,cnnaGlobal_sum_constant]
    exact ha
  · rw [← omegaHaarCompletion_pair_self]
    change omegaHaarCompletion_pair p (cnnaGlobalUnitPacket p F) (r164EdgeSum p F (fun _ => a)) = a
    rw [r164EdgeSum_pair_right, SComplex.sumRL_congr F (fun e he => by rw [hc e he]),
      cnnaGlobal_sum_constant, mul_assoc,ha,mul_one]

end
end LocalStar.Rootless

namespace LocalStar.PLie

open PolyId

private theorem cnnaGlobal_star_cert :
    polyCheck ((PE.var TreeN.zero + PE.var TreeN.one)*(PE.var TreeN.zero + -PE.var TreeN.one)) ((PE.var TreeN.zero*PE.var TreeN.zero) + -(PE.var TreeN.one*PE.var TreeN.one)) = true := by decide +kernel

theorem cnnaGlobal_local_B13_split (a : QStar) (t : LV four → QStar)
    (hc : t LV.center = 𝟘) (hz : sumV four t = 𝟘) :
    let x := fun i => a*b13c_longitudinal i+t i
    b13mGram x x = (a*a)*(𝟙+a3Quarter) + -(b13mPair t t) := by
  dsimp only
  have hx (i : LV four) :
      act b12RawForm (fun j => a*b13c_longitudinal j+t j) i = a*b13c_longitudinal i + -t i := by
    change sumV four (fun j => b12RawForm i j*(a*b13c_longitudinal j+t j)) = _
    rw [sumV_congr (fun _ => left_distrib _ _ _), sumV_add,
      sumV_congr (fun j => mul_left_comm (b12RawForm i j) a _),sumV_mul_left]
    rw [show sumV four (fun j => b12RawForm i j*b13c_longitudinal j) = b13c_longitudinal i from b13g_J_longitudinal i,
      show sumV four (fun j => b12RawForm i j*t j) = -t i from b13g_J_on_transverse t hc hz i]
  have hp (i : LV four) :
      (a*b13c_longitudinal i+t i)*act b12RawForm (fun j => a*b13c_longitudinal j+t j) i =
        ((a*b13c_longitudinal i)*(a*b13c_longitudinal i)) + -(t i*t i) := by
    rw [hx i]
    exact polyCheck_sound (lookup [a*b13c_longitudinal i,t i]) cnnaGlobal_star_cert
  unfold b13mGram
  rw [sumV_congr hp,sumV_sub]
  have hs : sumV four (fun i => (a * b13c_longitudinal i) * (a * b13c_longitudinal i)) =
      (a*a)*b13mPair b13c_longitudinal b13c_longitudinal := by
    calc
      _ = sumV four (fun i => (a*a)*(b13c_longitudinal i*b13c_longitudinal i)) :=
        sumV_congr (fun i => by rw [← mul_assoc, mul_right_comm a _ a, mul_assoc (a*a)])
      _ = _ := sumV_mul_left _ _
  rw [hs,b13n_pair_longitudinal]
  rfl

end LocalStar.PLie

#print axioms LocalStar.Rootless.cnnaGlobalFlux
#print axioms LocalStar.Rootless.cnnaGlobal_flux_rebase
#print axioms LocalStar.Rootless.cnnaGlobalUnitPacket
#print axioms LocalStar.Rootless.cnnaGlobal_packet_flux_energy
#print axioms LocalStar.PLie.cnnaGlobal_local_B13_split

#print axioms LocalStar.Rootless.cnnaGlobalEdge
