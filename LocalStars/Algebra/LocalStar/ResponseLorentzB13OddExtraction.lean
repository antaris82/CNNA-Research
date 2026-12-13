module

public import LocalStar.ResponseLorentzB13Parity

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

open PolyId Zorn

theorem b13o_odd_cert :
    polyCheck
      (((vv i0 + vv i1) + (vv i2 + vv i3)) +
        -((vv i3 + -vv i2) + -(vv i1 + -vv i0)))
      ((vv i1 + vv i2) + (vv i1 + vv i2)) = true := by
  decide +kernel

theorem b13o_unit_decomposition (i : Child four) :
    opMul (opAdd Pfull Qfull)
      (opMul (ri i) (opAdd Pfull Qfull)) = ri i := by
  have hr : FullLie.DoubleZero (ri i) := FullLie.respR_doubleZero (single i)
  calc
    opMul (opAdd Pfull Qfull) (opMul (ri i) (opAdd Pfull Qfull)) =
        opMul (FullLie.uDZ four) (opMul (ri i) (FullLie.uDZ four)) := by
          rw [fullUnit_split]
    _ = opMul (FullLie.uDZ four) (ri i) := by
          rw [FullLie.mul_uDZ hr]
    _ = ri i := FullLie.uDZ_mul hr

theorem b13o_response_odd_extraction (i : Child four) :
    opSub (ri i)
      (opMul (opMul b12RawForm (ri i)) b12RawForm) =
      opAdd (singletonMixed i) (singletonMixed i) := by
  funext u w
  have hp : ri i u w =
      (opMul Pfull (opMul (ri i) Pfull) u w +
       opMul Pfull (opMul (ri i) Qfull) u w) +
      (opMul Qfull (opMul (ri i) Pfull) u w +
       opMul Qfull (opMul (ri i) Qfull) u w) := by
    have h := congrFun (congrFun (b13o_unit_decomposition i) u) w
    have hradd :
        opMul (ri i) (opAdd Pfull Qfull) =
          opAdd (opMul (ri i) Pfull) (opMul (ri i) Qfull) := by
      funext v x
      exact opMul_add_right Pfull Qfull (ri i) v x
    rw [hradd] at h
    rw [opMul_add_left] at h
    rw [opMul_add_right (opMul (ri i) Pfull) (opMul (ri i) Qfull) Pfull u w,
        opMul_add_right (opMul (ri i) Pfull) (opMul (ri i) Qfull) Qfull u w] at h
    exact h.symm
  have hm : opMul (opMul b12RawForm (ri i)) b12RawForm u w =
      (opMul Qfull (opMul (ri i) Qfull) u w +
        -opMul Qfull (opMul (ri i) Pfull) u w) +
      -(opMul Pfull (opMul (ri i) Qfull) u w +
        -opMul Pfull (opMul (ri i) Pfull) u w) := by
    rw [Origin.opMul_assoc b12RawForm (ri i) b12RawForm]
    change opMul (opSub Qfull Pfull)
      (opMul (ri i) (opSub Qfull Pfull)) u w = _
    have hrsub :
        opMul (ri i) (opSub Qfull Pfull) =
          opSub (opMul (ri i) Qfull) (opMul (ri i) Pfull) := by
      funext v x
      exact opMul_sub_right Qfull Pfull (ri i) v x
    rw [hrsub]
    rw [opMul_sub_left]
    rw [opMul_sub_right (opMul (ri i) Qfull) (opMul (ri i) Pfull) Qfull u w,
        opMul_sub_right (opMul (ri i) Qfull) (opMul (ri i) Pfull) Pfull u w]
  change ri i u w +
      -opMul (opMul b12RawForm (ri i)) b12RawForm u w =
      (mixPQ i u w + mixQP i u w) +
      (mixPQ i u w + mixQP i u w)
  rw [hp, hm]
  exact polyCheck_sound
    (lookup [opMul Pfull (opMul (ri i) Pfull) u w,
      opMul Pfull (opMul (ri i) Qfull) u w,
      opMul Qfull (opMul (ri i) Pfull) u w,
      opMul Qfull (opMul (ri i) Qfull) u w])
    b13o_odd_cert

end PLie
end LocalStar
