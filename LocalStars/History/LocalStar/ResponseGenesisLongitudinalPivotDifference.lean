module

public import LocalStar.ResponseGenesisLongitudinalBracketSupport

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

open PolyId Zorn

theorem b23aj10v3_difference_cert :
    polyCheck
      (((vv i0 * vv i8 + -(vv i2 * vv i9)) +
          -(vv i4 * vv i10 + -(vv i6 * vv i11))) +
        -((vv i1 * vv i8 + -(vv i3 * vv i9)) +
          -(vv i5 * vv i10 + -(vv i7 * vv i11))))
      (((vv i0 + -vv i1) * vv i8 +
          -((vv i2 + -vv i3) * vv i9)) +
        -((vv i4 + -vv i5) * vv i10) +
        ((vv i6 + -vv i7) * vv i11)) = true := by
  decide +kernel

theorem b23aj10v3_wedge_comm_difference
    (a b c d : LV four → QStar) (u w v : LV four) :
    comm (wedge a b) (wedge c d) u v +
      -comm (wedge a b) (wedge c d) w v =
      ((a u + -a w) *
            (pair b c * d v + -(pair b d * c v)) +
          -((b u + -b w) *
            (pair a c * d v + -(pair a d * c v)))) +
        -((c u + -c w) *
            (pair d a * b v + -(pair d b * a v))) +
        ((d u + -d w) *
            (pair c a * b v + -(pair c b * a v))) := by
  let t1 : QStar := pair b c * d v + -(pair b d * c v)
  let t2 : QStar := pair a c * d v + -(pair a d * c v)
  let t3 : QStar := pair d a * b v + -(pair d b * a v)
  let t4 : QStar := pair c a * b v + -(pair c b * a v)
  have h := polyCheck_sound
    (lookup [a u, a w, b u, b w, c u, c w,
      d u, d w, t1, t2, t3, t4]) b23aj10v3_difference_cert
  change
    ((a u * t1 + -(b u * t2)) + -(c u * t3 + -(d u * t4))) +
      -((a w * t1 + -(b w * t2)) + -(c w * t3 + -(d w * t4))) =
    (((a u + -a w) * t1 + -((b u + -b w) * t2)) +
      -((c u + -c w) * t3) + ((d u + -d w) * t4)) at h
  calc
    comm (wedge a b) (wedge c d) u v +
        -comm (wedge a b) (wedge c d) w v =
      ((a u * t1 + -(b u * t2)) + -(c u * t3 + -(d u * t4))) +
        -((a w * t1 + -(b w * t2)) + -(c w * t3 + -(d w * t4))) := by
          rw [b23aj6_wedge_comm_entry a b c d u v,
            b23aj6_wedge_comm_entry a b c d w v]
    _ = _ := h

end PLie
end LocalStar
