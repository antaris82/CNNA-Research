module

public import LocalStar.ResponseGenesisTransverseBirthIncrement

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

theorem b23af_outer_comm (x y : LV four → QStar) (u v : LV four) :
    comm (outer x x) (outer y y) u v =
      pair x y * (x u * y v + -(y u * x v)) := by
  change opMul (outer x x) (outer y y) u v +
      -opMul (outer y y) (outer x x) u v = _
  rw [opMul_outer, opMul_outer]
  change pair x y * (x u * y v) +
      -(pair y x * (y u * x v)) =
    pair x y * (x u * y v + -(y u * x v))
  rw [pair_comm y x]
  exact sm2 (x u * y v) (y u * x v) (pair x y)

theorem b23af_outer_comm_wedge (x y : LV four → QStar) :
    comm (outer x x) (outer y y) =
      opSmul (pair x y) (wedge x y) := by
  funext u
  funext v
  change comm (outer x x) (outer y y) u v =
    pair x y * (x u * y v + -(y u * x v))
  exact b23af_outer_comm x y u v

end PLie
end LocalStar
