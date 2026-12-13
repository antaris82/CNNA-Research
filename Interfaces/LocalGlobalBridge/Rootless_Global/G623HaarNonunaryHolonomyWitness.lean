import Rootless_Global.G622HaarRationalPolarCertificates

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

local notation "nₓ1" => TreeN.one
local notation "nₓ2" => (TreeN.succ TreeN.one)
local notation "nₓ3" => (TreeN.succ (TreeN.succ TreeN.one))
local notation "nₓ4" => (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))
local notation "nₓ5" => (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))
local notation "nₓ6" => (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))))
local notation "nₓ7" => (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))))
local notation "nₓ8" => (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))))))
local notation "nₓ9" => (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))))))
local notation "nₓ10" => (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))))))))
local notation "nₓ11" => (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))))))))
local notation "nₓ12" => (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))))))))))
local notation "nₓ13" => (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))))))))))
local notation "nₓ14" => (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))))))))))))
local notation "nₓ15" => (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))))))))))))
local notation "nₓ16" => (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))))))))))))))
local notation "nₓ18" => (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))))))))))))))))
local notation "nₓ20" => (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))))))))))))))))))
local notation "nₓ21" => (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))))))))))))))))))
local notation "nₓ24" => (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))))))))))))))))))))))
local notation "nₓ25" => (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))))))))))))))))))))))
local notation "nₓ26" => (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))))))))))))))))))))))))
local notation "nₓ27" => (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))))))))))))))))))))))))
local notation "nₓ28" => (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))))))))))))))))))))))))))
local notation "nₓ30" => (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))))))))))))))))))))))))))))
local notation "nₓ32" => (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))))))))))))))))))))))))))))))
local notation "nₓ35" => (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))))))))))))))))))))))))))))))))
local notation "nₓ40" => (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))))))))))))))))))))))))))))))))))))))
local notation "nₓ45" => (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))))))))))))))))))))))))))))))))))))))))))
local notation "nₓ49" => (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))))))))))))))))))))))))))))))))))))))))))))))
local notation "nₓ50" => (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))))))))))))))))))))))))))))))))))))))))))))))))
local notation "nₓ52" => (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))))))))))))))))))))))))))))))))))))))))))))))))))
local notation "nₓ55" => (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))))))))))))))))))))))))))))))))))))))))))))))))))))
local notation "nₓ63" => (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
local notation "nₓ99" => (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
local notation "nₓ125" => (nₓ25 * nₓ5)
local notation "nₓ189" => (TreeN.succ (nₓ99 + nₓ55 + nₓ32 + nₓ2))
local notation "nₓ210" => (nₓ35 * nₓ6)
local notation "cₓ1" => (natCast (K := QStar) nₓ1)
local notation "cₓ2" => (natCast (K := QStar) nₓ2)
local notation "cₓ3" => (natCast (K := QStar) nₓ3)
local notation "cₓ4" => (natCast (K := QStar) nₓ4)
local notation "cₓ5" => (natCast (K := QStar) nₓ5)
local notation "cₓ6" => (natCast (K := QStar) nₓ6)
local notation "cₓ7" => (natCast (K := QStar) nₓ7)
local notation "cₓ8" => (natCast (K := QStar) nₓ8)
local notation "cₓ9" => (natCast (K := QStar) nₓ9)
local notation "cₓ10" => (natCast (K := QStar) nₓ10)
local notation "cₓ11" => (natCast (K := QStar) nₓ11)
local notation "cₓ12" => (natCast (K := QStar) nₓ12)
local notation "cₓ13" => (natCast (K := QStar) nₓ13)
local notation "cₓ14" => (natCast (K := QStar) nₓ14)
local notation "cₓ15" => (natCast (K := QStar) nₓ15)
local notation "cₓ16" => (natCast (K := QStar) nₓ16)
local notation "cₓ18" => (natCast (K := QStar) nₓ18)
local notation "cₓ20" => (natCast (K := QStar) nₓ20)
local notation "cₓ21" => (natCast (K := QStar) nₓ21)
local notation "cₓ24" => (natCast (K := QStar) nₓ24)
local notation "cₓ25" => (natCast (K := QStar) nₓ25)
local notation "cₓ26" => (natCast (K := QStar) nₓ26)
local notation "cₓ27" => (natCast (K := QStar) nₓ27)
local notation "cₓ28" => (natCast (K := QStar) nₓ28)
local notation "cₓ30" => (natCast (K := QStar) nₓ30)
local notation "cₓ32" => (natCast (K := QStar) nₓ32)
local notation "cₓ35" => (natCast (K := QStar) nₓ35)
local notation "cₓ40" => (natCast (K := QStar) nₓ40)
local notation "cₓ45" => (natCast (K := QStar) nₓ45)
local notation "cₓ49" => (natCast (K := QStar) nₓ49)
local notation "cₓ50" => (natCast (K := QStar) nₓ50)
local notation "cₓ52" => (natCast (K := QStar) nₓ52)
local notation "cₓ55" => (natCast (K := QStar) nₓ55)
local notation "cₓ63" => (natCast (K := QStar) nₓ63)
local notation "cₓ99" => (natCast (K := QStar) nₓ99)
local notation "cₓ125" => (natCast (K := QStar) nₓ125)
local notation "cₓ189" => (natCast (K := QStar) nₓ189)
local notation "cₓ210" => (natCast (K := QStar) nₓ210)

theorem r170CastFactor6 : cₓ6 = cₓ2 * cₓ3 := by
  rw [ ← natCast_mul ] <;> rfl

theorem r170CastFactor8 : cₓ8 = cₓ2 * cₓ2 * cₓ2 := by
  rw [ ← natCast_mul,← natCast_mul ] <;> rfl

theorem r170CastFactor10 : cₓ10 = cₓ2 * cₓ5 := by
  rw [ ← natCast_mul ] <;> rfl

theorem r170CastFactor15 : cₓ15 = cₓ3 * cₓ5 := by
  rw [ ← natCast_mul ] <;> rfl

theorem r170CastFactor16 : cₓ16 = cₓ2 * cₓ2 * cₓ2 * cₓ2 := by
  rw [ ← natCast_mul,← natCast_mul,← natCast_mul ] <;> rfl

theorem r170CastFactor18 : cₓ18 = cₓ2 * cₓ3 * cₓ3 := by
  rw [ ← natCast_mul,← natCast_mul ] <;> rfl

theorem r170CastFactor20 : cₓ20 = cₓ2 * cₓ2 * cₓ5 := by
  rw [ ← natCast_mul,← natCast_mul ] <;> rfl

theorem r170CastFactor21 : cₓ21 = cₓ3 * cₓ7 := by
  rw [ ← natCast_mul ] <;> rfl

theorem r170CastFactor25 : cₓ25 = cₓ5 * cₓ5 := by
  rw [ ← natCast_mul ] <;> rfl

theorem r170CastFactor26 : cₓ26 = cₓ2 * cₓ13 := by
  rw [ ← natCast_mul ] <;> rfl

theorem r170CastFactor27 : cₓ27 = cₓ3 * cₓ3 * cₓ3 := by
  rw [ ← natCast_mul,← natCast_mul ] <;> rfl

theorem r170CastFactor32 : cₓ32 = cₓ2 * cₓ2 * cₓ2 * cₓ2 * cₓ2 := by
  rw [ ← natCast_mul,← natCast_mul,← natCast_mul,← natCast_mul ] <;> rfl

theorem r170CastFactor35 : cₓ35 = cₓ5 * cₓ7 := by
  rw [ ← natCast_mul ] <;> rfl

theorem r170CastFactor49 : cₓ49 = cₓ7 * cₓ7 := by
  rw [ ← natCast_mul ] <;> rfl

theorem r170CastFactor50 : cₓ50 = cₓ2 * cₓ5 * cₓ5 := by
  rw [ ← natCast_mul,← natCast_mul ] <;> rfl

theorem r170CastFactor55 : cₓ55 = cₓ5 * cₓ11 := by
  rw [ ← natCast_mul ] <;> rfl

theorem r170CastFactor63 : cₓ63 = cₓ3 * cₓ3 * cₓ7 := by
  rw [ ← natCast_mul,← natCast_mul ] <;> rfl

theorem r170CastFactor99 : cₓ99 = cₓ3 * cₓ3 * cₓ11 := by
  rw [ ← natCast_mul,← natCast_mul ] <;> rfl

theorem r170CastFactor125 : cₓ125 = cₓ5 * cₓ5 * cₓ5 := by
  rw [ ← natCast_mul,← natCast_mul ] <;> rfl

theorem r170CastFactor189 : cₓ189 = cₓ3 * cₓ3 * cₓ3 * cₓ7 := by
  rw [ ← natCast_mul,← natCast_mul,← natCast_mul ] <;> rfl

theorem r170CastFactor210 : cₓ210 = cₓ2 * cₓ3 * cₓ5 * cₓ7 := by
  rw [ ← natCast_mul,← natCast_mul,← natCast_mul ]
  exact congrArg _ (by decide +kernel)

theorem r170_oldLeftLow_normQ :
    (r169RatioQ nₓ7 nₓ8*r169RatioQ nₓ7 nₓ8)*r168ResidualWeightQ nₓ1 nₓ6 = r168ResidualWeightQ nₓ1 nₓ1 := by
  apply r170Residual_scale_of_cross nₓ1 nₓ1 nₓ1 nₓ6 nₓ7 nₓ8 (by exact TreeN.zero_lt_succ _)
  change (cₓ7*cₓ7)*((cₓ6*cₓ8)*(cₓ2*(cₓ2*cₓ2))) =
    (cₓ8*cₓ8)*((cₓ1*cₓ3)*(cₓ2*(cₓ7*cₓ7)))
  simp only [r170CastFactor6,r170CastFactor8,natCast_one]
  generalize natCast (K := QStar) nₓ2 = x2
  generalize natCast (K := QStar) nₓ3 = x3
  generalize natCast (K := QStar) nₓ5 = x5
  generalize natCast (K := QStar) nₓ7 = x7
  generalize natCast (K := QStar) nₓ11 = x11
  generalize natCast (K := QStar) nₓ13 = x13
  simp only [mul_comm,mul_left_comm,mul_one]

theorem r170_oldRightLow_normQ :
    (r169RatioQ nₓ13 nₓ15*r169RatioQ nₓ13 nₓ15)*r168ResidualWeightQ nₓ1 nₓ25 = r168ResidualWeightQ nₓ1 nₓ1 := by
  apply r170Residual_scale_of_cross nₓ1 nₓ1 nₓ1 nₓ25 nₓ13 nₓ15 (by exact TreeN.zero_lt_succ _)
  change (cₓ13*cₓ13)*((cₓ25*cₓ27)*(cₓ2*(cₓ2*cₓ2))) =
    (cₓ15*cₓ15)*((cₓ1*cₓ3)*(cₓ2*(cₓ26*cₓ26)))
  simp only [r170CastFactor15,r170CastFactor25,r170CastFactor26,r170CastFactor27,natCast_one]
  generalize natCast (K := QStar) nₓ2 = x2
  generalize natCast (K := QStar) nₓ3 = x3
  generalize natCast (K := QStar) nₓ5 = x5
  generalize natCast (K := QStar) nₓ7 = x7
  generalize natCast (K := QStar) nₓ11 = x11
  generalize natCast (K := QStar) nₓ13 = x13
  simp only [mul_comm,mul_left_comm,mul_one]

theorem r170_oldRightHigh_normQ :
    (r169RatioQ nₓ13 nₓ10*r169RatioQ nₓ13 nₓ10)*r168ResidualWeightQ nₓ6 nₓ25 = r168ResidualWeightQ nₓ6 nₓ1 := by
  apply r170Residual_scale_of_cross nₓ6 nₓ1 nₓ6 nₓ25 nₓ13 nₓ10 (by exact TreeN.zero_lt_succ _)
  change (cₓ13*cₓ13)*((cₓ25*cₓ32)*(cₓ7*(cₓ2*cₓ2))) =
    (cₓ10*cₓ10)*((cₓ1*cₓ8)*(cₓ7*(cₓ26*cₓ26)))
  simp only [r170CastFactor8,r170CastFactor10,r170CastFactor25,r170CastFactor26,r170CastFactor32,natCast_one]
  generalize natCast (K := QStar) nₓ2 = x2
  generalize natCast (K := QStar) nₓ3 = x3
  generalize natCast (K := QStar) nₓ5 = x5
  generalize natCast (K := QStar) nₓ7 = x7
  generalize natCast (K := QStar) nₓ11 = x11
  generalize natCast (K := QStar) nₓ13 = x13
  simp only [mul_comm,mul_left_comm,mul_one]

theorem r170_oldLeftHigh_normQ :
    (r169RatioQ nₓ21 nₓ16*r169RatioQ nₓ21 nₓ16)*r168ResidualWeightQ nₓ25 nₓ6 = r168ResidualWeightQ nₓ25 nₓ1 := by
  apply r170Residual_scale_of_cross nₓ25 nₓ1 nₓ25 nₓ6 nₓ21 nₓ16 (by exact TreeN.zero_lt_succ _)
  change (cₓ21*cₓ21)*((cₓ6*cₓ32)*(cₓ26*(cₓ2*cₓ2))) =
    (cₓ16*cₓ16)*((cₓ1*cₓ27)*(cₓ26*(cₓ7*cₓ7)))
  simp only [r170CastFactor6,r170CastFactor16,r170CastFactor21,r170CastFactor26,r170CastFactor27,r170CastFactor32,natCast_one]
  generalize natCast (K := QStar) nₓ2 = x2
  generalize natCast (K := QStar) nₓ3 = x3
  generalize natCast (K := QStar) nₓ5 = x5
  generalize natCast (K := QStar) nₓ7 = x7
  generalize natCast (K := QStar) nₓ11 = x11
  generalize natCast (K := QStar) nₓ13 = x13
  simp only [mul_comm,mul_left_comm,mul_one]

theorem r170_nonunaryLow_normQ :
    (r169RatioQ nₓ25 nₓ21*r169RatioQ nₓ25 nₓ21)*r168ResidualWeightQ nₓ5 nₓ49 = r168ResidualWeightQ nₓ5 nₓ5 := by
  apply r170Residual_scale_of_cross nₓ5 nₓ5 nₓ5 nₓ49 nₓ25 nₓ21 (by exact TreeN.zero_lt_succ _)
  change (cₓ25*cₓ25)*((cₓ49*cₓ55)*(cₓ6*(cₓ6*cₓ6))) =
    (cₓ21*cₓ21)*((cₓ5*cₓ11)*(cₓ6*(cₓ50*cₓ50)))
  simp only [r170CastFactor6,r170CastFactor21,r170CastFactor25,r170CastFactor49,r170CastFactor50,r170CastFactor55]
  generalize natCast (K := QStar) nₓ2 = x2
  generalize natCast (K := QStar) nₓ3 = x3
  generalize natCast (K := QStar) nₓ5 = x5
  generalize natCast (K := QStar) nₓ7 = x7
  generalize natCast (K := QStar) nₓ11 = x11
  generalize natCast (K := QStar) nₓ13 = x13
  simp only [mul_comm,mul_left_comm]

theorem r170_nonunaryHigh_normQ :
    (r169RatioQ nₓ125 nₓ63*r169RatioQ nₓ125 nₓ63)*r168ResidualWeightQ nₓ49 nₓ49 = r168ResidualWeightQ nₓ49 nₓ5 := by
  apply r170Residual_scale_of_cross nₓ49 nₓ5 nₓ49 nₓ49 nₓ125 nₓ63 (by exact TreeN.zero_lt_succ _)
  change (cₓ125*cₓ125)*((cₓ49*cₓ99)*(cₓ50*(cₓ6*cₓ6))) =
    (cₓ63*cₓ63)*((cₓ5*cₓ55)*(cₓ50*(cₓ50*cₓ50)))
  simp only [r170CastFactor6,r170CastFactor49,r170CastFactor50,r170CastFactor55,r170CastFactor63,r170CastFactor99,r170CastFactor125]
  generalize natCast (K := QStar) nₓ2 = x2
  generalize natCast (K := QStar) nₓ3 = x3
  generalize natCast (K := QStar) nₓ5 = x5
  generalize natCast (K := QStar) nₓ7 = x7
  generalize natCast (K := QStar) nₓ11 = x11
  generalize natCast (K := QStar) nₓ13 = x13
  simp only [mul_comm,mul_left_comm]

theorem r170NonunaryRectangle_gapQ :
    r169RatioQ nₓ125 nₓ63*(r168WeightQ nₓ5 + -(r168WeightQ nₓ49*r169RatioQ nₓ25 nₓ21)) ≠
      r168WeightQ nₓ5 + -(r168WeightQ nₓ49*r169RatioQ nₓ125 nₓ63) := by
  rw [r170Weight_ratio nₓ5,r170Weight_ratio nₓ49]
  have hlo : r169RatioQ nₓ49 nₓ50*r169RatioQ nₓ25 nₓ21 = r169RatioQ nₓ7 nₓ6 := by
    apply r170Ratio_mul_of_cross _ _ _ _ _ _ (by exact TreeN.zero_lt_succ _) (by exact TreeN.zero_lt_succ _) (by exact TreeN.zero_lt_succ _)
    simp only [r170CastFactor6,r170CastFactor21,r170CastFactor25,r170CastFactor49,r170CastFactor50] <;>
      simp only [mul_comm,mul_left_comm,mul_assoc]
  have hhi : r169RatioQ nₓ49 nₓ50*r169RatioQ nₓ125 nₓ63 = r169RatioQ nₓ35 nₓ18 := by
    apply r170Ratio_mul_of_cross _ _ _ _ _ _ (by exact TreeN.zero_lt_succ _) (by exact TreeN.zero_lt_succ _) (by exact TreeN.zero_lt_succ _)
    simp only [r170CastFactor18,r170CastFactor35,r170CastFactor49,r170CastFactor50,r170CastFactor63,r170CastFactor125] <;>
      simp only [mul_comm,mul_left_comm,mul_assoc]
  have h5 : r169RatioQ nₓ5 nₓ6 = r169RatioQ nₓ15 nₓ18 := by
    apply r170Ratio_eq_of_cross _ _ _ _ (by exact TreeN.zero_lt_succ _) (by exact TreeN.zero_lt_succ _)
    simp only [r170CastFactor6,r170CastFactor15,r170CastFactor18] <;>
      simp only [mul_comm,mul_left_comm,mul_assoc]
  have h2 : r169RatioQ nₓ2 nₓ6 = r169RatioQ nₓ1 nₓ3 := by
    apply r170Ratio_eq_of_cross _ _ _ _ (by exact TreeN.zero_lt_succ _) (by exact TreeN.zero_lt_succ _)
    simp only [r170CastFactor6,natCast_one] <;>
      simp only [one_mul]
  have hm : r169RatioQ nₓ125 nₓ63*r169RatioQ nₓ1 nₓ3 = r169RatioQ nₓ125 nₓ189 := by
    apply r170Ratio_mul_of_cross _ _ _ _ _ _ (by exact TreeN.zero_lt_succ _) (by exact TreeN.zero_lt_succ _) (by exact TreeN.zero_lt_succ _)
    simp only [r170CastFactor63,r170CastFactor125,r170CastFactor189,natCast_one] <;>
      simp only [mul_comm,mul_left_comm,mul_assoc,one_mul]
  have ht : r169RatioQ nₓ20 nₓ18 = r169RatioQ nₓ210 nₓ189 := by
    apply r170Ratio_eq_of_cross _ _ _ _ (by exact TreeN.zero_lt_succ _) (by exact TreeN.zero_lt_succ _)
    simp only [r170CastFactor18,r170CastFactor20,r170CastFactor189,r170CastFactor210] <;>
      simp only [mul_comm,mul_left_comm,mul_assoc]
  rw [hlo,hhi,r170Ratio_sub_same nₓ5 nₓ7 nₓ2 nₓ6 (by rfl),h2,mul_neg,hm,h5,
    r170Ratio_sub_same nₓ15 nₓ35 nₓ20 nₓ18 (by rfl),ht]
  intro he
  have hr := congrArg (fun z : QStar => -z) he
  rw [neg_neg,neg_neg] at hr
  exact r170Ratio_sameDenom_ne nₓ125 nₓ210 nₓ189 (by exact TreeN.zero_lt_succ _) (by decide +kernel) hr

theorem r170NonunaryRectangle_nonflat (p v : OmegaNode TreeN.zero) (c : TreeN) (cs es ds fs : List TreeN)
    (hc : NodupL cs) (he : NodupL es) (hd : NodupL ds) (hf : NodupL fs) (hv : InL c cs) (hz : InL c es)
    (hleft : countL cs=nₓ5) (hleft' : countL es=nₓ49) (hright : countL ds=nₓ5) (hright' : countL fs=nₓ49) :
    r169RectanglePathLR p v c cs es ds fs (TreeR.ofQ (r169RatioQ nₓ25 nₓ21)) (TreeR.ofQ (r169RatioQ nₓ125 nₓ63))
      (r165ShellMode p v c cs) ≠
    r169RectanglePathRL p v c cs es ds fs (TreeR.ofQ (r169RatioQ nₓ25 nₓ21)) (TreeR.ofQ (r169RatioQ nₓ125 nₓ63))
      (r165ShellMode p v c cs) := by
  refine r169Rectangle_nonflat_of_gap p v c cs es ds fs _ _ _ _ hc he hd hf hv hz ?_ ?_ ?_ ?_ ?_
  · rw [hleft]; exact TreeN.zero_lt_succ _
  · rw [hleft']; exact TreeN.zero_lt_succ _
  · rw [hright]; exact TreeN.zero_lt_succ _
  · rw [hright']; exact TreeN.zero_lt_succ _
  · rw [r168MarkedWeight_real,r168MarkedWeight_real,hleft,hleft']
    simp only [← TreeR.ofQ_mul,← TreeR.ofQ_neg,← TreeR.ofQ_add]
    intro h
    exact r170NonunaryRectangle_gapQ (TreeR.ofQ_injective h)

end Rootless
end LocalStar
