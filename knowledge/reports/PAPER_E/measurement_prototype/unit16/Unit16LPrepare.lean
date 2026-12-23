import Unit16LLoad
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperERegeneration LocalStar.Rootless.Run2B05
namespace CNNA.PaperEUnit.Limits
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "Z" => omegaHaarCompletion_zero
local notation "R" => ffDRPPhaseReady
local notation "Q" => ffDRPPhaseRecord
local notation "V" => R180ComplexVector
local notation "C" => r173RotationCoord
local notation "L" => ffLateralLimit
local notation "I" => ffDRPRegisterSite
local notation "J" => c109Half
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
local notation "X" => PE.var o
local notation "Y" => PE.var (s o)
local notation "W" => PE.var (s (s o))
local notation "M" => PE.var (s (s (s o)))
local notation "T" => PE.var (s (s (s (s o))))
local notation "K" => kernel

variable {p : N} (g : FFLateralSite) {v : H p} {a b : F}

theorem benefit (hv : Live p g v) (h : a*a+b*b=𝟙)
    (hb : b*b = lamp p g v) (hl : 𝟘 < lamp p g v) (hs : lamp p g v < 𝟙)
    (n : TreeN) :
    lamp p g v < outcome p g v a b (s n) := by
  induction n with
  | nil =>
    have e : outcome p g v a b o = lamp p g v := by
      change meter p g o (arm p v 𝟙) = _
      rw [arm_meter,one_mul,one_mul]
    rw [← e]
    exact more p g v hv a b h hb hl hs o
  | cons i n ih =>
    cases i
    exact TreeR.lt_trans ih (more p g v hv a b h hb hl hs (s n))

theorem reverse_gap {l x : F} (h : l < x) : 𝟙+ -x < 𝟙+ -l := by
  have t := TreeR.add_lt_add_right (-l + -x) h
  rw [← add_assoc,add_neg_cancel,zero_add,add_left_comm,add_neg_cancel,add_zero] at t
  have e := TreeR.add_lt_add_right 𝟙 t
  rwa [add_comm,add_comm (-l)] at e

theorem separation (hv : Live p g v) (h : a*a+b*b=𝟙)
    (hb : b*b = lamp p g v) (hl : 𝟘 < lamp p g v) (hs : lamp p g v < 𝟙)
    (n : TreeN) {m : TreeN} {f : H p → Bank p m} (hf : Protocol p m f) :
    let z := K p (s n) (dark p g (s n)) (supply p v a b (s n) 𝟙)
    let w := K p m (f (R p g)) (f v)
    z*z < w*w := by
  dsimp only
  rw [distance g hf hv,overlap _ _ _ hv,← output p g v hv a b h]
  exact reverse_gap (benefit g hv h hb hl hs n)

theorem no_products (hv : Live p g v) (h : a*a+b*b=𝟙)
    (hb : b*b = lamp p g v) (hl : 𝟘 < lamp p g v) (hs : lamp p g v < 𝟙)
    (n : TreeN) {f : H p → Bank p (s n)} (hf : Protocol p (s n) f)
    (hd : f (R p g) = dark p g (s n)) (hw : f v = supply p v a b (s n) 𝟙) :
    False := by
  have t := separation g hv h hb hl hs n hf
  dsimp only at t
  rw [hd,hw] at t
  exact TreeR.lt_irrefl _ t

end CNNA.PaperEUnit.Limits
