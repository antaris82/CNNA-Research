import Phase3_0146.OutputRecord

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

local notation "Node" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "W" => R248Word TreeN.zero
local notation "P" => omegaHaarCompletion_reminimize
local notation "ip" => omegaHaarCompletion_pair
local notation "sc" => omegaHaarCompletion_scale
local notation "subV" => omegaHaarCompletion_difference
local notation "Z" => omegaHaarCompletion_zero
local notation "lch" => p3daBinaryChild
local notation "rch" => cnnaBinaryOne
local notation "four" => TreeN.succ TreeN.one
local notation "six" => TreeN.succ (TreeN.succ four)
local notation "sixR" => TreeR.ofQ (natCast (TreeN.succ (TreeN.succ six)) : QStar)
local notation "emit" => ([lch,lch] : W)
local notation "cut" => (fun o d w => r249Deep o TreeN.zero d w)
local notation "y" => p3daBinaryMode
local notation "oZ" => (fun z : TreeZ => (OmegaNode.spine z : Node))
local notation "q" => (fun o : Node => cut o four emit)
local notation "b" => (fun o : Node => cut o TreeN.zero emit)
local notation "v" => (fun o : Node => P o (q o) (y o [lch]))
abbrev p3slOutput := p3orOutput

def p3slSector (z : TreeZ) (x : H (oZ z)) : Prop :=
  P (oZ z) (q (oZ z)) x = x ∧ ip (oZ z) (v (oZ z)) x = 𝟘

theorem p3sl_sector_output_iff (z : TreeZ) (x : H (oZ z)) :
    p3slOutput z x = x ↔ p3slSector z x :=
  p3ev_output_char z x

theorem p3sl_output_fixed (z : TreeZ) (x : H (oZ z))
    (hx : P (oZ z) (q (oZ z)) x = x) (hv : ip (oZ z) (v (oZ z)) x = 𝟘) :
    p3slOutput z x = x :=
  (p3sl_sector_output_iff z x).mpr ⟨hx,hv⟩

theorem p3sl_output_word_fixed (z : TreeZ) (x : H (oZ z))
    (hx : P (oZ z) (q (oZ z)) x = x) (hv : ip (oZ z) (v (oZ z)) x = 𝟘) :
    p3csW (oZ z) emit x = x :=
  p3ev_output_word_fixed z x (p3sl_output_fixed z x hx hv)

theorem p3sl_step_sector (z : TreeZ) (x : H (oZ z)) (hx : p3slSector z x) :
    p3slSector z (p3csStep z x) :=
  (p3sl_sector_output_iff z _).mp (p3or_fixed_forward z x ((p3sl_sector_output_iff z x).mpr hx))

local notation "U" => p3selTransport
local notation "oneZ" => TreeZ.oneZ

theorem p3sl_forward_Q (z : TreeZ) :
    r237TranslateAnchor (-(-oneZ)) (q (oZ z)) = cut (oZ z) four [lch,lch,lch] := by
  rw [neg_neg]
  rfl

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3sl_sector_output_iff
#print axioms LocalStar.Rootless.p3sl_output_fixed
#print axioms LocalStar.Rootless.p3sl_output_word_fixed
#print axioms LocalStar.Rootless.p3sl_step_sector
#print axioms LocalStar.Rootless.p3sl_forward_Q
