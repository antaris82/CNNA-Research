import ChannelIdentity
import ChannelLimits
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open CNNA.PaperELimit LocalStar.Rootless.PortBridge CNNA.PaperEPrototype
open CNNA.PaperECalibration CNNA.LocalGate CNNA.PaperELag CNNA.PaperEGrid
namespace CNNA.PaperEChannels

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "Lt" => TreeN.PathLT
local notation "num" => (TreeR.natR : TreeN → F)
local notation "cn" => (natCast : TreeN → QStar)
local notation "R" => CNNA.PaperFNativeBinary.run
local notation "Word" => TreeN → Quad
set_option maxHeartbeats 600000

def pairs (a b c : F) := a*b+a*c+b*c
def triple (a b c : F) := a*b*c
def doubles (a b c : F) := a*b*(𝟙+ -c)+a*c*(𝟙+ -b)+b*c*(𝟙+ -a)
def err (a b c : F) := (𝟙+ -a)*(𝟙+ -b)*(𝟙+ -c)+doubles a b c+triple a b c

def Bit (a : F) := a = 𝟘 ∨ a = 𝟙

theorem error_bits {a b c : F} (ha : Bit a) (hb : Bit b) (hc : Bit c) :
    Bit (err a b c) ∧ Bit (doubles a b c) ∧
    ((a+b+c = 𝟙 ∧ err a b c = 𝟘) ∨ (a+b+c ≠ 𝟙 ∧ err a b c = 𝟙)) := by
  have f : (𝟘:F) ≠ 𝟙 := fun h => TreeR.lt_irrefl _ (h ▸ (TreeR.zero_lt_one (K := QStar)) : (𝟙:F) < 𝟙)
  have g : (𝟙:F)+𝟙 ≠ 𝟙 := by
    intro h
    exact f (add_left_cancel ((add_zero _).trans h.symm))
  have j : (𝟙:F)+𝟙+𝟙 ≠ 𝟙 := by
    intro h
    have e := TreeR.add_lt_add_right (𝟙:F) TreeR.zero_lt_one
    rw [zero_add] at e
    have hh := TreeR.add_lt_add_right ((𝟙:F)+𝟙) TreeR.zero_lt_one
    rw [zero_add,add_comm 𝟙 (_+_),h] at hh
    exact TreeR.lt_irrefl _ (TreeR.lt_trans e hh)
  rcases ha with h|h <;> rcases hb with i|i <;> rcases hc with l|l <;>
    rw [h,i,l] <;> simp only [Bit,err,doubles,triple,neg_zero,add_zero,mul_zero,
      zero_add,mul_one,add_neg_cancel,true_or,or_true,true_and,and_true] <;> first | exact .inl rfl | exact .inr f | exact .inr g | exact .inr j

theorem binary_id {a b c : F} (ha : Bit a) (hb : Bit b) (hc : Bit c) :
    err a b c + (a+b+c) = 𝟙 + pairs a b c + doubles a b c ∧
    pairs a b c = doubles a b c + (triple a b c + triple a b c + triple a b c) := by
  rcases ha with h|h <;> rcases hb with i|i <;> rcases hc with l|l <;>
    rw [h,i,l] <;> simp only [err,doubles,pairs,triple,neg_zero,add_zero,mul_zero,
      zero_add,mul_one,add_neg_cancel,add_assoc,and_self]

end CNNA.PaperEChannels
