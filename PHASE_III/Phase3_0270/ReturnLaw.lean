import Phase3_0270.Forward
import Phase3_0270.SeedBounds

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open CNNA.PaperELimit LocalStar.Rootless.PortBridge CNNA.PaperEPrototype
open CNNA.PaperFOutletLimit
open CNNA.LocalGate CNNA.IntrinsicCounter
namespace CNNA.PaperECalibration

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "H" => c109Half
local notation "L" => TreeN.PathLE
local notation "num" => (TreeR.natR : TreeN → F)


structure Step (a e : F) (p m : TreeN) : Prop where
  nonneg : 𝟘 ≤ drift a p m
  small : drift a p m ≤ e
  upper : ∀ k, margin (k+p) ≤ margin k+e
  lower : 𝟘 ≤ margin (u+p)+e
  back : ∀ k, p=k+TreeN.two → margin k ≤ margin (s TreeN.two)+e
  escape : ∀ k, ¬∀ j, margin (s (k+j*p)) ≤ 𝟘

def Returns (a : F) : Prop :=
  ∀ (N : TreeN) (e : F), 𝟘 < e → ¬¬∃ p m, TreeN.PathLT N p ∧ Step a e p m

theorem shrink {x y : F} (hx : 𝟘<x) (hy : 𝟘<y) : ∃ e : F, 𝟘<e ∧ e+e<x ∧ e+e<y := by
  have half {t : F} (h : 𝟘<t) : t*H < t := by
    have hu := TreeR.add_lt_add_right (t*H) (TreeR.mul_pos h c109_half_pos)
    rwa [zero_add,← left_distrib,c109_half_double,mul_one] at hu
  have auxiliary {t : F} (h : 𝟘 < t) (h1 : t<x) (h2 : t<y) :
      ∃ e : F, 𝟘<e ∧ e+e<x ∧ e+e<y := by
    refine ⟨t*H,TreeR.mul_pos h ?_,?_⟩
    · exact c109_half_pos
    rw [← left_distrib,c109_half_double,mul_one]
    exact ⟨h1,h2⟩
  rcases TreeR.lt_cotrans y (half hx) with h|h
  · exact auxiliary (TreeR.mul_pos hx c109_half_pos) (half hx) h
  · exact auxiliary (TreeR.mul_pos hy c109_half_pos) (TreeR.lt_trans (half hy) h) (half hy)
end CNNA.PaperECalibration
