import Phase3_0270.ReturnLaw
import Phase3_0270.Stereo
import Phase3_0270.ReturnStep

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open CNNA.PaperELimit LocalStar.Rootless.PortBridge CNNA.PaperEPrototype
namespace CNNA.PaperECalibration

local notation "F" => TreeR QStar
local notation "u" => TreeN.one
local notation "H" => c109Half

theorem actual_returns {a : F} (ha : 𝟘 < a) : Returns a := by
  intro N e he no
  have hs : 𝟘 < ofQ (eps (K := QStar) Stereo.seven) := by
    rw [← ofQ_zero]
    exact TreeR.ofQ_lt_ofQ (eps_pos _)
  obtain ⟨d,hd,hde,hds⟩ := shrink he hs
  have hd2 : d ≤ d+d := by
    have hh := TreeR.add_le_add_right d (TreeR.le_of_lt hd)
    rwa [zero_add] at hh
  have le := TreeR.le_of_lt hde
  apply ReturnStep.together (a*H) (TreeR.mul_pos ha c109_half_pos) N d hd
  rintro ⟨p,m,hp,hn,hg,hx,hy⟩
  have hp0 := TreeN.lt_of_le_of_lt (TreeN.zero_le N) hp
  have h1 := hx.negate.2
  rw [neg_add,neg_neg,add_comm] at h1
  have h2 := hy.2
  have h3 := hy.negate.2
  apply no
  refine ⟨p,m,hp,hn,TreeR.le_trans hg.2 (TreeR.le_trans hd2 le),?_,?_,?_,?_⟩
  · intro k
    exact TreeR.le_trans (Stereo.shift_bound k p d h1 h2 h3).1 (TreeR.add_le_add_left _ le)
  · have hh := (Stereo.shift_bound u p d h1 h2 h3).2
    have hzero : Stereo.dev u = 𝟘 := SeedBounds.first
    rw [hzero] at hh
    exact TreeR.le_trans hh (TreeR.add_le_add_left _ le)
  · intro k hk
    subst p
    exact TreeR.le_trans (Stereo.minus_two k d h1 h2 h3).1 (TreeR.add_le_add_left _ le)
  · intro k
    exact Stereo.escape k p hp0 (TreeR.le_trans h1 (TreeR.le_trans hd2 (TreeR.le_of_lt hds)))

end CNNA.PaperECalibration
