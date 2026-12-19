import Rootless_Global.G637HaarRotationCoordinates

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.ParityRead

variable (p : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "B" => omegaHaarCompletion_pair p
local notation "N" => omegaHaarCompletion_neg p
local notation "F" => TreeR QStar

def preserves (T : H → H) := ∀ x y, B (T x) (T y) = B x y

def anticommutes (G J : H → H) :=
    ∀ x, G (J x) = N (J (G x))

def plus (G : H → H) (x : H) := G x = x

def minus (G : H → H) (x : H) := G x = N x

private theorem eq_neg_zero (a : F) (h : -a=a) : a = 𝟘 := by
    have hh : a+a=𝟘 := (congrArg (fun z => z+a) h).symm.trans (neg_add_cancel a)
    have hn : (𝟙+𝟙 : F) ≠ 𝟘 := by
      have ha := TreeR.add_lt_add_right (𝟙 : F) TreeR.zero_lt_one
      rw [zero_add] at ha
      exact fun he => TreeR.lt_irrefl _ (TreeR.lt_trans TreeR.zero_lt_one (he ▸ ha))
    apply TreeR.mul_left_cancel_of_ne hn
    rw [right_distrib,one_mul,mul_zero,hh]

theorem transfer (G J : H → H) (ha : anticommutes p G J) (e : H)
    (he : plus p G e) : minus p G (J e) := by
    rw [minus,ha e,he]

theorem color_ortho (G : H → H) (hg : preserves p G) (x y : H)
    (hx : plus p G x) (hy : minus p G y) : B x y = 𝟘 := by
    have h := hg x y
    rw [hx,hy,omegaHaarCompletion_pair_neg_right] at h
    exact eq_neg_zero _ h

theorem same_color_imag_zero (G J : H → H) (hg : preserves p G)
    (ha : anticommutes p G J) (x y : H) (hx : plus p G x)
    (hy : plus p G y) : B (J x) y = 𝟘 := by
    rw [omegaHaarCompletion_pair_comm]
    exact color_ortho p G hg y (J x) hy (transfer p G J ha x hx)

def strength (J : H → H) (e x : H) : F :=
    B e x*B e x+B (J e) x*B (J e) x

theorem same_color_read (G J : H → H) (hg : preserves p G)
    (ha : anticommutes p G J) (e f : H) (he : plus p G e)
    (hf : plus p G f) : strength p J e f = B e f*B e f := by
    rw [strength,same_color_imag_zero p G J hg ha e f he hf,mul_zero,add_zero]

theorem opposite_color_read (G J : H → H) (hg : preserves p G)
    (e f : H) (he : plus p G e) (hf : minus p G f) :
    strength p J e f = B (J e) f*B (J e) f := by
    rw [strength,color_ortho p G hg e f he hf,mul_zero,zero_add]

theorem self_read (G J : H → H) (hg : preserves p G)
    (ha : anticommutes p G J) (e : H) (he : plus p G e)
    (hu : B e e=𝟙) : strength p J e e=𝟙 := by
    rw [same_color_read p G J hg ha e e he he,hu,one_mul]

theorem half_phase_reads (J : H → H) (hj : preserves p J)
    (hs : ∀ x, J (J x)=N x) (e x : H) :
    B e (J x) = -B (J e) x ∧ B (J e) (J x)=B e x := by
    have hh := hj (J e) x
    rw [hs,omegaHaarCompletion_pair_neg_left] at hh
    exact ⟨(neg_neg _).symm.trans (congrArg (fun z : F => -z) hh),hj e x⟩

theorem phase_strength (J : H → H) (hj : preserves p J)
    (hs : ∀ x, J (J x)=N x) (e x : H) :
    strength p J e (J x)=strength p J e x := by
    obtain ⟨ha,hb⟩ := half_phase_reads p J hj hs e x
    rw [strength,strength,ha,hb,neg_mul,mul_neg,neg_neg,add_comm]

end LocalStar.Rootless.ParityRead
