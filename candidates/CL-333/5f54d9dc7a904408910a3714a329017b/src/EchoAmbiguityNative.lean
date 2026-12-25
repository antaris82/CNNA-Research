import EchoError

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperETemporal CNNA.PaperETemporal.ClockRatio CNNA.PaperFNativeBinary
open CNNA.EchoCalibration CNNA.EchoError LocalStar.CNNA27 CNNA.PaperFNativeSampling

namespace CNNA.EchoAmbiguityNative

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "u" => TreeN.one
local notation "s" => TreeN.succ
local notation "a" => ofQ quarterQ
set_option maxHeartbeats 600000

def contrasts (ζ r H : F) : F × F := (r+ζ*H,a*r+H)

theorem alternative (ζ ζ' r H δ : F) (h : (𝟙 + -(a*ζ'))*δ = (ζ + -ζ')*H) :
    contrasts ζ r H = contrasts ζ' (r+δ) (H + -(a*δ)) := by
  have p (α z z' r H d : F) : (r+d)+z'*(H + -(α*d)) = (r+z*H)+((𝟙 + -(α*z'))*d + -((z + -z')*H)) := by
    let A := PE.var o
    let Z := PE.var u
    let Z' := PE.var (s u)
    let R := PE.var (s (s u))
    let H' := PE.var (s (s (s u)))
    let D := PE.var (s (s (s (s u))))
    exact fast_sound (lookup [α,z,z',r,H,d]) (show fastCheck ((R+D)+Z'*(H' + -(A*D))) ((R+Z*H')+((PE.one + -(A*Z'))*D + -((Z + -Z')*H'))) = true from by decide +kernel)
  apply Prod.ext
  · change r+ζ*H = (r+δ)+ζ'*(H + -(a*δ))
    rw [p,h,add_neg_cancel,add_zero]
  · change a*r+H = a*(r+δ)+(H + -(a*δ))
    rw [left_distrib,add_add_add_comm,add_neg_cancel,add_zero]

theorem opposite_contrasts (ζ ζ' : F) (h : ζ' < ζ) :
    let δ := ζ + -ζ'
    let r := -(c109Half*δ)
    let H := 𝟙 + -(a*ζ')
    contrasts ζ r H = contrasts ζ' (r+δ) (H + -(a*δ)) ∧ r < 𝟘 ∧ 𝟘 < r+δ := by
  dsimp only
  have hp := TreeR.add_lt_add_right (-ζ') h
  rw [add_neg_cancel] at hp
  have hn := TreeR.mul_pos c109_half_pos hp
  have hd : c109Half*(ζ + -ζ')+c109Half*(ζ + -ζ') = ζ + -ζ' := by rw [← right_distrib,c109_half_double,one_mul]
  refine ⟨alternative _ _ _ _ _ (mul_comm _ _),?_,?_⟩
  · have hh := TreeR.add_lt_add_right (-(c109Half*(ζ + -ζ'))) hn
    rwa [zero_add,add_neg_cancel] at hh
  · have eq := congrArg (fun z : F => -(c109Half*(ζ + -ζ'))+z) hd
    rw [← add_assoc,neg_add_cancel,zero_add] at eq
    rwa [← eq]

theorem no_drift_same_contrast (ζ ζ' r r' : F) :
    contrasts ζ r 𝟘 = contrasts ζ' r' 𝟘 ↔ r=r' := by
  constructor
  · intro h
    have e := congrArg Prod.fst h
    change r+ζ*𝟘 = r'+ζ'*𝟘 at e
    rw [mul_zero,mul_zero,add_zero,add_zero] at e
    exact e
  · intro h
    rw [h]
    apply Prod.ext
    · change r'+ζ*𝟘 = r'+ζ'*𝟘
      rw [mul_zero,mul_zero]
    · rfl

theorem offset_exchange (out back offset δ : F) :
    (out+offset,back + -offset) = ((out + -δ)+(offset+δ),(back+δ) + -(offset+δ)) := by
  apply Prod.ext
  · rw [add_add_add_comm,neg_add_cancel,add_zero]
  · change back + -offset = (back+δ) + -(offset+δ)
    rw [neg_add,add_comm (-offset) (-δ),add_assoc back δ,← add_assoc δ (-δ),add_neg_cancel,zero_add]

theorem roundtrip_ambiguity (out back δ : F) (ho : 𝟘 ≤ δ) (hb : δ ≤ out) (hr : 𝟘 ≤ back) (hp : 𝟘 < δ) :
    𝟘 ≤ out + -δ ∧ 𝟘 ≤ back+δ ∧ (out + -δ)+(back+δ) = out+back ∧ out + -δ < out := by
  have h := TreeR.add_le_add_right (-δ) hb
  rw [add_neg_cancel] at h
  have ht := TreeR.add_le_add hr ho
  rw [add_zero] at ht
  refine ⟨h,ht,by rw [add_add_add_comm,neg_add_cancel,add_zero],?_⟩
  have he := TreeR.add_lt_add_right (-δ) hp
  rw [zero_add,add_neg_cancel] at he
  have h' := TreeR.add_lt_add_right out he
  rwa [zero_add,add_comm (-δ) out] at h'

end CNNA.EchoAmbiguityNative
