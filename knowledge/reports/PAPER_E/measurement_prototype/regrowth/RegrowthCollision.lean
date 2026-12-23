import RegrowthTape

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperEActivation
namespace CNNA.PaperERegeneration.Control
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => s o
local notation "d" => s u
local notation "t" => s d
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "Ready" => ffDRPPhaseReady
local notation "Rec" => ffDRPPhaseRecord
local notation "J" => c109Half
local notation "Q" => J*J
local notation "L" => J+Q
local notation "G" => (𝟙+𝟙:F)

def drive (i : Bool) : TreeN → F
  | [] => 𝟘
  | [_] => J
  | [_,_] => if i then L else 𝟙+Q
  | _::_::_::_ => 𝟙+J

private theorem jp : (𝟘:F) < J := c109_half_pos

private theorem qp : (𝟘:F) < Q := TreeR.mul_pos jp jp

private theorem twice : Q + Q = J := by rw [← left_distrib,c109_half_double,mul_one]

private theorem lt_half : J < (𝟙:F) := by
    have h := TreeR.add_lt_add_right J jp
    rwa [zero_add,c109_half_double] at h

private theorem quarter_lt : Q < J := by
    have h := TreeR.mul_lt_mul_of_pos_left jp lt_half
    rwa [mul_one] at h

theorem interior : (𝟘:F) < L ∧ L < 𝟙 := by
    have h := TreeR.add_lt_add_right J qp
    rw [zero_add,add_comm] at h
    have e := TreeR.add_lt_add_right J quarter_lt
    rw [c109_half_double,add_comm] at e
    exact ⟨TreeR.lt_trans jp h,e⟩

theorem increments :
    drive false o = 𝟘 ∧ drive true o = 𝟘 ∧
    drive false u = J ∧ drive true u = J ∧ J+J = 𝟙 ∧
    drive false d = drive false u + L ∧ drive true d = drive true u + Q ∧
    drive false t = drive false d + Q ∧ drive true t = drive true d + L ∧
    Q + L = 𝟙 ∧ 𝟘 < Q ∧ 𝟘 < J ∧ 𝟘 < L := by
    refine ⟨rfl,rfl,rfl,rfl,c109_half_double,?_,rfl,?_,?_,?_,qp,jp,interior.1⟩
    · change 𝟙+Q = J+(J+Q)
      rw [← add_assoc,c109_half_double]
    · change 𝟙+J = (𝟙+Q)+Q
      rw [add_assoc,twice]
    · change 𝟙+J = (J+Q)+(J+Q)
      rw [add_add_add_comm,c109_half_double,twice]
    · rw [add_left_comm,twice,c109_half_double]

variable (p : N) (g : FFLateralSite)

def run (i : Bool) (n : TreeN) := tape p g G 𝟙 G (drive i) n

private theorem dead {x : F} (h : x ≤ 𝟙) :
    fresh p g 𝟙 G x [] = Ready p g ∧
    fresh p g 𝟙 G x [Ready p g] = Ready p g := by
    have h₂ := TreeR.add_le_add_right (-𝟙) h
    rw [add_neg_cancel] at h₂
    have h₃ := TreeR.add_le_add h₂ h₂
    rw [add_zero] at h₃
    have h₄ : G * (x + -𝟙) ≤ 𝟘 := by rw [right_distrib,one_mul]; exact h₃
    simp only [fresh,mass,lamp_ready,zero_add,mul_one]
    exact ⟨contact_ready p g _ _ h₄,contact_ready p g _ _ h₄⟩

theorem initial (i : Bool) : run p g i u = [Ready p g] := by
    change fresh p g 𝟙 G J [] :: [] = _
    rw [(dead p g (TreeR.le_of_lt lt_half)).1]

def partialCell := contact p g G Q (Ready p g)

theorem second :
    run p g false d = [partialCell p g,Ready p g] ∧
    run p g true d = [Ready p g,Ready p g] ∧ lamp p g (partialCell p g) = L := by
    have h (i : Bool) : run p g i d =
        fresh p g 𝟙 G (drive i d) [Ready p g] :: [Ready p g] := by
        change fresh p g 𝟙 G (drive i d) (run p g i u) :: recoat p g G (run p g i u) = _
        rw [initial]
        change _ :: [renew p g G (Ready p g)] = _
        rw [renew_dark]
    rw [h,h]
    have e : response J = J :=
        r84C_clampR_fixed 𝟙 TOField.zero_le_one J (TreeR.le_of_lt jp) (TreeR.le_of_lt lt_half)
    refine ⟨?_,?_,?_⟩
    · change fresh p g 𝟙 G (𝟙+Q) [Ready p g] :: _ = _
      rw [fresh,mass,mass,lamp_ready,zero_add,zero_add,mul_one,add_right_comm,add_neg_cancel,zero_add]
      rfl
    · change fresh p g 𝟙 G L [Ready p g] :: _ = _
      rw [(dead p g (TreeR.le_of_lt interior.2)).2]
    · rw [partialCell,CNNA.DotActiveDetector.lamp_fresh,right_distrib,one_mul,twice,e,
        add_assoc,show (𝟙:F)+ -J = J by rw [← c109_half_double,add_assoc,add_neg_cancel,add_zero],
        left_distrib,mul_one]

theorem double_completion :
    run p g false t = [Ready p g,renew p g G (partialCell p g),Ready p g] ∧
    run p g true t = [Rec p g u,Ready p g,Ready p g] ∧
    Stored p g (renew p g G (partialCell p g)) ∧
    lamp p g (renew p g G (partialCell p g)) = 𝟙 ∧ lamp p g (Rec p g u) = 𝟙 := by
    obtain ⟨ha,hb,hc⟩ := second p g
    have h (i : Bool) : run p g i t =
        fresh p g 𝟙 G (𝟙+J) (run p g i d) :: recoat p g G (run p g i d) := rfl
    rw [h,h,ha,hb]
    have h₁ : 𝟙 ≤ G * lamp p g (partialCell p g) := by
        rw [hc,right_distrib,one_mul,add_add_add_comm,c109_half_double,twice]
        have e := TreeR.add_le_add_left (𝟙:F) (TreeR.le_of_lt jp)
        rwa [add_zero] at e
    have h₂ := saturated p g (live_contact p g G Q (ready_live p g)) h₁
    refine ⟨?_,?_,h₂.1,h₂.2,lamp_record p g u⟩
    · change fresh p g 𝟙 G (𝟙+J) [partialCell p g,Ready p g] ::
        [renew p g G (partialCell p g),renew p g G (Ready p g)] = _
      rw [renew_dark,fresh,mass,mass,mass,hc,lamp_ready,add_zero,add_zero,mul_one]
      have e : (𝟙+J:F) + -(L+𝟙) = -Q := by
          rw [add_comm L,neg_add,add_add_add_comm,add_neg_cancel,zero_add,
              neg_add,← add_assoc,add_neg_cancel,zero_add]
      rw [e,contact_ready p g G (-Q) (by
        rw [mul_neg,right_distrib,one_mul,twice]
        have r := TreeR.add_le_add_right (-J) (TreeR.le_of_lt jp)
        rwa [zero_add,add_neg_cancel] at r)]
    · change fresh p g 𝟙 G (𝟙+J) [Ready p g,Ready p g] ::
        [renew p g G (Ready p g),renew p g G (Ready p g)] = _
      rw [renew_dark,fresh,mass,mass,mass,lamp_ready,zero_add,zero_add,zero_add,mul_one,
          add_right_comm,add_neg_cancel,zero_add]
      rw [contact_fire p g G J (by rw [right_distrib,one_mul,c109_half_double];exact TreeR.le_refl _)]

end CNNA.PaperERegeneration.Control
