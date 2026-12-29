import Phase3_0269.HeldRefinement
import Phase3_0269.QuietTerminal
import Phase3_0209.PairLLPO

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.JointStep CNNA.SixArmBudget CNNA.HeldTurns CNNA.HeldBudget

namespace CNNA.D2AnglePair

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "G" => r173RotationUnit
local notation "M" => r173RotationMul
local notation "I" => r173RotationInv
local notation "U" => r173RotationOne
local notation "D" => r173RotationNorm
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ

def chord (z : C) : F := D (csub U z)

theorem chord_nonneg (z : C) : 𝟘 ≤ chord z := norm_nonneg _

theorem chord_linear (z : C) (hz : G z) : chord z = (𝟙+𝟙) + -((𝟙+𝟙)*z.1) := by
    let X := PE.var o
    let Y := PE.var (s o)
    let T := PE.one+PE.one
    have h : chord z = (𝟙+𝟙) + -((𝟙+𝟙)*z.1) + (D z + -𝟙) := by
        change (𝟙+ -z.1)*(𝟙+ -z.1)+(𝟘+ -z.2)*(𝟘+ -z.2) = _
        exact polyCheck_sound (lookup [z.1,z.2]) (show polyCheck
            ((PE.one + -X)*(PE.one + -X)+(PE.zero + -Y)*(PE.zero + -Y))
            (T + -(T*X)+(X*X+Y*Y + -PE.one)) = true from by decide +kernel)
    rw [show D z = 𝟙 from hz,add_neg_cancel,add_zero] at h
    exact h

theorem undo (w z : C) (hw : G w) : M (I w) (M w z) = z := by
    rw [← r173Rotation_mul_assoc,r173Rotation_mul_comm (I w) w,r173Rotation_mul_inv w hw,
        r173Rotation_mul_comm U z,r173Rotation_mul_one]

theorem undo_rev (w z : C) (hw : G w) : M w (M (I w) z) = z := by
    rw [← r173Rotation_mul_assoc,r173Rotation_mul_inv w hw,r173Rotation_mul_comm U z,r173Rotation_mul_one]

def relative (w z : C) : C := M (I w) z

theorem split_pair (w a b : C) (hw : G w) (ha : G a) (h : M a b = M w w) :
        let k := relative w a
        G k ∧ a = M w k ∧ b = M w (I k) := by
    intro k
    have hk : G k := r173Rotation_mul_unit _ _ (r173Rotation_inv_unit w hw) ha
    have hka : M w k = a := undo_rev w a hw
    have hkb : M k b = w := by
        change M (M (I w) a) b = w
        rw [r173Rotation_mul_assoc,h,undo w w hw]
    have hb := congrArg (M (I k)) hkb
    rw [undo k b hk,r173Rotation_mul_comm (I k) w] at hb
    exact ⟨hk,hka.symm,hb⟩

theorem pair_excess (w a b : C) (hw : G w) (ha : G a) (hb : G b)
        (h : M a b = M w w) :
        chord a+chord b = chord w+chord w+(w.1+w.1)*chord (relative w a) := by
    let k := relative w a
    obtain ⟨hk,hka,hkb⟩ := split_pair w a b hw ha h
    change chord a+chord b = chord w+chord w+(w.1+w.1)*chord k
    rw [chord_linear a ha,chord_linear b hb,chord_linear w hw,chord_linear k hk]
    rw [hka,hkb]
    let A := PE.var o
    let B := PE.var (s o)
    let X := PE.var (s (s o))
    let Y := PE.var (s (s (s o)))
    let T := PE.one+PE.one
    change (𝟙+𝟙) + -((𝟙+𝟙)*(w.1*k.1 + -(w.2*k.2))) +
        ((𝟙+𝟙) + -((𝟙+𝟙)*(w.1*k.1 + -(w.2*(-k.2))))) = _
    exact polyCheck_sound (lookup [w.1,w.2,k.1,k.2]) (show polyCheck
        (T + -(T*(A*X + -(B*Y))) + (T + -(T*(A*X + -(B*(-Y))))))
        ((T + -(T*A))+(T + -(T*A))+(A+A)*(T + -(T*X))) = true from by decide +kernel)

theorem pair_min (w a b : C) (hw : G w) (ha : G a) (hb : G b)
        (h : M a b = M w w) (hr : 𝟘 ≤ w.1) : chord w+chord w ≤ chord a+chord b := by
    rw [pair_excess w a b hw ha hb h]
    have hn := c109_mul_nonneg (c109_add_nonneg hr hr) (chord_nonneg (relative w a))
    have ht := TreeR.add_le_add_left (chord w+chord w) hn
    rwa [add_zero] at ht

theorem root_unit (z w : C) (hz : G z) (h : M w w = z) : G w := by
    have he := congrArg D h
    rw [r173Rotation_norm_mul,show D z = 𝟙 from hz] at he
    apply r83C_nonneg_square_root_unique (D w) 𝟙 (norm_nonneg w) (TreeR.le_of_lt TreeR.zero_lt_one)
    rwa [mul_one]

theorem directed_root (z : C) (hz : G z) (h : 𝟘 ≤ z.2 ∨ z.2 ≤ 𝟘) :
        ∃ w : C, G w ∧ M w w = z ∧ 𝟘 ≤ w.1 := by
    rcases h with hp|hn
    · have he := r87C_upper_root z hp
      exact ⟨_,root_unit z _ hz he,he,r86D_upperCandidate_re_nonneg z⟩
    · have he := r87C_lower_root z hn
      exact ⟨_,root_unit z _ hz he,he,r86D_upperCandidate_re_nonneg z⟩

theorem signed_pair_min (z : C) (hz : G z) (h : 𝟘 ≤ z.2 ∨ z.2 ≤ 𝟘) :
        ∃ w : C, G w ∧ M w w = z ∧
          ∀ a b : C, G a → G b → M a b = z → chord w+chord w ≤ chord a+chord b := by
    obtain ⟨w,hw,he,hr⟩ := directed_root z hz h
    refine ⟨w,hw,he,?_⟩
    intro a b ha hb hab
    exact pair_min w a b hw ha hb (hab.trans he.symm) hr

theorem common_chord (u z : C) (hu : G u) : D (csub u (M u z)) = chord z := by
    have he : csub u (M u z) = M u (csub U z) := by
      change cadd u (cneg (M u z)) = M u (cadd U (cneg z))
      rw [cmul_add,cmul_neg,r173Rotation_mul_one]
    rw [he,r173Rotation_norm_mul,show D u = 𝟙 from hu,one_mul]
    rfl

def pairStream (u a b : C) : TreeN → C
    | [] => M u a
    | _::_ => M u b

theorem pair_stream_unit (u a b : C) (hu : G u) (ha : G a) (hb : G b) (n : TreeN) :
        G (pairStream u a b n) := by
    cases n with
    | nil => exact r173Rotation_mul_unit _ _ hu ha
    | cons h n => exact r173Rotation_mul_unit _ _ hu hb

theorem pair_stream_chord (u a b : C) (hu : G u) :
        chordSum u (pairStream u a b) (s (s o)) = chord a+chord b := by
    change D (csub u (M u b)) + (D (csub u (M u a)) + 𝟘) = _
    rw [add_zero,common_chord u b hu,common_chord u a hu,add_comm]

theorem pair_stream_reaches (u x a b w : C) (he : M a b = M w w) :
        desired x (pairStream u a b) (s (s o)) = desired x (pairStream u w w) (s (s o)) := by
    change M (M u b) (M (M u a) x) = M (M u w) (M (M u w) x)
    rw [← r173Rotation_mul_assoc (M u b) (M u a) x,
        ← r173Rotation_mul_assoc (M u w) (M u w) x,
        c106_mul_four u b u a,c106_mul_four u w u w,r173Rotation_mul_comm b a,he]

theorem bank_pair_min (p : OmegaNode o) (c : CNNA.SixArm.Site) (b : TreeN) (u x a d w : C)
        (hu : G u) (ha : G a) (hd : G d) (hw : G w) (he : M a d = M w w) (hr : 𝟘 ≤ w.1) :
        let n := s (s o)
        let v := pairStream u a d
        let t := pairStream u w w
        CNNA.SixArm.bank p c (CNNA.SixArm.path p c b u (prepare p c b u x v n) n) =
          CNNA.SixArm.bank p c (CNNA.SixArm.path p c b u (prepare p c b u x t n) n) ∧
        inputPrefix (CNNA.SixArm.inlet p c (prepare p c b u x t n)) n ≤
          inputPrefix (CNNA.SixArm.inlet p c (prepare p c b u x v n)) n := by
    dsimp only
    constructor
    · rw [bank_reaches p c b u x _ _ _ hu (TreeN.le_refl _),
          bank_reaches p c b u x _ _ _ hu (TreeN.le_refl _)]
      exact pair_stream_reaches u x a d w he
    · have h₁ := CNNA.HeldRefinement.actual_cost_split p c b u x (pairStream u w w) (s (s o)) hu (pair_stream_unit u w w hu hw hw)
      have h₂ := CNNA.HeldRefinement.actual_cost_split p c b u x (pairStream u a d) (s (s o)) hu (pair_stream_unit u a d hu ha hd)
      dsimp only at h₁ h₂
      rw [h₁,h₂]
      apply TreeR.add_le_add_left
      have h₃ := pair_min w a d hw ha hd he hr
      rw [← pair_stream_chord u w w hu,← pair_stream_chord u a d hu] at h₃
      have h₄ := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt (native_outlet_amplitude_pos b)) h₃
      have h₅ := TreeR.mul_le_mul_of_nonneg_left (CNNA.HeldRefinement.recip_nonneg b) h₄
      have h₆ := TreeR.mul_le_mul_of_nonneg_left (norm_nonneg x) h₅
      rw [mul_comm (D x),mul_comm (D x)] at h₆
      exact h₆

def WeakSign : Prop := ∀ x : F, 𝟘 ≤ x ∨ x ≤ 𝟘

def PrincipalPairRoot : Prop := ∀ z : C, G z → ∃ w : C, G w ∧ M w w = z ∧ 𝟘 ≤ w.1

theorem principal_of_weak_sign (h : WeakSign) : PrincipalPairRoot :=
    fun z hz => directed_root z hz (h z.2)

theorem weak_sign_of_principal (H : PrincipalPairRoot) : WeakSign := by
    intro x
    let v : C := (-𝟙,x)
    have hp : 𝟘 < D v := by
      change 𝟘 < (-𝟙:F)*(-𝟙)+x*x
      rw [neg_mul_neg,one_mul,add_comm]
      exact c109_pos_add (c109_mul_self_nonneg x) TreeR.zero_lt_one
    obtain ⟨k,hk,_,hu⟩ := CNNA.QuietTerminal.normalize v hp
    let z := M (creal k) v
    obtain ⟨w,_,he,hr⟩ := H z hu
    have hz : z = (-k,k*x) := by
      unfold z v
      rw [creal_scale]
      change (k*(-𝟙),k*x) = (-k,k*x)
      rw [mul_neg,mul_one]
    have hre : w.1*w.1 + -(w.2*w.2) = -k := by
      rw [hz] at he
      exact congrArg Prod.fst he
    have him : w.2*w.1+w.1*w.2 = k*x := by
      rw [hz] at he
      exact congrArg Prod.snd he
    have hneg : -k < 𝟘 := by
      have hs := TreeR.add_lt_add_right (-k) hk
      rwa [zero_add,add_neg_cancel] at hs
    have hy : 𝟘 < w.2*w.2 := by
      have ht : w.1*w.1 + -(w.2*w.2) < 𝟘 := by rwa [hre]
      have hn := TreeR.add_lt_add_right (w.2*w.2) ht
      rw [add_assoc,neg_add_cancel,add_zero,zero_add] at hn
      exact TreeR.lt_of_le_of_lt (c109_mul_self_nonneg _) hn
    have ha : RApart w.2 𝟘 := TreeR.apart_of_apart_mul_left (y:=w.2) (Or.inr hy)
    rcases ha with hl|hh
    · apply Or.inr
      apply TreeR.le_of_not_lt
      intro hx
      have hm := TreeR.mul_le_mul_of_nonneg_left hr (TreeR.le_of_lt hl)
      rw [mul_zero] at hm
      have hc := TreeR.add_le_add hm hm
      rw [zero_add] at hc
      rw [mul_comm w.2 w.1] at him
      rw [him] at hc
      exact TreeR.not_lt_of_le hc (TreeR.mul_pos hk hx)
    · apply Or.inl
      apply TreeR.le_of_not_lt
      intro hx
      have hm := c109_mul_nonneg hr (TreeR.le_of_lt hh)
      have hc := c109_add_nonneg hm hm
      rw [mul_comm w.2 w.1] at him
      rw [him] at hc
      have ht := TreeR.mul_lt_mul_of_pos_left hk hx
      rw [mul_zero] at ht
      exact TreeR.not_lt_of_le hc ht

theorem principal_iff_weak_sign : PrincipalPairRoot ↔ WeakSign :=
    ⟨weak_sign_of_principal,principal_of_weak_sign⟩

theorem weak_sign_total (H : WeakSign) (x y : F) : x ≤ y ∨ y ≤ x := by
    rcases H (x + -y) with hp|hn
    · exact Or.inr (c109_le_of_sub_nonneg hp)
    · apply Or.inl
      apply c109_le_of_sub_nonneg
      have h := TreeR.neg_le_neg hn
      rwa [neg_zero,neg_add,neg_neg,add_comm] at h

theorem weak_sign_zero_product (H : WeakSign) : TreeR.ZeroProductDisjunction QStar := by
    intro x y he
    have hz : (x*x)*(y*y) = 𝟘 := by
      rw [mul_mul_mul_comm x x y y,he,zero_mul]
    rcases weak_sign_total H (x*x) (y*y) with hl|hr
    · apply Or.inl
      have hh := TreeR.mul_le_mul_of_nonneg_left (c109_mul_self_nonneg x) hl
      rw [hz] at hh
      have h₀ := TreeR.le_antisymm hh (c109_mul_self_nonneg (x*x))
      apply TreeR.eq_of_not_not_eq
      intro hn
      exact TreeR.mul_ne_zero' (TreeR.mul_ne_zero' hn hn) (TreeR.mul_ne_zero' hn hn) h₀
    · apply Or.inr
      have hh := TreeR.mul_le_mul_of_nonneg_left (c109_mul_self_nonneg y) hr
      rw [mul_comm (y*y) (x*x),hz] at hh
      have h₀ := TreeR.le_antisymm hh (c109_mul_self_nonneg (y*y))
      apply TreeR.eq_of_not_not_eq
      intro hn
      exact TreeR.mul_ne_zero' (TreeR.mul_ne_zero' hn hn) (TreeR.mul_ne_zero' hn hn) h₀

theorem principal_requires_pair_llpo (H : PrincipalPairRoot) : TreeR.CL43PairLLPO :=
    (TreeR.cl43_pair_llpo_zero_product (K := QStar)).mpr (weak_sign_zero_product (weak_sign_of_principal H))

theorem weak_sign_of_pair_llpo (H : TreeR.CL43PairLLPO) : WeakSign := by
    intro x
    let a := absR x
    have hz : (a+x)*(a + -x) = 𝟘 := by
      rw [r87C_idDiff,show a*a = x*x from r85D_absR_square x,add_neg_cancel]
    rcases (TreeR.cl43_pair_llpo_zero_product (K := QStar)).mp H _ _ hz with hp|hn
    · apply Or.inr
      have he := congrArg (fun t : F => t + -x) hp
      rw [add_assoc,add_neg_cancel,add_zero,zero_add] at he
      have h : 𝟘 ≤ -x := by rw [← he]; exact absR_nonneg x
      have h' := TreeR.neg_le_neg h
      rwa [neg_neg,neg_zero] at h'
    · apply Or.inl
      have he := congrArg (fun t : F => t+x) hn
      rw [add_assoc,neg_add_cancel,add_zero,zero_add] at he
      rw [← he]
      exact absR_nonneg x

theorem principal_iff_pair_llpo : PrincipalPairRoot ↔ TreeR.CL43PairLLPO :=
    ⟨principal_requires_pair_llpo,fun h => principal_of_weak_sign (weak_sign_of_pair_llpo h)⟩

end CNNA.D2AnglePair
