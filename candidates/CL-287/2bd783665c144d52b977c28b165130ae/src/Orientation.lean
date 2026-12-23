import Aperture

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit ListOps
open CNNA.TwinMirror CNNA.MirrorReadout CNNA.Recombination CNNA.MirrorVisibility CNNA.Aperture CNNA.MirrorOverlap
namespace CNNA.Orientation

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "D" => r173RotationNorm
local notation "M" => r173RotationMul
local notation "I" => r173RotationInv
local notation "U" => r173RotationOne
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "R" => nativeOutletSurvival

def otherMixer : C := (half,half)
theorem otherMixer_unit : r173RotationUnit otherMixer := by
    change half*half+half*half = 𝟙
    rw [half_sq,c109_half_double]

variable (p : N)

def otherRead {n : TreeN} (j : Slot n) (x : H p) :=
    gate p j (l₂ j) (r₂ j) otherMixer (gate p j (l₁ j) (r₁ j) mixer x)

theorem other_read {n : TreeN} (j : Slot n) (x : H p) :
        left p j (otherRead p j x) = plusOut (left p j x) (I (right p j x)) ∧
        D (right p j (otherRead p j x)) = D (minusOut (left p j x) (I (right p j x))) := by
    let y := gate p j (l₁ j) (r₁ j) mixer x
    have h₁ := gate_read p j (lr₁ j) mixer x
    rw [mixer_read] at h₁
    have h₂ := gate_read p j (lr₄ j) otherMixer y
    rw [gate_off p j (lr₁ j) (Ne.symm (ldiff j)) (lr₃ j) mixer mixer_unit x,
        gate_off p j (lr₁ j) (Ne.symm (lr₂ j)) (Ne.symm (rdiff j)) mixer mixer_unit x] at h₂
    have ha := congrArg Prod.fst h₁
    have hb := congrArg Prod.snd h₁
    have hc := congrArg Prod.fst h₂
    have hd := congrArg Prod.snd h₂
    have h₃ := gate_off p j (lr₄ j) (ldiff j) (lr₂ j) otherMixer otherMixer_unit y
    have h₄ := gate_off p j (lr₄ j) (Ne.symm (lr₃ j)) (rdiff j) otherMixer otherMixer_unit y
    unfold otherRead
    change left p j (gate p j (l₂ j) (r₂ j) otherMixer y) = _ ∧ D (right p j (gate p j (l₂ j) (r₂ j) otherMixer y)) = _
    constructor
    · apply Prod.ext
      · exact h₃.trans ha
      · change coord p j (l₂ j) (gate p j (l₂ j) (r₂ j) otherMixer y) = half*(coord p j (l₂ j) x+ -(coord p j (r₂ j) x))
        rw [left_distrib,mul_neg]
        exact hc
    · have h : right p j (gate p j (l₂ j) (r₂ j) otherMixer y) =
            ((minusOut (left p j x) (I (right p j x))).1,-(minusOut (left p j x) (I (right p j x))).2) := by
          apply Prod.ext
          · exact h₄.trans hb
          · unfold minusOut
            change coord p j (r₂ j) (gate p j (l₂ j) (r₂ j) otherMixer y) =
                -(half*(-(coord p j (r₂ j) x)+ -(coord p j (l₂ j) x)))
            rw [left_distrib,mul_neg,mul_neg,neg_add,neg_neg,neg_neg,add_comm]
            exact hd
      rw [h]
      change _ + (-_)*(-_) = _
      rw [r67C_id7]; rfl

theorem other_pair {n : TreeN} (j : Slot n) (x y : H p) :
        omegaHaarCompletion_pair p (otherRead p j x) (otherRead p j y) = omegaHaarCompletion_pair p x y := by
    unfold otherRead gate
    rw [r174AmbientRotation_pair p _ _ _ _ (frame p j (lr₄ j)) otherMixer otherMixer_unit,
        r174AmbientRotation_pair p _ _ _ _ (frame p j (lr₁ j)) mixer mixer_unit]

theorem other_cross {n : TreeN} (j i : Slot n) (hd : age j ≠ age i) (x : H p) :
        left p j (otherRead p i x) = left p j x ∧ right p j (otherRead p i x) = right p j x := by
    have h (e : Child (r248Arity width)) : coord p j e (otherRead p i x) = coord p j e x := by
        unfold otherRead
        rw [gate_cross p j i e (lr₄ i) hd otherMixer otherMixer_unit,
            gate_cross p j i e (lr₁ i) hd mixer mixer_unit]
    exact ⟨Prod.ext (h (l₁ j)) (h (l₂ j)),Prod.ext (h (r₁ j)) (h (r₂ j))⟩

theorem conjugate_input (b : TreeN) (z : C) (hz : r173RotationUnit z) {n : TreeN} (j : Slot n) :
        left p j (state p b z n) = I (right p j (state p b z n)) := by
    rw [left_read,right_read]
    change leftRead p b z half j = I (rightRead p b z half j)
    rw [actual_left p b z half hz,actual_right p b z half hz,mirror_turn,conj_scale]
    unfold r173RotationInv
    dsimp only
    rw [neg_neg]

theorem conjugate_dark (b : TreeN) (z : C) (hz : r173RotationUnit z) {n : TreeN} (j : Slot n) :
        D (right p j (otherRead p j (state p b z n))) = 𝟘 := by
    rw [(other_read p j _).2,← conjugate_input p b z hz j]
    unfold minusOut r173RotationNorm
    rw [add_neg_cancel,add_neg_cancel,mul_zero,zero_mul,add_zero]

theorem one_aligned (b : TreeN) (z : C) (hz : r173RotationUnit z) :
        phaseRead b z U (full (s o)) = 𝟙+ -((R b+R b)*(z.2*z.2)) := by
    unfold phaseRead
    rw [r173Rotation_mul_comm U,r173Rotation_mul_one,full_overlap,CNNA.MirrorOverlap.overlap_exact]
    unfold outletFiniteMoment sumPower
    change (cadd (M (creal (𝟙+ -R b)) (cadd U czero))
        (M (creal (cl104Pow (R b) (s o))) (csq (outletPhase U z (s o))))).1 = _
    rw [cl104_pow_succ]
    have hphase : outletPhase U z (s o) = z := by
        unfold outletPhase
        rw [r240_power_succ,r173Rotation_mul_comm U,r173Rotation_mul_one]
        change M z U = z
        exact r173Rotation_mul_one z
    rw [hphase]
    change z.1*z.1+z.2*z.2 = 𝟙 at hz
    have hs : (csq z).1 = 𝟙+ -(z.2*z.2+z.2*z.2) := by
        change z.1*z.1+ -(z.2*z.2) = _
        rw [← hz,neg_add,← add_assoc,add_assoc (z.1*z.1),add_neg_cancel,add_zero]
    have h1 : M (creal (𝟙+ -R b)) (cadd U czero) = creal (𝟙+ -R b) := by
        change M (creal (𝟙+ -R b)) U = _
        exact r173Rotation_mul_one _
    rw [h1]
    change (𝟙+ -R b)+(M (creal (R b*𝟙)) (csq z)).1 = _
    rw [mul_one,creal_scale]
    change (𝟙+ -R b)+R b*(csq z).1 = _
    rw [hs]
    let X := PE.var o
    let Y := PE.var (s o)
    exact polyCheck_sound (lookup [R b,z.2*z.2]) (show polyCheck
        ((PE.one+ -X)+X*(PE.one+ -(Y+Y))) (PE.one+ -((X+X)*Y)) = true from by decide +kernel)


def otherMask {n : TreeN} (x : H p) : List (Slot n) → H p
    | [] => x
    | j::js => otherRead p j (otherMask x js)

theorem other_mask_off {n : TreeN} (x : H p) (L : List (Slot n)) (j : Slot n)
        (hd : ∀ i, i ∈ L → age j ≠ age i) :
        left p j (otherMask p x L) = left p j x ∧ right p j (otherMask p x L) = right p j x := by
    induction L with
    | nil => exact ⟨rfl,rfl⟩
    | cons i is ih =>
        have h := other_cross p j i (hd i (List.mem_cons.mpr (.inl rfl))) (otherMask p x is)
        obtain ⟨hl,hr⟩ := ih (fun k hk => hd k (List.mem_cons.mpr (.inr hk)))
        exact ⟨h.1.trans hl,h.2.trans hr⟩

theorem other_mask_on {n : TreeN} (x : H p) (L : List (Slot n)) (j : Slot n)
        (hd : L.Pairwise (fun i k => age i ≠ age k)) (hj : j ∈ L) :
        left p j (otherMask p x L) = plusOut (left p j x) (I (right p j x)) ∧
        D (right p j (otherMask p x L)) = D (minusOut (left p j x) (I (right p j x))) := by
    induction L with
    | nil => exact False.elim (List.not_mem_nil hj)
    | cons i is ih =>
        obtain ⟨h₁,h₂⟩ := List.pairwise_cons.mp hd
        rcases List.mem_cons.mp hj with he|hm
        · subst i
          have h := other_read p j (otherMask p x is)
          obtain ⟨hl,hr⟩ := other_mask_off p x is j h₁
          rw [hl,hr] at h
          exact h
        · have h := other_cross p j i (Ne.symm (h₁ j hm)) (otherMask p x is)
          obtain ⟨hl,hr⟩ := ih h₂ hm
          exact ⟨h.1.trans hl,(congrArg D h.2).trans hr⟩

theorem other_mask_pair {n : TreeN} (x y : H p) (L : List (Slot n)) :
        omegaHaarCompletion_pair p (otherMask p x L) (otherMask p y L) = omegaHaarCompletion_pair p x y := by
    induction L with
    | nil => rfl
    | cons j js ih => rw [otherMask,otherMask,other_pair,ih]

theorem other_mask_dark (b : TreeN) (z : C) (hz : r173RotationUnit z) {n : TreeN}
        (L : List (Slot n)) (hd : L.Pairwise (fun i j => age i ≠ age j)) :
        sumRL L (fun j => D (right p j (otherMask p (state p b z n) L))) = 𝟘 := by
    apply sumRL_eq_zero
    intro j hj
    rw [(other_mask_on p _ L j hd (mem_of_InL hj)).2,← conjugate_input p b z hz j]
    unfold minusOut r173RotationNorm
    rw [add_neg_cancel,add_neg_cancel,mul_zero,zero_mul,add_zero]

theorem other_mask_bright (b : TreeN) (z : C) (hz : r173RotationUnit z) {n : TreeN}
        (L : List (Slot n)) (hd : L.Pairwise (fun i j => age i ≠ age j)) :
        sumRL L (fun j => D (left p j (otherMask p (state p b z n) L))) = totalMass b L := by
    apply sumRL_congr
    intro j hj
    rw [(other_mask_on p _ L j hd (mem_of_InL hj)).1,← conjugate_input p b z hz j]
    have h := mix_total (left p j (state p b z n)) (left p j (state p b z n))
    have he : D (minusOut (left p j (state p b z n)) (left p j (state p b z n))) = 𝟘 := by
        unfold minusOut r173RotationNorm
        rw [add_neg_cancel,add_neg_cancel,mul_zero,zero_mul,add_zero]
    rw [he,add_zero,left_read] at h
    change D (plusOut (leftRead p b z half j) (leftRead p b z half j)) = D (leftRead p b z half j)+D (leftRead p b z half j) at h
    rw [left_read]
    change D (plusOut (leftRead p b z half j) (leftRead p b z half j)) = _
    rw [h,(actual_norms p b z half hz j).1,half_sq,← left_distrib,c109_half_double,mul_one]

theorem strict_aligned (b : TreeN) (z : C) (hz : r173RotationUnit z)
        (hR : 𝟘 < R b) (hi : 𝟘 < z.2*z.2) : phaseRead b z U (full (s o)) < 𝟙 := by
    rw [one_aligned b z hz]
    have hR' := TreeR.add_lt_add_right (R b) hR
    rw [zero_add] at hR'
    have h := TreeR.mul_pos (TreeR.lt_trans hR hR') hi
    have hh := TreeR.add_lt_add_right (-( (R b+R b)*(z.2*z.2))) h
    rw [zero_add,add_neg_cancel] at hh
    have h' := TreeR.add_lt_add_right (𝟙 : F) hh
    rw [zero_add,add_comm] at h'
    exact h'

end CNNA.Orientation

