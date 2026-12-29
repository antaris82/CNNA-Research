import D2Scale

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.JointStep CNNA.SixArmBudget CNNA.InletMotion CNNA.ExteriorChoice
open CNNA.HeldTurns CNNA.HeldBudget CNNA.SeriesD2Scale

namespace CNNA.SeriesD2Relative

set_option maxHeartbeats 600000

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "D" => r173RotationNorm
local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "a" => cl104A
local notation "L" => scaleArity
local notation "T" => EarlyInlet.scaledTime
local infix:50 " ≤ₚ " => TreeN.PathLE

def den (b : TreeN) : F := L b * (cl104Beta b * cl104Beta b)

def back (b : TreeN) : F := ofQ (c109T b*c109T b) * recip b

def relative (u : C) (v : TreeN → TreeN → C) (n : TreeN → TreeN) (b : TreeN) : F :=
    recip b * (natR (n b) * baseCost b) + recip b * (a b * chordSum u (v b) (n b))

def work (u : C) (v : TreeN → TreeN → C) (n : TreeN → TreeN) (b : TreeN) : F :=
    L b * chordSum u (v b) (n b)

def bare (n : TreeN → TreeN) (b : TreeN) : F := T b (n b) * (rate b * rate b)

theorem realize (p : N) (c : SixArm.Site) (u x : C) (v : TreeN → TreeN → C)
        (n : TreeN → TreeN) (hu : r173RotationUnit u) (hv : ∀ b j, r173RotationUnit (v b j))
        (b : TreeN) :
        cost p c b u x (v b) (n b) = relative u v n b * D x := by
    have h := HeldRefinement.actual_cost_split p c b u x (v b) (n b) hu (hv b)
    dsimp only at h
    unfold cost relative
    rw [right_distrib]
    exact h

theorem normalize (u : C) (v : TreeN → TreeN → C) (n : TreeN → TreeN) (b : TreeN) :
        den b * relative u v n b = bare n b + a b * work u v n b := by
    unfold den relative bare work
    rw [mul_assoc (L b),left_distrib,← mul_assoc (cl104Beta b * cl104Beta b),
        ← mul_assoc (cl104Beta b * cl104Beta b),recip_sq,one_mul,one_mul,
        left_distrib,base_scale,mul_left_comm (L b) (a b)]

theorem cancel_den (b : TreeN) : den b * back b = 𝟙 := by
    unfold den back scaleArity
    rw [mul_mul_mul_comm (ofQ (r249P b*r249P b)) (cl104Beta b * cl104Beta b)
        (ofQ (c109T b*c109T b)),recip_sq,mul_one,← ofQ_mul,width_inverse,ofQ_one]

theorem den_limit : ConvergesTo den (ofQ sixteenQ) := by
    have h : den = fun b => L b * (𝟙 + -nativeOutletSurvival b) := by
        funext b
        rw [den,cl104_beta_sq_rational,native_outlet_emission_factor]
    rw [h]
    exact native_scaled_emission_limit

theorem den_lower : ∃ j, ∀ b, j ≤ₚ b → 𝟙 ≤ den b := by
    obtain ⟨j,hj⟩ := eventual_scaled_emission_lower
    refine ⟨j,?_⟩
    intro b hb
    unfold den scaleArity
    rw [cl104_beta_sq_rational,← ofQ_mul,← ofQ_one]
    exact ofQ_le_ofQ (hj b hb)

theorem back_nonneg (b : TreeN) : 𝟘 ≤ back b := by
    unfold back
    rw [ofQ_mul]
    exact c109_mul_nonneg (c109_mul_self_nonneg _) (HeldRefinement.recip_nonneg b)

theorem back_limit : ConvergesTo back (ofQ (inv sixteenQ)) := by
    let r : F := ofQ (inv sixteenQ)
    have hq : (𝟘 : QStar) < sixteenQ := TOField.mul_pos (TOField.mul_pos c109_two_pos c109_two_pos)
        (TOField.mul_pos c109_two_pos c109_two_pos)
    have hr : ofQ sixteenQ * r = 𝟙 := by
        unfold r
        rw [← ofQ_mul,TField.mul_inv_cancel _ (fun h => TOField.ne_of_lt hq h.symm),ofQ_one]
    have h := TreeR.converges_add (omegaRealConverges_constant (𝟙 : F))
        (TreeR.converges_neg (TreeR.converges_mul den_limit (omegaRealConverges_constant r)))
    rw [hr,add_neg_cancel] at h
    have hz : ConvergesTo (fun b => back b + -r) 𝟘 := by
        intro k
        obtain ⟨j,hj⟩ := den_lower
        obtain ⟨m,hm⟩ := h k
        refine ⟨TreeN.maxN j m,?_⟩
        intro b hb
        have hle := TreeR.mul_le_mul_of_nonneg_left (back_nonneg b)
            (hj b (TreeN.le_of_maxN_le_left hb))
        rw [mul_one,mul_comm (back b),cancel_den] at hle
        have hc : RClose (back b) 𝟘 (𝟙 : QStar) := by
            apply (TreeR.rclose_zero_iff _ _).2
            rw [ofQ_one]
            refine ⟨hle,?_⟩
            rw [add_comm]
            have hn := TreeR.neg_le_neg (back_nonneg b)
            rw [neg_zero] at hn
            have hd := TreeR.le_trans hn (TreeR.le_of_lt TreeR.zero_lt_one)
            change (𝟙+ -(-back b)).RNonneg at hd
            rwa [neg_neg] at hd
        have ht := TreeR.rclose_mul_zero hc (hm b (TreeN.le_of_maxN_le_right hb))
        change RClose (back b * (𝟙 + -(den b * r))) 𝟘 (𝟙 * eps k : QStar) at ht
        rw [one_mul,left_distrib,mul_one,mul_neg,← mul_assoc,
            mul_comm (back b) (den b),cancel_den,one_mul] at ht
        exact ht
    have hc := TreeR.converges_add hz (omegaRealConverges_constant r)
    simp only [add_assoc,neg_add_cancel,add_zero,zero_add] at hc
    exact hc

theorem bare_limit (n : TreeN → TreeN) (τ : F) (ht : ConvergesTo (fun b => T b (n b)) τ) :
        ConvergesTo (bare n) (τ * (oct * oct)) :=
    TreeR.converges_mul ht (TreeR.converges_mul rate_limit rate_limit)

theorem relative_limit (u : C) (v : TreeN → TreeN → C) (n : TreeN → TreeN) (τ σ : F)
        (ht : ConvergesTo (fun b => T b (n b)) τ) (hs : ConvergesTo (work u v n) σ) :
        ConvergesTo (relative u v n) (ofQ (inv sixteenQ) * (τ * (oct * oct) + σ)) := by
    have h := TreeR.converges_mul back_limit (TreeR.converges_add (bare_limit n τ ht)
        (TreeR.converges_mul amplitude_limit hs))
    rw [one_mul] at h
    have he : relative u v n = fun b => back b * (bare n b + a b * work u v n b) := by
        funext b
        rw [← normalize,← mul_assoc,mul_comm (back b),cancel_den,one_mul]
    rw [he]
    exact h

def Capped (f : TreeN → F) : Prop := ∃ K, ∀ b, f b ≤ K

private theorem from_tail (f : TreeN → F) (hf : ∀ b, 𝟘 ≤ f b) (j : TreeN)
        (K : F) (h : ∀ b, j ≤ₚ b → f b ≤ K) : Capped f := by
    induction j generalizing K with
    | nil => exact ⟨K,fun b => h b (TreeN.zero_le b)⟩
    | cons d j ih =>
        cases d
        have hk := TreeR.le_trans (hf (TreeN.succ j)) (h _ (TreeN.le_refl _))
        apply ih (f j + K)
        intro b hb
        rcases TreeN.eq_or_lt_of_le hb with e|e
        · rw [← e]
          have hm := TreeR.add_le_add_left (f j) hk
          rw [add_zero] at hm
          exact hm
        · have hm := TreeR.add_le_add_right K (hf j)
          rw [zero_add] at hm
          exact TreeR.le_trans (h b (TreeN.succ_le_of_lt e)) hm

private theorem cap_limit {f : TreeN → F} {x : F} (hf : ∀ b, 𝟘 ≤ f b)
        (h : ConvergesTo f x) : Capped f := by
    obtain ⟨j,hj⟩ := h o
    exact from_tail f hf j (x + ofQ (eps o)) (fun b hb => (hj b hb).1)

private theorem cap_mul {f g : TreeN → F} (hf : ∀ b, 𝟘 ≤ f b) (hg : ∀ b, 𝟘 ≤ g b)
        (h : Capped f) (j : Capped g) : Capped (fun b => f b * g b) := by
    obtain ⟨A,hA⟩ := h
    obtain ⟨B,hB⟩ := j
    refine ⟨A*B,?_⟩
    intro b
    have hu := TreeR.mul_le_mul_of_nonneg_left (hg b) (hA b)
    rw [mul_comm (g b),mul_comm (g b)] at hu
    exact TreeR.le_trans hu (TreeR.mul_le_mul_of_nonneg_left (TreeR.le_trans (hf b) (hA b)) (hB b))

private theorem cap_add {f g : TreeN → F} (h : Capped f) (j : Capped g) :
        Capped (fun b => f b + g b) := by
    obtain ⟨A,hA⟩ := h
    obtain ⟨B,hB⟩ := j
    exact ⟨A+B,fun b => TreeR.add_le_add (hA b) (hB b)⟩

private theorem chords_nn (u : C) (v : TreeN → C) (n : TreeN) :
        𝟘 ≤ chordSum u v n := by
    induction n with
    | nil => exact TreeR.le_refl _
    | cons d n ih => exact c109_add_nonneg (norm_nonneg (csub u (v n))) ih

private theorem width_nn (b : TreeN) : 𝟘 ≤ L b := by
    unfold scaleArity
    rw [ofQ_mul]
    exact c109_mul_self_nonneg _

private theorem amp_nn (b : TreeN) : 𝟘 ≤ a b :=
    TreeR.le_of_lt (native_outlet_amplitude_pos b)

private theorem bare_nn (n : TreeN → TreeN) (b : TreeN) : 𝟘 ≤ bare n b :=
    c109_mul_nonneg (EarlyInlet.time_nonneg b (n b)) (c109_mul_self_nonneg _)

private theorem work_nn (u : C) (v : TreeN → TreeN → C) (n : TreeN → TreeN) (b : TreeN) :
        𝟘 ≤ work u v n b :=
    c109_mul_nonneg (width_nn b) (chords_nn u (v b) (n b))

theorem relative_nn (u : C) (v : TreeN → TreeN → C) (n : TreeN → TreeN) (b : TreeN) :
        𝟘 ≤ relative u v n b := by
    have hn : (𝟘 : F) ≤ natR (n b) := by
        unfold natR
        rw [← ofQ_zero]
        exact ofQ_le_ofQ (TOField.natCast_nonneg _)
    have hr := HeldRefinement.recip_nonneg b
    exact c109_add_nonneg (c109_mul_nonneg hr (c109_mul_nonneg hn
        (c109_mul_self_nonneg (𝟙 + -a b)))) (c109_mul_nonneg hr
        (c109_mul_nonneg (amp_nn b) (chords_nn u (v b) (n b))))

theorem work_of_relative (u : C) (v : TreeN → TreeN → C) (n : TreeN → TreeN)
        (h : Capped (relative u v n)) : Capped (work u v n) := by
    have hd : ∀ b, 𝟘 ≤ den b := fun b =>
        c109_mul_nonneg (width_nn b) (c109_mul_self_nonneg _)
    obtain ⟨K,hK⟩ := cap_mul hd (relative_nn u v n) (cap_limit hd den_limit) h
    obtain ⟨j,hj⟩ := (TreeR.converges_add amplitude_limit amplitude_limit) o
    apply from_tail _ (work_nn u v n) j (K+K)
    intro b hb
    have hl := (hj b hb).2
    change (𝟙 : F)+𝟙 ≤ a b + a b + ofQ (eps o) at hl
    rw [eps_zero,ofQ_one] at hl
    have he := TreeR.add_le_add_right (-(𝟙 : F)) hl
    rw [add_assoc,add_neg_cancel,add_zero,add_assoc (a b + a b),add_neg_cancel,add_zero] at he
    have hu := TreeR.mul_le_mul_of_nonneg_left (work_nn u v n b) he
    rw [mul_one,left_distrib,mul_comm (work u v n b)] at hu
    have hm := TreeR.add_le_add_right (a b * work u v n b) (bare_nn n b)
    rw [zero_add,← normalize] at hm
    have ht := TreeR.le_trans hm (hK b)
    exact TreeR.le_trans hu (TreeR.add_le_add ht ht)

theorem bounded_iff (u : C) (v : TreeN → TreeN → C) (n : TreeN → TreeN) (τ : F)
        (ht : ConvergesTo (fun b => T b (n b)) τ) :
        Capped (relative u v n) ↔ Capped (work u v n) := by
    refine ⟨work_of_relative u v n,?_⟩
    intro hs
    have hw := cap_mul amp_nn (work_nn u v n) (cap_limit amp_nn amplitude_limit) hs
    have hf := cap_add (cap_limit (bare_nn n) (bare_limit n τ ht)) hw
    have he : relative u v n = fun b => back b * (bare n b + a b * work u v n b) := by
        funext b
        rw [← normalize,← mul_assoc,mul_comm (back b),cancel_den,one_mul]
    rw [he]
    exact cap_mul back_nonneg (fun b => c109_add_nonneg (bare_nn n b)
        (c109_mul_nonneg (amp_nn b) (work_nn u v n b))) (cap_limit back_nonneg back_limit) hf

end CNNA.SeriesD2Relative
