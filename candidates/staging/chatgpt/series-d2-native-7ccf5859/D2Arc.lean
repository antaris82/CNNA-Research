import AngleNames
import Phase3_0270.NativeEuler

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.D2AnglePair CNNA.D2AngleGlobal CNNA.D2AngleDyadic CNNA.D2AngleNames

namespace CNNA.SeriesD2Arc

set_option maxHeartbeats 600000

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "G" => r173RotationUnit
local notation "D" => r173RotationNorm
local notation "M" => r173RotationMul
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "two" => ((𝟙 : F)+𝟙)
local notation "four" => (two*two)
local notation "e2" => (PE.one+PE.one)
local notation "e4" => (e2*e2)
local notation "X" => (PE.var o)
local notation "Y" => (PE.var (s o))
local notation "E" => (fun k => (ofQ (eps k) : F))
local infix:50 " ≤ₚ " => TreeN.PathLE

private theorem inc {x y d : F} (h : 𝟘 ≤ d) (he : x+d=y) : x ≤ y := by
    have g := TreeR.add_le_add_left x h
    rwa [add_zero,he] at g

theorem halve_identity (z w : C) (hz : G z) (hw : G w) (he : M w w = z) :
        chord z + chord w*chord w = four*chord w := by
    rw [chord_linear z hz,chord_linear w hw,← he]
    have h : two + -(two*(w.1*w.1 + -(w.2*w.2))) +
            (two + -(two*w.1))*(two + -(two*w.1)) =
            four*(two + -(two*w.1)) + two*(D w + -𝟙) :=
        polyCheck_sound (lookup [w.1,w.2]) (show polyCheck
            (e2 + -(e2*(X*X + -(Y*Y))) + (e2 + -(e2*X))*(e2 + -(e2*X)))
            (e4*(e2 + -(e2*X)) + e2*((X*X+Y*Y) + -PE.one)) = true from by decide +kernel)
    rw [show D w = 𝟙 from hw,add_neg_cancel,mul_zero,add_zero] at h
    exact h

theorem halve_gap (z w : C) (hz : G z) (hw : G w) (he : M w w = z)
        (hp : 𝟘 ≤ z.1) (hq : 𝟘 ≤ w.1) :
        𝟘 ≤ chord z + -((two+𝟙)*chord w) := by
    have hk := c109_mul_nonneg (chord_nonneg w)
        (c109_add_nonneg hp (c109_mul_nonneg hq (chord_nonneg w)))
    have hh : chord z + -((two+𝟙)*chord w) =
            chord w*(z.1+w.1*chord w) + (two+chord w)*(D w + -𝟙) := by
        rw [chord_linear z hz,chord_linear w hw,← he]
        let A := X*X + -(Y*Y)
        let B := e2 + -(e2*X)
        exact polyCheck_sound (lookup [w.1,w.2]) (show polyCheck
            (e2 + -(e2*A) + -((e2+PE.one)*B))
            (B*(A+X*B) + (e2+B)*(X*X+Y*Y + -PE.one)) = true from by decide +kernel)
    rw [show D w=𝟙 from hw,add_neg_cancel,mul_zero,add_zero] at hh
    rwa [hh]

theorem square_bound (x y : F) (hx : 𝟘 ≤ x) (hy : 𝟘 ≤ y)
        (h : 𝟘 ≤ x + -((two+𝟙)*y)) :
        𝟘 ≤ x*x + -((four+four+𝟙)*(y*y)) := by
    have ho : (𝟘 : F) ≤ 𝟙 := TreeR.le_of_lt TreeR.zero_lt_one
    have ht := c109_add_nonneg ho ho
    have hh := c109_mul_nonneg h (c109_add_nonneg hx (c109_mul_nonneg (c109_add_nonneg ht ho) hy))
    have he : x*x + -((four+four+𝟙)*(y*y)) =
            (x + -((two+𝟙)*y))*(x+(two+𝟙)*y) :=
        polyCheck_sound (lookup [x,y]) (show polyCheck
            (X*X + -((e4+e4+PE.one)*(Y*Y)))
            ((X + -((e2+PE.one)*Y))*(X+(e2+PE.one)*Y)) = true from by decide +kernel)
    rwa [he]

theorem scalar_step (x y : F) (hx : 𝟘 ≤ x) (hy : 𝟘 ≤ y)
        (he : x+y*y=four*y) (h : 𝟘 ≤ x + -((two+𝟙)*y)) :
        x ≤ four*y ∧ four*y+four*(y*y) ≤ x+x*x ∧
        four*(y*y)+four*(y*y) ≤ x*x := by
    have h₀ := c109_mul_self_nonneg y
    have h₁ := square_bound x y hx hy h
    have h₂ : 𝟘 ≤ four*(y*y) := c109_mul_nonneg (c109_mul_self_nonneg two) h₀
    refine ⟨inc h₀ he,inc (c109_add_nonneg h₂ h₁) ?_,inc (c109_add_nonneg h₀ h₁) ?_⟩
    · rw [← he]
      exact polyCheck_sound (lookup [x,y]) (show polyCheck
          ((X+Y*Y)+e4*(Y*Y)+(e4*(Y*Y)+(X*X + -((e4+e4+PE.one)*(Y*Y)))))
          (X+X*X) = true from by decide +kernel)
    · exact polyCheck_sound (lookup [x,y]) (show polyCheck
          (e4*(Y*Y)+e4*(Y*Y)+(Y*Y+(X*X + -((e4+e4+PE.one)*(Y*Y)))))
          (X*X) = true from by decide +kernel)

def width (k : TreeN) : F := natR (CNNA.D2AngleDyadic.count (s k))

def delta (i : Bool) (z : C) (k : TreeN) : F := chord (rootAt i z (s k))

def energy (i : Bool) (z : C) (k : TreeN) : F :=
    width k * width k * delta i z k

def radius (i : Bool) (z : C) (k : TreeN) : F :=
    width k * width k * (delta i z k * delta i z k)

theorem weight_step (k : TreeN) :
        width (s k)*width (s k)=width k*width k*four := by
    have hh : width (s k)=width k+width k := by
        change (natR (CNNA.D2AngleDyadic.count (s k)+CNNA.D2AngleDyadic.count (s k)) : F) = _
        apply TreeR.natR_add
    rw [hh]
    exact polyCheck_sound (lookup [width k]) (show polyCheck
        ((X+X)*(X+X)) (X*X*e4) = true from by decide +kernel)

theorem bracket_step (i : Bool) (z : C) (hz : G z) (hs : 𝟘 ≤ ground i z (s o)) (k : TreeN) :
        energy i z k ≤ energy i z (s k) ∧
        energy i z (s k) + radius i z (s k) ≤ energy i z k + radius i z k ∧
        radius i z (s k) + radius i z (s k) ≤ radius i z k := by
    let a := rootAt i z (s k)
    let b := half i a
    obtain ⟨ha,hp,_⟩ := rootAt_spec i z hz hs (s k)
    obtain ⟨hb,he⟩ := half_square i a ha hp
    have h₀ : 𝟘 ≤ a.1 := half_re_nonneg i (rootAt i z k)
    have h₁ := halve_identity a b ha hb he
    have h₂ := halve_gap a b ha hb he h₀ (half_re_nonneg i a)
    obtain ⟨hl,hu,hr⟩ := scalar_step (delta i z k) (delta i z (s k))
        (chord_nonneg a) (chord_nonneg b) h₁ h₂
    have hm := c109_mul_self_nonneg (width k)
    unfold energy radius
    rw [weight_step]
    simp only [mul_assoc (width k * width k) four,← left_distrib (width k * width k)]
    exact ⟨TreeR.mul_le_mul_of_nonneg_left hm hl,
        TreeR.mul_le_mul_of_nonneg_left hm hu,TreeR.mul_le_mul_of_nonneg_left hm hr⟩

private theorem along (u : TreeN → F) (h : ∀ k, u k ≤ u (s k))
        (j k : TreeN) (hj : j ≤ₚ k) : u j ≤ u k := by
    induction k with
    | nil =>
        have he := TreeN.le_antisymm hj (TreeN.zero_le j)
        rw [he]
        exact TreeR.le_refl _
    | cons d k ih =>
        cases d
        rcases TreeN.eq_or_lt_of_le hj with e|e
        · rw [e]
          exact TreeR.le_refl _
        · exact TreeR.le_trans (ih (TreeN.le_of_lt_succ e)) (h k)

theorem enclose (i : Bool) (z : C) (hz : G z) (hs : 𝟘 ≤ ground i z (s o)) (j k : TreeN) :
        energy i z j ≤ energy i z k + radius i z k := by
    have h₁ := along (energy i z) (fun n => (bracket_step i z hz hs n).1)
        j (TreeN.maxN j k) (TreeN.le_maxN_left _ _)
    have h₂ := along (fun n => -(energy i z n + radius i z n))
        (fun n => TreeR.neg_le_neg (bracket_step i z hz hs n).2.1)
        k (TreeN.maxN j k) (TreeN.le_maxN_right _ _)
    have h₃ := TreeR.neg_le_neg h₂
    change -(-(energy i z (TreeN.maxN j k) + radius i z (TreeN.maxN j k))) ≤
        -(-(energy i z k + radius i z k)) at h₃
    rw [neg_neg,neg_neg] at h₃
    have hr : 𝟘 ≤ radius i z (TreeN.maxN j k) :=
        c109_mul_nonneg (c109_mul_self_nonneg _) (c109_mul_self_nonneg _)
    exact TreeR.le_trans h₁ (TreeR.le_trans (inc hr rfl) h₃)

theorem shrink (i : Bool) (z : C) (hz : G z) (hs : 𝟘 ≤ ground i z (s o)) (k : TreeN) :
        radius i z k ≤ radius i z o * E k := by
    induction k with
    | nil =>
        change radius i z o ≤ radius i z o * ofQ (eps o)
        rw [eps_zero,ofQ_one,mul_one]
        exact TreeR.le_refl _
    | cons d k ih =>
        cases d
        have h := TreeR.le_trans (bracket_step i z hz hs k).2.2 ih
        have he : radius i z o * E (s k) + radius i z o * E (s k) = radius i z o * E k := by
            rw [← left_distrib,← ofQ_add,eps_succ_add]
        rw [← he] at h
        apply TreeR.le_of_not_lt
        intro hlt
        have ht : (𝟘 : F) < two := c109_pos_add (TreeR.le_of_lt TreeR.zero_lt_one) TreeR.zero_lt_one
        have hbad := TreeR.mul_lt_mul_of_pos_left ht hlt
        rw [right_distrib,one_mul,right_distrib,one_mul] at hbad
        exact TreeR.not_lt_of_le h hbad

theorem cauchy (i : Bool) (z : C) (hz : G z) (hs : 𝟘 ≤ ground i z (s o)) :
        ∃ μ, RCauchyMod (energy i z) μ := by
    obtain ⟨m,hm⟩ := CNNA.NativeEuler.error_mod (width o * delta i z o)
    refine ⟨fun k => m+k,?_⟩
    intro k j l _ hl
    have he := hm k l hl
    rw [mul_mul_mul_comm (width o) (delta i z o) (width o)] at he
    exact TreeR.le_trans (enclose i z hz hs j l)
        (TreeR.add_le_add_left _ (TreeR.le_trans (shrink i z hz hs l) he))

def chordName (z : CSeq QStar × CSeq QStar) : CSeq QStar :=
    normName (addSeq (constSeq 𝟙) (negSeq z.1),addSeq (constSeq 𝟘) (negSeq z.2))

theorem chord_name (z : CSeq QStar × CSeq QStar) :
        mkR (chordName z) = chord (value z) := by
    rw [chordName,norm_name]
    change D (ofQ 𝟙 + -(mkR z.1),ofQ 𝟘 + -(mkR z.2)) = _
    rw [ofQ_one,ofQ_zero]
    rfl

def energyName (i : Bool) (z : CSeq QStar × CSeq QStar) (k : TreeN) : CSeq QStar :=
    let a : CSeq QStar := constSeq (natCast (CNNA.D2AngleDyadic.count (s k)))
    mulSeq (mulSeq a a) (chordName (rootName i z (s k)))

theorem energy_name (i : Bool) (z : CSeq QStar × CSeq QStar) (k : TreeN) :
        mkR (energyName i z k) = energy i (value z) k := by
    change width k * width k * mkR (chordName (rootName i z (s k))) = _
    rw [chord_name,root_name]
    rfl

theorem limit_exists (i : Bool) (z : C) (hz : G z) (hs : 𝟘 ≤ ground i z (s o)) :
        ∃ A, ConvergesTo (energy i z) A := by
    obtain ⟨μ,hμ⟩ := cauchy i z hz hs
    obtain ⟨a,ha⟩ := TreeR.exists_rep z.1
    obtain ⟨b,hb⟩ := TreeR.exists_rep z.2
    have he : value (a,b) = z := Prod.ext ha hb
    exact CNNA.SixArmDecision.limit_of_named_mod (energy i z) (energyName i (a,b))
        (fun k => by rw [energy_name,he]) μ hμ

theorem limit_enclosure (i : Bool) (z : C) (hz : G z) (hs : 𝟘 ≤ ground i z (s o))
        (A : F) (ha : ConvergesTo (energy i z) A) (k : TreeN) :
        energy i z k ≤ A ∧ A ≤ energy i z k + radius i z k := by
    constructor
    · apply TreeR.le_of_forall_le_add_eps
      intro r
      obtain ⟨j,hj⟩ := ha r
      have h := along (energy i z) (fun n => (bracket_step i z hz hs n).1)
          k (TreeN.maxN k j) (TreeN.le_maxN_left _ _)
      exact TreeR.le_trans h (hj _ (TreeN.le_maxN_right _ _)).1
    · apply TreeR.le_of_forall_le_add_eps
      intro r
      obtain ⟨j,hj⟩ := ha r
      exact TreeR.le_trans (hj j (TreeN.le_refl j)).2
          (TreeR.add_le_add_right _ (enclose i z hz hs j k))

end CNNA.SeriesD2Arc
