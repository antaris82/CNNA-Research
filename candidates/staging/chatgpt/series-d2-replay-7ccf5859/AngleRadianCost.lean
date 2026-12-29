import AngleRadianNorm
import D2Final

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.D2AnglePair CNNA.D2AngleGlobal CNNA.D2AngleDyadic CNNA.D2AngleNames
open CNNA.D2AngleRefinement CNNA.D2AngleLimit CNNA.D2Radian CNNA.D2RadianPower CNNA.D2RadianLimit CNNA.D2RadianSymmetry CNNA.D2RadianNorm
open CNNA.JointStep CNNA.SixArmBudget CNNA.HeldTurns CNNA.HeldBudget CNNA.PaperFNativeSampling LocalStar.SComplex
open CNNA.PaperEWaiting.RealAngle CNNA.SeriesD2Arc CNNA.SeriesD2ArcCost CNNA.SeriesD2Scale
namespace CNNA.D2RadianCost
local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "N" => CSeq QStar × CSeq QStar
local notation "M" => r173RotationMul
local notation "U" => r173RotationOne
local notation "G" => r173RotationUnit
local notation "D" => r173RotationNorm
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "L" => TreeN.PathLE
local notation "P" => TreeN.PathLT
local notation "num" => (TreeR.natR : TreeN → F)
local notation "two" => D2AngleRefinement.two
local notation "gd" => D2AngleGlobal.ground
local notation "gap" => D2AngleRefinement.gap

theorem gap_converges (i : Bool) (z : C) (hz : G z) (hs : 𝟘≤gd i z (s o)) :
        ConvergesTo (fun k => gap i z (s k)) 𝟘 := by
    intro k
    refine ⟨D2AngleRefinement.modulus k,fun j hj => ?_⟩
    have hh := gap_le_eps i z hz hs (TreeN.le_trans hj (TreeN.le_succ j))
    rw [zero_add]
    refine ⟨hh,?_⟩
    exact c109_add_nonneg (D2AngleRefinement.gap_nonneg i z (s j)) (ofQ_le_ofQ (eps_nonneg k))

theorem gap_sum_bound (i : Bool) (z : C) (hz : G z) (hs : 𝟘≤gd i z (s o)) (k : TreeN) :
        gap i z k≤(𝟙 + -(rootAt i z k).1)+ordinate i (rootAt i z k) := by
    let w := rootAt i z k
    let a := 𝟙 + -w.1
    let b := ordinate i w
    have ha := one_sub_re_nonneg w (rootAt_spec i z hz hs k).1
    have hb := ordinate_nonneg i z k hz hs
    apply r67C_le_of_sq_le _ _ (c109_add_nonneg ha hb)
    rw [gap_sq]
    have he : chord w=a*a+b*b := by
      rw [show b*b=w.2*w.2 from ordinate_sq i w]
      change (𝟙 + -w.1)*(𝟙 + -w.1)+(𝟘 + -w.2)*(𝟘 + -w.2)=a*a+w.2*w.2
      rw [zero_add,neg_mul_neg]
    rw [show chord (rootAt i z k)=a*a+b*b from he]
    have h := c109_mul_nonneg ha hb
    have h' := TreeR.add_le_add (TreeR.le_refl (a*a+b*b)) (c109_add_nonneg h h)
    rw [add_zero] at h'
    have h'' : (a+b)*(a+b)=a*a+b*b+(a*b+a*b) := by
      let X := PE.var o
      let Y := PE.var (s o)
      exact polyCheck_sound (lookup [a,b]) (show polyCheck ((X+Y)*(X+Y)) (X*X+Y*Y+(X*Y+X*Y))=true from by decide +kernel)
    rw [h'']
    exact h'

theorem scaled_re_gap (i : Bool) (z : C) (hz : G z) (hs : 𝟘≤gd i z (s o)) (k : TreeN) (hk : P o k) :
        num (count k)*(𝟙 + -(rootAt i z k).1)≤B*gap i z k := by
    let w := rootAt i z k
    let a := 𝟙 + -w.1
    have ha := one_sub_re_nonneg w (rootAt_spec i z hz hs k).1
    have h := TreeR.add_le_add_left a ha
    rw [add_zero] at h
    have he : a+a=chord w := by
      rw [chord_factor w (rootAt_spec i z hz hs k).1]
      change a+a=(𝟙+𝟙)*a
      rw [right_distrib,one_mul]
    rw [he] at h
    have hh := TreeR.mul_le_mul_of_nonneg_left (CNNA.D2Radian.num_nonneg (count k)) h
    rw [← show gap i z k*gap i z k=chord w from gap_sq i z k,← mul_assoc] at hh
    have h' := TreeR.mul_le_mul_of_nonneg_left (D2AngleRefinement.gap_nonneg i z k) (scaled_gap_cap i z hz hs k hk)
    rw [mul_comm (gap i z k) _,mul_comm (gap i z k) B] at h'
    exact TreeR.le_trans hh h'

def polygonLength (i : Bool) (z : C) (k : TreeN) : F := num (count (s k))*gap i z (s k)

theorem polygon_length_bound (i : Bool) (z : C) (hz : G z) (hs : 𝟘≤gd i z (s o)) (k : TreeN) :
        scaled i z (s k)≤polygonLength i z k ∧
        polygonLength i z k≤scaled i z (s k)+B*gap i z (s k) := by
    constructor
    · exact TreeR.mul_le_mul_of_nonneg_left (CNNA.D2Radian.num_nonneg (count (s k))) (ordinate_le_gap i z (s k))
    · have h := TreeR.mul_le_mul_of_nonneg_left (CNNA.D2Radian.num_nonneg (count (s k))) (gap_sum_bound i z hz hs (s k))
      rw [left_distrib,add_comm] at h
      exact TreeR.le_trans h (TreeR.add_le_add_left _ (scaled_re_gap i z hz hs (s k) (TreeN.zero_lt_succ _)))

theorem polygon_length_limit (i : Bool) (z : N) (hz : G (value z)) (hs : 𝟘≤gd i (value z) (s o)) :
        ConvergesTo (polygonLength i (value z)) (radians i z hz hs) := by
    let f := fun k => polygonLength i (value z) k + -scaled i (value z) (s k)
    have hG := TreeR.converges_mul (omegaRealConverges_constant B) (gap_converges i (value z) hz hs)
    rw [mul_zero] at hG
    have hf : ConvergesTo f 𝟘 := by
      apply CNNA.SeriesD2Final.squeeze hG
      · intro k
        have h := TreeR.add_le_add_right (-scaled i (value z) (s k)) (polygon_length_bound i (value z) hz hs k).1
        rwa [add_neg_cancel] at h
      · intro k
        have h := TreeR.add_le_add_right (-scaled i (value z) (s k)) (polygon_length_bound i (value z) hz hs k).2
        rwa [add_assoc,add_comm (B*gap i (value z) (s k)),← add_assoc,add_neg_cancel,zero_add] at h
    have hc := radians_converges i z hz hs
    have hS : ConvergesTo (fun k => scaled i (value z) (s k)) (radians i z hz hs) := by
      intro k
      obtain ⟨j,hj⟩ := hc k
      exact ⟨j,fun n hn => hj (s n) (TreeN.le_trans hn (TreeN.le_succ n))⟩
    have h := TreeR.converges_add hf hS
    rw [zero_add] at h
    have he : (fun k => f k+scaled i (value z) (s k))=polygonLength i (value z) := by
      funext k
      unfold f
      rw [add_assoc,neg_add_cancel,add_zero]
    rw [he] at h
    exact h

theorem energy_square_length (i : Bool) (z : C) (k : TreeN) :
        CNNA.SeriesD2Arc.energy i z k=polygonLength i z k*polygonLength i z k := by
    unfold CNNA.SeriesD2Arc.energy CNNA.SeriesD2Arc.width CNNA.SeriesD2Arc.delta polygonLength
    rw [mul_mul_mul_comm,gap_sq]

theorem arc_energy_limit (i : Bool) (z : N) (hz : G (value z)) (hs : 𝟘≤gd i (value z) (s o)) :
        ConvergesTo (CNNA.SeriesD2Arc.energy i (value z))
          ((pi*normalizedAngle (value z).1)*(pi*normalizedAngle (value z).1)) := by
    have h := polygon_length_limit i z hz hs
    rw [radian_normalized i z hz hs] at h
    have hh := TreeR.converges_mul h h
    have he : (fun k => polygonLength i (value z) k*polygonLength i (value z) k)=CNNA.SeriesD2Arc.energy i (value z) := by
      funext k
      exact (energy_square_length i (value z) k).symm
    rw [he] at hh
    exact hh

theorem attained_radian_limit (i : Bool) (z : N) (hz : G (value z))
        (hs : 𝟘≤gd i (value z) (s o)) (n : TreeN → TreeN) (hn : ∀ b, P o (n b))
        (u : C) (hu : G u) (τ h : F) (hi : h*τ=𝟙)
        (ht : ConvergesTo (fun b => EarlyInlet.scaledTime b (n b)) τ) :
        let θ := pi*normalizedAngle (value z).1
        ∃ w : TreeN → C, (∀ b, G (w b) ∧ ref (w b) (n b)=value z ∧
            ∀ v : TreeN → C, (∀ j, G (v j)) → desired U v (n b)=value z →
              chordSum U (fun _ => w b) (n b) ≤ chordSum U v (n b)) ∧
          ConvergesTo (fun b => relativeCost u (w b) (n b) b)
              (ofQ (inv sixteenQ) * (τ * (oct * oct) + h*(θ*θ))) ∧
          ∀ (p : OmegaNode o) (c : CNNA.SixArm.Site) (x : C),
          ConvergesTo (fun b => cost p c b u x (turns u (fun _ => w b)) (n b))
              ((ofQ (inv sixteenQ) * (τ * (oct * oct) + h*(θ*θ)))*D x) := by
    obtain ⟨A,hA,w,hw,hc,hcost⟩ := CNNA.SeriesD2Final.attained_limit i z hz hs n hn u hu τ h hi ht
    have he := TreeR.limit_unique hA (arc_energy_limit i z hz hs)
    rw [he] at hc hcost
    exact ⟨w,hw,hc,hcost⟩

theorem oct_square_div_sixteen : ofQ (inv sixteenQ)*(oct*oct)=ofQ fourQ := by
    unfold oct
    simp only [← ofQ_one,← ofQ_add,← ofQ_mul]
    exact congrArg ofQ (TOField.le_antisymm (by decide +kernel) (by decide +kernel))

theorem explicit_cost_value (τ h θ : F) :
        ofQ (inv sixteenQ) * (τ * (oct*oct) + h*(θ*θ)) =
          ofQ fourQ*τ + (ofQ (inv sixteenQ)*h)*(θ*θ) := by
    let A := PE.var o
    let X := PE.var (s o)
    let Y := PE.var (s (s o))
    let Z := PE.var (s (s (s o)))
    let K := PE.var (s (s (s (s o))))
    have he := polyCheck_sound (lookup [ofQ (inv sixteenQ),τ,h,θ,oct*oct]) (show polyCheck
      (A*(X*K+Y*(Z*Z))) ((A*K)*X+(A*Y)*(Z*Z))=true from by decide +kernel)
    change ofQ (inv sixteenQ) * (τ * (oct*oct) + h*(θ*θ)) =
      (ofQ (inv sixteenQ)*(oct*oct))*τ + (ofQ (inv sixteenQ)*h)*(θ*θ) at he
    rwa [oct_square_div_sixteen] at he

end CNNA.D2RadianCost
