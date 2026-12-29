import D2Mesh
import D2ArcCost

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.D2AnglePair CNNA.D2AngleGlobal CNNA.D2AngleNames
open CNNA.D2AngleRefinement CNNA.D2AngleLimit CNNA.SeriesD2Power CNNA.SeriesD2Mesh
open CNNA.SeriesD2Arc CNNA.SeriesD2ArcCost CNNA.SeriesD2Scale
open CNNA.JointStep CNNA.SixArmBudget CNNA.HeldTurns CNNA.HeldBudget

namespace CNNA.SeriesD2Final

set_option maxHeartbeats 800000

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "N" => CSeq QStar × CSeq QStar
local notation "G" => r173RotationUnit
local notation "D" => r173RotationNorm
local notation "U" => r173RotationOne
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "P" => TreeN.PathLT
local notation "T" => EarlyInlet.scaledTime

theorem squeeze {f g : TreeN → F} (hg : ConvergesTo g 𝟘)
        (hn : ∀ j, 𝟘 ≤ f j) (h : ∀ j, f j ≤ g j) : ConvergesTo f 𝟘 := by
    intro k
    obtain ⟨m,hm⟩ := hg k
    refine ⟨m,?_⟩
    intro j hj
    have he : (𝟘:F) ≤ ofQ (eps k) := by
        rw [← ofQ_zero]
        exact ofQ_le_ofQ (eps_nonneg _)
    exact ⟨TreeR.le_trans (h j) (hm j hj).1,c109_add_nonneg (hn j) he⟩

def shrinker (h : F) (b : TreeN) : F := h*ofQ (c109T b*c109T b)

theorem shrinker_time (h : F) (b n : TreeN) :
        shrinker h b * natR n = h*T b n := by
    unfold shrinker natR EarlyInlet.scaledTime
    rw [mul_assoc,← ofQ_mul,mul_comm (c109T b*c109T b)]

theorem shrinker_limit (h : F) : ConvergesTo (shrinker h) 𝟘 := by
    have hh := TreeR.converges_mul (omegaRealConverges_constant h)
        (TreeR.converges_mul native_inverse_arity_converges native_inverse_arity_converges)
    rw [zero_mul,mul_zero] at hh
    have he : shrinker h = fun b => h*(ofQ (c109T b)*ofQ (c109T b)) := by
        funext b
        rw [shrinker,ofQ_mul]
    rw [he]
    exact hh

theorem weighted (h A B : F) (b n : TreeN)
        (he : sq (natR n)*A ≤ sq (natR n)*B + sq A) :
        sq (h*T b n)*(A + -B) ≤ sq (shrinker h b)*sq A := by
    have hh := TreeR.add_le_add_right (-(sq (natR n)*B)) he
    rw [add_comm (sq (natR n)*B),add_assoc,add_neg_cancel,add_zero,← mul_neg,← left_distrib] at hh
    have ht := TreeR.mul_le_mul_of_nonneg_left (c109_mul_self_nonneg (shrinker h b)) hh
    unfold sq at ht
    rw [← mul_assoc (shrinker h b*shrinker h b),mul_mul_mul_comm (shrinker h b)
        (shrinker h b) (natR n),shrinker_time] at ht
    exact ht

theorem geometric_limit (i : Bool) (z : N) (hz : G (value z))
        (hs : 𝟘 ≤ ground i (value z) (s o)) (n : TreeN → TreeN) (hn : ∀ b, P o (n b))
        (τ h A : F) (hi : h*τ=𝟙) (ht : ConvergesTo (fun b => T b (n b)) τ)
        (ha : ConvergesTo (energy i (value z)) A) :
        ConvergesTo (fun b => polygon i z hz hs (n b)) A := by
    let B := fun b => polygon i z hz hs (n b)
    let f := fun b => A + -B b
    let g := fun b => sq (h*T b (n b))
    have hg : ConvergesTo g 𝟙 := by
        have h₀ := TreeR.converges_mul (omegaRealConverges_constant h) ht
        rw [hi] at h₀
        have h₁ := TreeR.converges_mul h₀ h₀
        rw [one_mul] at h₁
        exact h₁
    have hh : ConvergesTo (fun b => g b * f b) 𝟘 := by
        have hv : ConvergesTo (fun b => sq (shrinker h b)*sq A) 𝟘 := by
            have hh := TreeR.converges_mul
                (TreeR.converges_mul (shrinker_limit h) (shrinker_limit h))
                (omegaRealConverges_constant (sq A))
            rw [zero_mul,zero_mul] at hh
            exact hh
        refine squeeze hv ?_ ?_
        · intro b
          exact c109_mul_nonneg (c109_mul_self_nonneg _)
            (c109_sub_nonneg_of_le (polygon_error i z (n b) (hn b) hz hs A ha).1)
        · intro b
          exact weighted h A (B b) b (n b) (polygon_error i z (n b) (hn b) hz hs A ha).2
    have hf : ConvergesTo f 𝟘 := by
        apply CNNA.SeriesD2Tangent.cancel_two (fun b => g b+g b)
        · exact TreeR.converges_add hg hg
        · have hv := TreeR.converges_add hh hh
          rw [zero_add] at hv
          simp only [right_distrib,mul_zero]
          exact hv
    have hq := TreeR.converges_add (TreeR.converges_neg hf) (omegaRealConverges_constant A)
    have he : (fun b => -(f b) + A) = B := by
        funext b
        unfold f
        rw [neg_add,neg_neg,add_comm (-A),add_assoc,neg_add_cancel,add_zero]
    rw [neg_zero,zero_add] at hq
    change ConvergesTo (fun b => -(f b) + A) A at hq
    rw [he] at hq
    exact hq

theorem attained_limit (i : Bool) (z : N) (hz : G (value z))
        (hs : 𝟘 ≤ ground i (value z) (s o)) (n : TreeN → TreeN) (hn : ∀ b, P o (n b))
        (u : C) (hu : G u) (τ h : F) (hi : h*τ=𝟙)
        (ht : ConvergesTo (fun b => T b (n b)) τ) :
        ∃ A, ConvergesTo (energy i (value z)) A ∧
          ∃ w : TreeN → C, (∀ b, G (w b) ∧ ref (w b) (n b)=value z ∧
            ∀ v : TreeN → C, (∀ j, G (v j)) → desired U v (n b)=value z →
              chordSum U (fun _ => w b) (n b) ≤ chordSum U v (n b)) ∧
          ConvergesTo (fun b => relativeCost u (w b) (n b) b)
              (ofQ (inv sixteenQ) * (τ * (oct * oct) + h*A)) ∧
          ∀ (p : OmegaNode o) (c : CNNA.SixArm.Site) (x : C),
          ConvergesTo (fun b => cost p c b u x (turns u (fun _ => w b)) (n b))
              ((ofQ (inv sixteenQ) * (τ * (oct * oct) + h*A))*D x) := by
    obtain ⟨A,hA⟩ := CNNA.SeriesD2Arc.limit_exists i (value z) hz hs
    let w := fun b => rootLimit i z (n b) hz hs
    have hw : ∀ b, G (w b) := fun b => root_limit_unit i z (n b) hz hs
    have hb : Escapes (fun b => b) := fun j => ⟨j,fun _ hj => hj⟩
    have hc := cost_limit u w n (fun b => b) τ h A hu hb hi ht
        (geometric_limit i z hz hs n hn τ h A hi ht hA)
    refine ⟨A,hA,w,?_,hc,?_⟩
    · intro b
      exact ⟨hw b,root_limit_endpoint i z (n b) (hn b) hz hs,
          root_limit_global i z (n b) (hn b) hz hs⟩
    · intro p c x
      have he : (fun b => cost p c b u x (turns u (fun _ => w b)) (n b)) =
              (fun b => relativeCost u (w b) (n b) b * D x) :=
          funext (fun b => CNNA.SeriesD2ArcCost.inlet p c u x (w b) (n b) b hu (hw b))
      rw [he]
      exact TreeR.converges_mul hc (omegaRealConverges_constant (D x))

end CNNA.SeriesD2Final
