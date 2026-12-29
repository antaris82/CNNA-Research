import D2Power
import D2Arc

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.D2AnglePair CNNA.D2AngleGlobal CNNA.D2AngleDyadic CNNA.D2AngleNames
open CNNA.D2AngleRefinement CNNA.D2AngleLimit CNNA.SeriesD2Arc CNNA.SeriesD2Power
open CNNA.JointStep CNNA.SixArmBudget CNNA.HeldTurns CNNA.HeldBudget

namespace CNNA.SeriesD2Mesh

set_option maxHeartbeats 800000

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "N" => CSeq QStar × CSeq QStar
local notation "G" => r173RotationUnit
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "P" => TreeN.PathLT
local notation "E" => (fun k => (ofQ (eps k) : F))
local notation "X" => (PE.var o)
local notation "Y" => (PE.var (s o))
local notation "Z" => (PE.var (s (s o)))
local notation "cnt" => CNNA.D2AngleDyadic.count
local notation "W" => CNNA.SeriesD2Arc.width

theorem limit_le {f g : TreeN → F} {x y : F} (hf : ConvergesTo f x) (hg : ConvergesTo g y)
        (h : ∀ j, f j ≤ g j) : x ≤ y := by
    have hu := TreeR.converges_add hg (TreeR.converges_neg hf)
    have hv := CNNA.NativeEuler.limit_nn hu (fun j => c109_sub_nonneg_of_le (h j))
    have ht := TreeR.add_le_add_right x hv
    rwa [zero_add,add_assoc,neg_add_cancel,add_zero] at ht

theorem succ_limit {f : TreeN → F} {x : F} (hf : ConvergesTo f x) :
        ConvergesTo (fun k => f (s k)) x := by
    intro k
    obtain ⟨j,hj⟩ := hf k
    exact ⟨j,fun l hl => hj (s l) (TreeN.le_trans hl (TreeN.le_succ l))⟩

theorem eps_inv (k : TreeN) : E k * natR (cnt k)=𝟙 := by
    induction k with
    | nil =>
        change ofQ (eps o)*natR (s o) = (𝟙 : F)
        rw [eps_zero,ofQ_one,one_mul,HeldBudget.count_succ,show (natR o:F)=𝟘 from ofQ_zero,add_zero]
    | cons d k ih =>
        cases d
        change ofQ (eps (s k))*natR (cnt k + cnt k) = (𝟙 : F)
        rw [TreeR.natR_add,left_distrib,← right_distrib,← ofQ_add,eps_succ_add]
        exact ih

def remainder (n k : TreeN) : F := natR (divider n (s k)).2 * E (s k)

def fraction (n k : TreeN) : F := 𝟙 + -remainder n k

theorem fraction_exact (n : TreeN) (hn : P o n) (k : TreeN) :
        fraction n k * W k = natR n * natR (divider n (s k)).1 := by
    have hh := congrArg (fun m => (natR m : F)) (divider_spec n hn (s k)).1
    change natR ((divider n (s k)).1*n + (divider n (s k)).2) = W k at hh
    rw [TreeR.natR_add] at hh
    have hp : (natR ((divider n (s k)).1*n) : F) = natR n * natR (divider n (s k)).1 := by
        unfold natR
        rw [natCast_mul,ofQ_mul,mul_comm]
    rw [hp] at hh
    have hi : E (s k) * W k = 𝟙 := eps_inv (s k)
    unfold fraction remainder
    rw [right_distrib,one_mul,neg_mul,mul_assoc,hi,mul_one,← hh,add_assoc,add_neg_cancel,add_zero]

theorem fraction_limit (n : TreeN) (hn : P o n) : ConvergesTo (fraction n) 𝟙 := by
    have h : ConvergesTo (remainder n) 𝟘 := by
        obtain ⟨m,hm⟩ := CNNA.NativeEuler.threshold (natR n) (CNNA.NativeEuler.cnt_nn n)
        intro k
        refine ⟨m+k,?_⟩
        intro j hj
        have h₀ : (𝟘:F) ≤ E (s j) := by
            rw [← ofQ_zero]
            exact ofQ_le_ofQ (eps_nonneg _)
        have h₁ : (natR (divider n (s j)).2:F) ≤ natR n :=
            ofQ_le_ofQ (TOField.natCast_le (TreeN.le_of_lt (divider_spec n hn (s j)).2))
        have h₂ := TreeR.mul_le_mul_of_nonneg_left h₀ h₁
        rw [mul_comm,mul_comm (E (s j))] at h₂
        have h₃ := TreeR.mul_le_mul_of_nonneg_left (CNNA.NativeEuler.cnt_nn n)
            (ofQ_le_ofQ (eps_le_eps (TreeN.le_trans hj (TreeN.le_succ j))))
        rw [eps_add,ofQ_mul,← mul_assoc] at h₃
        have h₄ : (𝟘:F) ≤ E k := by
            rw [← ofQ_zero]
            exact ofQ_le_ofQ (eps_nonneg _)
        have h₅ := TreeR.mul_le_mul_of_nonneg_left h₄ (hm m (TreeN.le_refl m))
        rw [mul_one,mul_comm] at h₅
        rw [zero_add]
        exact ⟨TreeR.le_trans h₂ (TreeR.le_trans h₃ h₅),
          c109_add_nonneg (c109_mul_nonneg (CNNA.NativeEuler.cnt_nn _) h₀) h₄⟩
    have hh := TreeR.converges_add (omegaRealConverges_constant (𝟙:F)) (TreeR.converges_neg h)
    rw [neg_zero,add_zero] at hh
    exact hh

def scaledApprox (i : Bool) (z : C) (n k : TreeN) : F :=
    sq (natR n) * chord (approxRoot i z n (s k))

def productApprox (i : Bool) (z : C) (n k : TreeN) : F :=
    sq (fraction n k) * energy i z k

theorem product_exact (i : Bool) (z : C) (n : TreeN) (hn : P o n) (k : TreeN) :
        productApprox i z n k =
          sq (natR n) * raw (rootAt i z (s k)) (divider n (s k)).1 := by
    unfold productApprox CNNA.SeriesD2Arc.energy delta raw sq
    rw [← mul_assoc (fraction n k*fraction n k),
        mul_mul_mul_comm (fraction n k) (fraction n k) (W k),fraction_exact n hn k,
        mul_mul_mul_comm (natR n) (natR (divider n (s k)).1) (natR n),
        mul_assoc (natR n * natR n)]

theorem approximation (i : Bool) (z : C) (n : TreeN) (hn : P o n) (hz : G z)
        (hs : 𝟘 ≤ ground i z (s o)) (k : TreeN) :
        scaledApprox i z n k ≤ productApprox i z n k ∧
        sq (natR n)*productApprox i z n k ≤
          sq (natR n)*scaledApprox i z n k + sq (productApprox i z n k) := by
    let m := (divider n (s k)).1
    let v := rootAt i z (s k)
    let a := sq (natR n)
    let d := chord (ref v m)
    let b := raw v m
    obtain ⟨h₁,h₂⟩ := power_bracket v (rootAt_spec i z hz hs (s k)).1 m
    rw [product_exact i z n hn]
    change a*d ≤ a*b ∧ a*(a*b) ≤ a*(a*d) + (a*b)*(a*b)
    refine ⟨TreeR.mul_le_mul_of_nonneg_left (c109_mul_self_nonneg _) h₁,?_⟩
    have hh := TreeR.mul_le_mul_of_nonneg_left (c109_mul_self_nonneg a) h₂
    change (a*a)*b ≤ (a*a)*(d+b*b) at hh
    rw [left_distrib,mul_assoc a a b,mul_assoc a a d,mul_mul_mul_comm a a b] at hh
    exact hh

theorem approximants_limit (i : Bool) (z : N) (n : TreeN) (hz : G (value z))
        (hs : 𝟘 ≤ ground i (value z) (s o)) :
        ConvergesTo (scaledApprox i (value z) n)
          (sq (natR n)*chord (rootLimit i z n hz hs)) := by
    have hc := succ_limit (root_limit_converges i z n hz hs).1
    have hh := TreeR.converges_add (omegaRealConverges_constant (𝟙+𝟙:F))
        (TreeR.converges_neg (TreeR.converges_mul (omegaRealConverges_constant (𝟙+𝟙:F)) hc))
    have he : scaledApprox i (value z) n = fun k => sq (natR n) *
        ((𝟙+𝟙) + -((𝟙+𝟙)*(approxRoot i (value z) n (s k)).1)) := by
        funext k
        rw [scaledApprox,chord_linear _ (approx_unit i _ _ _ hz hs)]
    rw [he,chord_linear _ (root_limit_unit i z n hz hs)]
    exact TreeR.converges_mul (omegaRealConverges_constant (sq (natR n))) hh

def polygon (i : Bool) (z : N) (hz : G (value z)) (hs : 𝟘 ≤ ground i (value z) (s o))
        (n : TreeN) : F := sq (natR n)*chord (rootLimit i z n hz hs)

theorem polygon_error (i : Bool) (z : N) (n : TreeN) (hn : P o n) (hz : G (value z))
        (hs : 𝟘 ≤ ground i (value z) (s o)) (A : F) (ha : ConvergesTo (energy i (value z)) A) :
        polygon i z hz hs n ≤ A ∧
          sq (natR n)*A ≤ sq (natR n)*polygon i z hz hs n + sq A := by
    have hr := fraction_limit n hn
    have hp : ConvergesTo (productApprox i (value z) n) A := by
        have hh := TreeR.converges_mul (TreeR.converges_mul hr hr) ha
        rw [one_mul,one_mul] at hh
        exact hh
    have hd := approximants_limit i z n hz hs
    have hq := omegaRealConverges_constant (sq (natR n))
    exact ⟨limit_le hd hp (fun k => (approximation i (value z) n hn hz hs k).1),
        limit_le (TreeR.converges_mul hq hp)
          (TreeR.converges_add (TreeR.converges_mul hq hd) (TreeR.converges_mul hp hp))
          (fun k => (approximation i (value z) n hn hz hs k).2)⟩

end CNNA.SeriesD2Mesh
