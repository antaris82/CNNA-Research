import MirrorVisibility

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex ListOps CNNA.PaperFNativeSampling
open CNNA.MirrorVisibility
namespace CNNA.ReadError

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "Δ" => omegaHaarCompletion_difference

def energy {α : Type} (L : List α) (f : α → F) := sumRL L (fun k => f k*f k)
def cross {α : Type} (L : List α) (f g : α → F) := sumRL L (fun k => f k*g k)
def contrast {α : Type} (L : List α) (sign f : α → F) := sumRL L (fun k => sign k*(f k*f k))
def four : F := (𝟙+𝟙)+(𝟙+𝟙)

theorem norm_add {α : Type} (L : List α) (f g : α → F) :
        energy L (fun k => f k+g k) = energy L f+energy L g+(cross L f g+cross L f g) := by
    unfold energy cross
    rw [← sumRL_add,← sumRL_add,← sumRL_add]
    apply sumRL_congr
    intro k _
    let X := PE.var o
    let Y := PE.var (s o)
    exact polyCheck_sound (lookup [f k,g k]) (show polyCheck ((X+Y)*(X+Y)) (X*X+Y*Y+(X*Y+X*Y)) = true from by decide +kernel)

theorem norm_sub {α : Type} (L : List α) (f g : α → F) :
        energy L (fun k => f k+ -g k) = energy L f+energy L g+ -(cross L f g+cross L f g) := by
    unfold energy cross
    rw [← sumRL_add,← sumRL_add,← sumRL_neg,← sumRL_add]
    apply sumRL_congr
    intro k _
    let X := PE.var o
    let Y := PE.var (s o)
    exact polyCheck_sound (lookup [f k,g k]) (show polyCheck ((X+ -Y)*(X+ -Y)) (X*X+Y*Y+ -(X*Y+X*Y)) = true from by decide +kernel)

theorem norm_sign {α : Type} (L : List α) (f sign : α → F) (hs : ∀ k, sign k*sign k = 𝟙) :
        energy L (fun k => sign k*f k) = energy L f := by
    unfold energy
    apply sumRL_congr
    intro k _
    rw [mul_mul_mul_comm (sign k) (f k) (sign k),hs,one_mul]

theorem contrast_difference {α : Type} (L : List α) (f g sign : α → F) :
        contrast L sign f+ -(contrast L sign g) =
            cross L (fun k => f k+g k) (fun k => sign k*(f k+ -g k)) := by
    unfold contrast cross
    rw [← sumRL_neg,← sumRL_add]
    apply sumRL_congr
    intro k _
    let X := PE.var o
    let Y := PE.var (s o)
    let T := PE.var (s (s o))
    exact polyCheck_sound (lookup [f k,g k,sign k]) (show polyCheck
        (T*(X*X)+ -(T*(Y*Y))) ((X+Y)*(T*(X+ -Y))) = true from by decide +kernel)

theorem unit_contrast {α : Type} (L : List α) (f g sign : α → F)
        (hf : energy L f = 𝟙) (hg : energy L g = 𝟙) (hs : ∀ k, sign k*sign k = 𝟙) :
        (contrast L sign f+ -(contrast L sign g))*(contrast L sign f+ -(contrast L sign g)) ≤
            four*(𝟙+ -(cross L f g*cross L f g)) := by
    have hc := r61C_sumRL_cauchySchwarz (fun k => f k+g k) (fun k => sign k*(f k+ -g k)) L
    change cross L (fun k => f k+g k) (fun k => sign k*(f k+ -g k))*
        cross L (fun k => f k+g k) (fun k => sign k*(f k+ -g k)) ≤
        energy L (fun k => f k+g k)*energy L (fun k => sign k*(f k+ -g k)) at hc
    rw [← contrast_difference,norm_sign _ _ _ hs,norm_add,norm_sub,hf,hg] at hc
    have he : (𝟙+𝟙+(cross L f g+cross L f g))*(𝟙+𝟙+ -(cross L f g+cross L f g)) =
        four*(𝟙+ -(cross L f g*cross L f g)) := by
        let X := PE.var o
        let T := PE.one+PE.one
        exact polyCheck_sound (lookup [cross L f g]) (show polyCheck
            ((T+(X+X))*(T+ -(X+X))) ((T+T)*(PE.one+ -(X*X))) = true from by decide +kernel)
    rw [he] at hc
    exact hc

theorem norm_scale {α : Type} (L : List α) (a : F) (f : α → F) :
        energy L (fun k => a*f k) = a*a*energy L f := by
    unfold energy
    rw [← sumRL_mul_left]
    exact sumRL_congr L (fun k _ => mul_mul_mul_comm a (f k) a (f k))

theorem cross_scale {α : Type} (L : List α) (a b : F) (f g : α → F) :
        cross L (fun k => a*f k) (fun k => b*g k) = a*b*cross L f g := by
    unfold cross
    rw [← sumRL_mul_left]
    exact sumRL_congr L (fun k _ => mul_mul_mul_comm a (f k) b (g k))

theorem normalized_error {α : Type} (L : List α) (f g sign : α → F) (a b d : F)
        (ha : 𝟘 ≤ a*a) (hf : energy L f = 𝟙) (hg : energy L g = 𝟙)
        (hs : ∀ k, sign k*sign k = 𝟙)
        (hd : energy L (fun k => a*f k+ -(b*g k)) ≤ d) :
        a*a*((contrast L sign f+ -(contrast L sign g))*(contrast L sign f+ -(contrast L sign g))) ≤ four*d := by
    have hc := unit_contrast L f g sign hf hg hs
    have h₁ := TreeR.mul_le_mul_of_nonneg_left ha hc
    rw [← mul_assoc (a*a) four, mul_comm (a*a) four, mul_assoc four] at h₁
    have he : energy L (fun k => a*f k+ -(b*g k)) =
        a*a*(𝟙+ -(cross L f g*cross L f g))+(b+ -(a*cross L f g))*(b+ -(a*cross L f g)) := by
        rw [norm_sub,norm_scale,norm_scale,cross_scale,hf,hg,mul_one,mul_one]
        let A := PE.var o
        let Y := PE.var (s o)
        let X := PE.var (s (s o))
        exact polyCheck_sound (lookup [a,b,cross L f g]) (show polyCheck
            (A*A+Y*Y+ -(A*Y*X+A*Y*X)) (A*A*(PE.one+ -(X*X))+(Y+ -(A*X))*(Y+ -(A*X))) = true from by decide +kernel)
    rw [he] at hd
    have h₂ := TreeR.add_le_add_right (a*a*(𝟙+ -(cross L f g*cross L f g)))
        (c109_mul_self_nonneg (b+ -(a*cross L f g)))
    rw [zero_add,add_comm ((b+ -(a*cross L f g))*(b+ -(a*cross L f g)))] at h₂
    have h₃ : 𝟘 ≤ four := by
        unfold four
        have h0 : (𝟘 : F) ≤ 𝟙 := TreeR.le_of_lt TreeR.zero_lt_one
        have h := TreeR.add_le_add h0 h0
        rw [zero_add] at h
        have hh := TreeR.add_le_add h h
        rw [zero_add] at hh
        exact hh
    exact TreeR.le_trans h₁ (TreeR.mul_le_mul_of_nonneg_left h₃ (TreeR.le_trans h₂ hd))


theorem energy_nonneg {α : Type} (L : List α) (f : α → F) : 𝟘 ≤ energy L f :=
    sumRL_nonneg L (fun k _ => c109_mul_self_nonneg (f k))

theorem positive_observed {α : Type} (L : List α) (f g : α → F) (d : F)
        (hd : energy L (fun k => f k+ -g k) ≤ d) (hm : d < energy L f)
        (hmpos : 𝟘 < energy L f) : 𝟘 < energy L g := by
    have hg := energy_nonneg L g
    have h₁ := TreeR.add_le_add_right (energy L f) hg
    rw [zero_add,add_comm (energy L g)] at h₁
    have h₂ := TreeR.lt_of_lt_of_le hm h₁
    rw [norm_sub] at hd
    have h₃ := TreeR.lt_of_le_of_lt hd h₂
    have hh := TreeR.add_lt_add_right (-(energy L f+energy L g)) h₃
    rw [add_neg_cancel,add_comm (energy L f+energy L g),add_assoc,add_neg_cancel,add_zero] at hh
    have hpos : 𝟘 < cross L f g+cross L f g := by
        have h := TreeR.add_lt_add_right (cross L f g+cross L f g) hh
        rw [neg_add_cancel,zero_add] at h
        exact h
    have hc : 𝟘 < cross L f g := by
        have h : 𝟘 < (cross L f g)*(𝟙+𝟙) := by rw [left_distrib,mul_one]; exact hpos
        exact c109_pos_of_mul_pos (by
            have h := TreeR.add_lt_add_right (𝟙 : F) TreeR.zero_lt_one
            rw [zero_add] at h
            exact TreeR.lt_trans TreeR.zero_lt_one h) h
    have hc2 := TreeR.mul_pos hc hc
    have cs := r61C_sumRL_cauchySchwarz f g L
    change cross L f g*cross L f g ≤ energy L f*energy L g at cs
    have hprod := TreeR.lt_of_lt_of_le hc2 cs
    rw [mul_comm] at hprod
    exact c109_pos_of_mul_pos hmpos hprod

theorem normalization {α : Type} (L : List α) (f : α → F) (h : 𝟘 < energy L f) :
        ∃ a : F, 𝟘 < a ∧ a*a = energy L f ∧
            ∃ g : α → F, energy L g = 𝟙 ∧ ∀ k, f k = a*g k := by
    let a := r84C_sqrtR (energy L f)
    have ha := r84C_sqrtR_nonneg (energy L f)
    have he := r84C_sqrtR_square _ (TreeR.le_of_lt h)
    have hp : 𝟘 < a := by
        have hh : 𝟘 < a*a := by rw [he]; exact h
        have h₁ := TreeR.add_le_add_right a (TreeR.le_of_lt (TreeR.zero_lt_one (K := QStar)))
        rw [zero_add] at h₁
        have h₂ := TreeR.mul_le_mul_of_nonneg_left ha h₁
        have h₃ := TreeR.add_lt_add_right a (TreeR.zero_lt_one (K := QStar))
        rw [zero_add] at h₃
        exact c109_pos_of_mul_pos (TreeR.lt_of_le_of_lt ha h₃) (TreeR.lt_of_lt_of_le hh h₂)
    obtain ⟨i,hi⟩ := TreeR.exists_inv_of_apart (Or.inr hp)
    let g := fun k => i*f k
    have hg : ∀ k, f k = a*g k := by
        intro k
        unfold g
        rw [← mul_assoc,hi,one_mul]
    have hnorm := norm_scale L a g
    have hnorm' : energy L (fun k => a*g k) = energy L f := by
        unfold energy
        apply sumRL_congr
        intro k _
        dsimp only
        rw [← hg k]
    rw [hnorm',← he] at hnorm
    have hn : energy L g = 𝟙 := TreeR.mul_left_cancel_of_apart (Or.inr (TreeR.mul_pos hp hp))
        (hnorm.symm.trans (mul_one _).symm)
    exact ⟨a,hp,he,g,hn,hg⟩

end CNNA.ReadError

