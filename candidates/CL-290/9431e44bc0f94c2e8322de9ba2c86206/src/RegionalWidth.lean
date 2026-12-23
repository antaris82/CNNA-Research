import AsyncWidth

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.SixArm CNNA.FreeFlight
namespace CNNA.RegionalWidth

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ

def mass {α : Type} (L : List α) (w : α → F) : F := sumRL L w
def moment {α : Type} (L : List α) (w p : α → F) : F := sumRL L (fun j => p j*w j)
def quadratic {α : Type} (L : List α) (w p : α → F) : F := sumRL L (fun j => sq (p j)*w j)
def centered {α : Type} (L : List α) (w p : α → F) (u : F) : F :=
    sumRL L (fun j => sq (p j+ -u)*w j)

theorem quadratic_center_relation {α : Type} (L : List α) (w p : α → F) (u : F) :
    quadratic L w p = centered L w p u+(u+u)*moment L w p+ -(sq u*mass L w) := by
    unfold quadratic centered moment mass
    rw [← sumRL_mul_left,← sumRL_mul_left,← sumRL_neg,← sumRL_add,← sumRL_add]
    apply sumRL_congr
    intro j _
    let X := PE.var o
    let U := PE.var (s o)
    let W := PE.var (s (s o))
    exact polyCheck_sound (lookup [p j,u,w j]) (show polyCheck
        (X*X*W) ((X+ -U)*(X+ -U)*W+(U+U)*(X*W)+ -(U*U*W)) = true from by decide +kernel)

theorem centered_nonneg {α : Type} (L : List α) (w p : α → F) (u : F)
    (hw : ∀ j, ListOps.InL j L → 𝟘 ≤ w j) : 𝟘 ≤ centered L w p u :=
    sumRL_nonneg L (fun j hj => c109_mul_nonneg (c109_mul_self_nonneg _) (hw j hj))

theorem quadratic_center {α : Type} (L : List α) (w p : α → F) (u : F)
    (h : moment L w p = u*mass L w) :
    quadratic L w p = centered L w p u+sq u*mass L w := by
    rw [quadratic_center_relation L w p u,h]
    let X := PE.var o
    let U := PE.var (s o)
    let A := PE.var (s (s o))
    exact polyCheck_sound (lookup [centered L w p u,u,mass L w]) (show polyCheck
        (X+(U+U)*(U*A)+ -(U*U*A)) (X+U*U*A) = true from by decide +kernel)

def jointWidth {α β : Type} (L : List α) (M : List β) (f p : α → F) (g q : β → F) : F :=
    scatter (mass L f+mass M g) (moment L f p+moment M g q)
        (quadratic L f p+quadratic M g q)

theorem merge_width {α β : Type} (L : List α) (M : List β)
    (f p : α → F) (g q : β → F) (u v : F)
    (hu : moment L f p = u*mass L f) (hv : moment M g q = v*mass M g) :
    jointWidth L M f p g q =
        (mass L f+mass M g)*(centered L f p u+centered M g q v)+
        (mass L f*mass M g)*sq (u+ -v) := by
    unfold jointWidth
    rw [quadratic_center L f p u hu,quadratic_center M g q v hv,hu,hv]
    unfold scatter sq
    let A := PE.var o
    let B := PE.var (s o)
    let U := PE.var (s (s o))
    let V := PE.var (s (s (s o)))
    let X := PE.var (s (s (s (s o))))
    let Y := PE.var (s (s (s (s (s o)))))
    exact polyCheck_sound (lookup [mass L f,mass M g,u,v,centered L f p u,centered M g q v]) (show polyCheck
        ((A+B)*(X+U*U*A+(Y+V*V*B))+ -((U*A+V*B)*(U*A+V*B)))
        ((A+B)*(X+Y)+(A*B)*((U+ -V)*(U+ -V))) = true from by decide +kernel)

theorem between_lower {α β : Type} (L : List α) (M : List β)
    (f p : α → F) (g q : β → F) (u v : F)
    (hu : moment L f p = u*mass L f) (hv : moment M g q = v*mass M g)
    (hf : ∀ j, ListOps.InL j L → 𝟘 ≤ f j) (hg : ∀ j, ListOps.InL j M → 𝟘 ≤ g j) :
    (mass L f*mass M g)*sq (u+ -v) ≤ jointWidth L M f p g q := by
    rw [merge_width L M f p g q u v hu hv]
    have h := c109_mul_nonneg (c109_add_nonneg (sumRL_nonneg L hf) (sumRL_nonneg M hg))
        (c109_add_nonneg (centered_nonneg L f p u hf) (centered_nonneg M g q v hg))
    have hh := TreeR.add_le_add_right ((mass L f*mass M g)*sq (u+ -v)) h
    rw [zero_add] at hh
    exact hh

end CNNA.RegionalWidth

namespace CNNA.RegionalWidth

local notation "F" => TreeR QStar
local notation "N" => OmegaNode TreeN.zero
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "C" => r173RotationCoord

theorem separated_lower {α β : Type} (L : List α) (M : List β)
    (f p : α → F) (g q : β → F) (u v d : F)
    (hu : moment L f p = u*mass L f) (hv : moment M g q = v*mass M g)
    (hf : ∀ j, ListOps.InL j L → 𝟘 ≤ f j) (hg : ∀ j, ListOps.InL j M → 𝟘 ≤ g j)
    (hd : 𝟘 ≤ d) (hsep : d ≤ u+ -v) :
    (mass L f*mass M g)*sq d ≤ jointWidth L M f p g q := by
    have hp := TreeR.le_trans hd hsep
    have hh := TreeR.mul_le_mul_of_nonneg_left hd hsep
    have hh2 := TreeR.mul_le_mul_of_nonneg_left hp hsep
    rw [mul_comm (u+ -v) d] at hh2
    have hs := TreeR.le_trans hh hh2
    exact TreeR.le_trans
        (TreeR.mul_le_mul_of_nonneg_left (c109_mul_nonneg (sumRL_nonneg L hf) (sumRL_nonneg M hg)) hs)
        (between_lower L M f p g q u v hu hv hf hg)

section Actual
variable (p : N) (c : Site) (b : TreeN) (z : C) (x : V p) (L : List TreeN)
variable (hz : r173RotationUnit z)
include hz
local notation "f" => channel p c x false
local notation "g" => channel p c x true

theorem observed_regional_lower (n : TreeN) (P Q : TreeN → F) (u v d : F)
    (hu : moment (L.map (fun j => n+j)) (channel p c (path p c b z x n) false) P =
        u*mass (L.map (fun j => n+j)) (channel p c (path p c b z x n) false))
    (hv : moment (L.map (fun j => n+j)) (channel p c (path p c b z x n) true) Q =
        v*mass (L.map (fun j => n+j)) (channel p c (path p c b z x n) true))
    (hd : 𝟘 ≤ d) (hsep : d ≤ u+ -v) :
    (total L f*total L g)*sq d ≤ jointWidth (L.map (fun j => n+j)) (L.map (fun j => n+j))
        (channel p c (path p c b z x n) false) P
        (channel p c (path p c b z x n) true) Q := by
    have hh := separated_lower _ _ _ P _ Q u v d hu hv
        (fun j _ => channel_nonneg p c (path p c b z x n) false j)
        (fun j _ => channel_nonneg p c (path p c b z x n) true j) hd hsep
    change (total (L.map (fun j => n+j)) (channel p c (path p c b z x n) false)*
        total (L.map (fun j => n+j)) (channel p c (path p c b z x n) true))*sq d ≤ _ at hh
    rw [(band_values p c b z x L hz false n).1,(band_values p c b z x L hz true n).1] at hh
    exact hh

end Actual
end CNNA.RegionalWidth

namespace CNNA.RegionalWidth
local notation "F" => TreeR QStar

theorem gap_after_read_error (u v a b e d : F)
    (hu : a+ -e ≤ u) (hv : v ≤ b+e) (hg : d+(e+e) ≤ a+ -b) :
    d ≤ u+ -v := by
    have hneg := TreeR.neg_le_neg hv
    have hh := TreeR.add_le_add hu hneg
    have he : (a+ -e)+ -(b+e) = (a+ -b)+ -(e+e) := by
        rw [neg_add,add_add_add_comm,← neg_add]
    rw [he] at hh
    have h₁ := TreeR.add_le_add_right (-(e+e)) hg
    rw [add_assoc,add_neg_cancel,add_zero] at h₁
    exact TreeR.le_trans h₁ hh

end CNNA.RegionalWidth
