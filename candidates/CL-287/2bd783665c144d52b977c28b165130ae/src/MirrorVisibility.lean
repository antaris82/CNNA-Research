import Recombination

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit ListOps
open CNNA.TwinMirror CNNA.MirrorReadout CNNA.Recombination CNNA.MirrorOverlap
namespace CNNA.MirrorVisibility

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

theorem mix_total (u v : C) : D (plusOut u v)+D (minusOut u v) = D u+D v := by
    have he : D (plusOut u v)+D (minusOut u v) = (half*half+half*half)*(D u+D v) := by
        let A := PE.var o
        let B := PE.var (s o)
        let X := PE.var (s (s o))
        let Y := PE.var (s (s (s o)))
        let T := PE.var (s (s (s (s o))))
        let p := T*(A+X)
        let q := T*(B+Y)
        let r := T*(X+ -A)
        let w := T*(Y+ -B)
        exact polyCheck_sound (lookup [u.1,u.2,v.1,v.2,half]) (show polyCheck
            (p*p+q*q+(r*r+w*w)) ((T*T+T*T)*((A*A+B*B)+(X*X+Y*Y))) = true from by decide +kernel)
    rw [he,half_sq,c109_half_double,one_mul]

theorem mix_contrast (u v : C) :
        D (plusOut u v)+ -(D (minusOut u v)) = (mirror u v).1+(mirror u v).1 := by
    have he : D (plusOut u v)+ -(D (minusOut u v)) =
            (half*half+half*half)*((mirror u v).1+(mirror u v).1) := by
        let A := PE.var o
        let B := PE.var (s o)
        let X := PE.var (s (s o))
        let Y := PE.var (s (s (s o)))
        let T := PE.var (s (s (s (s o))))
        let p := T*(A+X)
        let q := T*(B+Y)
        let r := T*(X+ -A)
        let w := T*(Y+ -B)
        let c := X*A+ -((-Y)*B)
        exact polyCheck_sound (lookup [u.1,u.2,v.1,v.2,half]) (show polyCheck
            (p*p+q*q+ -(r*r+w*w)) ((T*T+T*T)*(c+c)) = true from by decide +kernel)
    rw [he,half_sq,c109_half_double,one_mul]

theorem mirror_rotate (q u v : C) : mirror (M q u) v = M q (mirror u v) := by
    unfold mirror
    rw [← r173Rotation_mul_assoc,r173Rotation_mul_comm (I v) q,r173Rotation_mul_assoc]

theorem unit_sum (q u v : C) (hq : r173RotationUnit q) :
        D (plusOut (M q u) v)+D (minusOut (M q u) v) = D u+D v := by
    rw [mix_total,r173Rotation_norm_mul]
    change D q = 𝟙 at hq
    rw [hq,one_mul]

theorem mix_weight (q u v : C) (m : F) (z : C) (hq : r173RotationUnit q)
        (hu : D u = m*c109Half) (hv : D v = m*c109Half)
        (hm : mirror u v = M (creal (m*c109Half)) z) :
        D (plusOut (M q u) v)+D (minusOut (M q u) v) = m ∧
        D (plusOut (M q u) v)+ -(D (minusOut (M q u) v)) = (M q (M (creal m) z)).1 := by
    constructor
    · rw [unit_sum q u v hq,hu,hv,← left_distrib,c109_half_double,mul_one]
    · rw [mix_contrast,mirror_rotate,hm]
      have h : (M q (M (creal (m*c109Half)) z)).1 = c109Half*(M q (M (creal m) z)).1 := by
        rw [mul_comm m c109Half,creal_mul,r173Rotation_mul_assoc,
            ← r173Rotation_mul_assoc q (creal c109Half),r173Rotation_mul_comm q (creal c109Half),
            r173Rotation_mul_assoc,creal_scale]
        rfl
      rw [h,← right_distrib,c109_half_double,one_mul]

theorem mem_of_InL {α : Type} {j : α} {L : List α} (h : InL j L) : j ∈ L := by
    induction L with
    | nil => exact False.elim h
    | cons k ks ih =>
        rcases h with h | h
        · exact List.mem_cons.mpr (.inl h)
        · exact List.mem_cons.mpr (.inr (ih h))

variable (p : N) (b : TreeN) (z q : C)

def state (n : TreeN) : H p := TwinMirror.orbit p b z (preparation p half) n

def totalMass {n : TreeN} (L : List (Slot n)) : F := sumRL L (weight b)

def overlapRead {n : TreeN} (L : List (Slot n)) : C :=
    csum L (fun j => M (creal (weight b j)) (csq (outletPhase U z (index j))))

def outputPlus {n : TreeN} (L : List (Slot n)) :=
    sumRL L (fun j => D (left p j (maskGate p q (state p b z n) L)))

def outputMinus {n : TreeN} (L : List (Slot n)) :=
    sumRL L (fun j => D (right p j (maskGate p q (state p b z n) L)))

theorem slot_weight (hz : r173RotationUnit z) (hq : r173RotationUnit q) {n : TreeN}
        (L : List (Slot n)) (hd : L.Pairwise (fun i j => age i ≠ age j)) (j : Slot n) (hj : j ∈ L) :
        D (left p j (maskGate p q (state p b z n) L))+
        D (right p j (maskGate p q (state p b z n) L)) = weight b j ∧
        D (left p j (maskGate p q (state p b z n) L))+
          -(D (right p j (maskGate p q (state p b z n) L))) =
        (M q (M (creal (weight b j)) (csq (outletPhase U z (index j))))).1 := by
    obtain ⟨hl,hr⟩ := mask_on p q hq (state p b z n) j L hd hj
    rw [hl,hr,left_read,right_read]
    change D (plusOut (M q (leftRead p b z half j)) (rightRead p b z half j))+
        D (minusOut (M q (leftRead p b z half j)) (rightRead p b z half j)) = weight b j ∧ _
    obtain ⟨h₁,h₂⟩ := actual_norms p b z half hz j
    have h₃ := actual_mirror p b z half hz j
    rw [half_sq] at h₁ h₂ h₃
    exact mix_weight _ _ _ _ _ hq h₁ h₂ h₃

theorem mask_total (hz : r173RotationUnit z) (hq : r173RotationUnit q) {n : TreeN}
        (L : List (Slot n)) (hd : L.Pairwise (fun i j => age i ≠ age j)) :
        outputPlus p b z q L+outputMinus p b z q L = totalMass b L := by
    unfold outputPlus outputMinus totalMass
    rw [← sumRL_add]
    exact sumRL_congr L (fun j hj => (slot_weight p b z q hz hq L hd j (mem_of_InL hj)).1)

theorem sum_neg {α : Type} (L : List α) (f : α → F) : sumRL L (fun k => -f k) = -(sumRL L f) := by
    induction L with
    | nil => exact neg_zero.symm
    | cons j js ih => rw [sumRL_cons,sumRL_cons,ih,neg_add]

theorem mask_contrast (hz : r173RotationUnit z) (hq : r173RotationUnit q) {n : TreeN}
        (L : List (Slot n)) (hd : L.Pairwise (fun i j => age i ≠ age j)) :
        outputPlus p b z q L+ -(outputMinus p b z q L) = (M q (overlapRead b z L)).1 := by
    unfold outputPlus outputMinus overlapRead
    rw [← sum_neg,← sumRL_add,← csum_mul_left]
    exact sumRL_congr L (fun j hj => (slot_weight p b z q hz hq L hd j (mem_of_InL hj)).2)

end CNNA.MirrorVisibility
