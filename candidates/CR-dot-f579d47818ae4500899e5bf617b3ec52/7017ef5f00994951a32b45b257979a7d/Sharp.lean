import Phase3_0211.A01BinaryCalibration
import LocalStar.GlobalResistance

open CSR CRing TField TOField ListOps

namespace LocalStar.Rootless

open LocalStar LocalStar.FTree

set_option maxRecDepth 16384
local instance : DecidableEq QStar := decEqK

private abbrev LL := A01.left
private abbrev RR := A01.right
private abbrev W := Word A01.Letter
private abbrev tn (n : Nat) : TreeN := List.replicate n UnitChild.only
private abbrev q (n : Nat) : QStar := natCast (tn n)
private abbrev rep (n : Nat) (c : A01.Letter) : W := List.replicate n c

def sharpA : W := rep 38 LL
def sharpB : W := rep 8 RR
def sharpC : W := appL (rep 56 RR) [LL,RR,RR]
def sharpD : W := appL (rep 56 LL) [RR,LL,LL]

def sharpScale : QStar := inv A01.normalizer

theorem sharp_scale_pos : (𝟘 : QStar) < sharpScale := inv_pos A01.normalizer_pos

private theorem left_ne_right : LL ≠ RR := by decide +kernel

private theorem counted {u v a a' m : W} (h : DivergeAt u v a a' m) :
    globalR u v = natCast (K := QStar) (Word.depth a + Word.depth a') := by
    rw [globalR_lca h,depthQ_eq_natCast,depthQ_eq_natCast,natCast_add]

private theorem disjoint {a b : W} (h : Diverge a b) : DivergeAt a b a b [] :=
    ⟨(appL_nil a).symm,(appL_nil b).symm,h⟩

theorem sharp_count_AB : globalR sharpA sharpB = q 46 := by
    exact counted (disjoint (diverge_last (p := rep 37 LL) (p' := rep 7 RR) left_ne_right))

theorem sharp_count_AC : globalR sharpA sharpC = q 97 := by
    exact counted (disjoint (diverge_last (p := rep 37 LL)
        (p' := appL (rep 56 RR) [LL,RR]) left_ne_right))

theorem sharp_count_AD : globalR sharpA sharpD = q 93 := by
    exact counted ⟨rfl,rfl,diverge_last (p := rep 35 LL) (p' := rep 56 LL) left_ne_right⟩

theorem sharp_count_BC : globalR sharpB sharpC = q 63 := by
    exact counted ⟨rfl,rfl,diverge_last (p := rep 5 RR) (p' := rep 56 RR) (Ne.symm left_ne_right)⟩

theorem sharp_count_BD : globalR sharpB sharpD = q 67 := by
    exact counted (disjoint (diverge_last (p := rep 7 RR)
        (p' := appL (rep 56 LL) [RR,LL]) (Ne.symm left_ne_right)))

theorem sharp_count_CD : globalR sharpC sharpD = q 118 := by
    exact counted (disjoint (diverge_last (p := appL (rep 56 RR) [LL,RR])
        (p' := appL (rep 56 LL) [RR,LL]) (Ne.symm left_ne_right)))

private def num (a b : A01.Vertex) : QStar :=
    match a,b with
    | some i,some j => A01.inverseNumerator i j
    | _,_ => 𝟘

private def rnum (a b : A01.Vertex) : QStar :=
    num a a + num b b + -num a b + -num b a

private theorem green_factor (a b : A01.Vertex) : A01.green a b = sharpScale * num a b := by
    cases a <;> cases b
    · exact (mul_zero _).symm
    · exact (mul_zero _).symm
    · exact (mul_zero _).symm
    · rfl

private theorem resistance_factor (a b : A01.Vertex) : A01.resistance a b = sharpScale * rnum a b := by
    unfold A01.resistance rnum
    simp only [green_factor,left_distrib,mul_neg]

private def z (n : Nat) : TreeZ := TreeZ.ofN (tn n)

private def zg (a b : A01.Vertex) : TreeZ :=
    match a,b with
    | some i,some j => if i.1 = j.1 then
        match i.2,j.2 with
        | none,none => z 50
        | none,some _ | some _,none => z 40
        | some c,some d => if c = d then z 93 else z 32
      else TreeZ.zeroZ
    | _,_ => TreeZ.zeroZ

private theorem cast_zero : TreeQ.ofZ (α := ChildOmega) TreeZ.zeroZ = 𝟘 :=
    of_decide_eq_true (inst := decEqK _ _) rfl

private theorem cast_neg (x : TreeZ) : TreeQ.ofZ (α := ChildOmega) (-x) = -TreeQ.ofZ x := by
    apply eq_of_add_neg_eq_zero
    rw [neg_neg,← TreeQ.ofZ_add,TreeZ.neg_add_cancel',cast_zero]

private theorem cast_zg (a b : A01.Vertex) : TreeQ.ofZ (zg a b) = num a b := by
    cases a <;> cases b
    · exact cast_zero
    · exact cast_zero
    · exact cast_zero
    · rfl

private def zr (a b : A01.Vertex) : TreeZ := zg a a + zg b b + -zg a b + -zg b a

private theorem cast_zr (a b : A01.Vertex) : TreeQ.ofZ (zr a b) = rnum a b := by
    unfold zr rnum
    simp only [TreeQ.ofZ_add,cast_neg,cast_zg]

private theorem num_of_zr {a b : A01.Vertex} {n : Nat} (h : zr a b = z n) : rnum a b = q n := by
    rw [← cast_zr,h,z,← TreeQ.natCast_eq_ofZ]

private theorem numAB : rnum A01.A A01.B = q 50 := num_of_zr (by decide +kernel)
private theorem numAC : rnum A01.A A01.C = q 93 := num_of_zr (by decide +kernel)
private theorem numAD : rnum A01.A A01.D = q 93 := num_of_zr (by decide +kernel)
private theorem numBC : rnum A01.B A01.C = q 63 := num_of_zr (by decide +kernel)
private theorem numBD : rnum A01.B A01.D = q 63 := num_of_zr (by decide +kernel)
private theorem numCD : rnum A01.C A01.D = q 122 := num_of_zr (by decide +kernel)

def sharpError (u v : A01.Vertex) (a b : W) : QStar :=
    TOField.abs (A01.resistance u v + -(sharpScale * globalR a b))

private theorem error_eval {u v : A01.Vertex} {a b : W} {m n : Nat}
    (huv : rnum u v = q m) (hab : globalR a b = q n) :
    sharpError u v a b = sharpScale * TOField.abs (q m + -q n) := by
    unfold sharpError
    rw [resistance_factor,huv,hab,← mul_neg,← left_distrib,abs_mul,
        abs_of_nonneg (nonneg_of_zero_le (TOField.le_of_lt sharp_scale_pos))]

private theorem abs_plus_four {m n : Nat} (h : tn 4 + tn n = tn m) :
    TOField.abs (q m + -q n) = q 4 := by
    have he : q 4 + q n = q m := by rw [← natCast_add,h]
    rw [← he,add_assoc,add_neg_cancel,add_zero,abs_of_nonneg]
    exact nonneg_of_zero_le (show (𝟘 : QStar) ≤ q 4 from TOField.le_of_lt (natCast_pos (TreeN.zero_lt_succ _)))

private theorem abs_minus_four {m n : Nat} (h : tn 4 + tn m = tn n) :
    TOField.abs (q m + -q n) = q 4 := by
    rw [← abs_plus_four h,← abs_neg (q n + -q m),neg_add,neg_neg,add_comm]

theorem sharp_error_AB : sharpError A01.A A01.B sharpA sharpB = sharpScale * q 4 := by
    rw [error_eval numAB sharp_count_AB,abs_plus_four rfl]

theorem sharp_error_AC : sharpError A01.A A01.C sharpA sharpC = sharpScale * q 4 := by
    rw [error_eval numAC sharp_count_AC,abs_minus_four rfl]

theorem sharp_error_AD : sharpError A01.A A01.D sharpA sharpD = 𝟘 := by
    rw [error_eval numAD sharp_count_AD,add_neg_cancel,abs_zero,mul_zero]

theorem sharp_error_BC : sharpError A01.B A01.C sharpB sharpC = 𝟘 := by
    rw [error_eval numBC sharp_count_BC,add_neg_cancel,abs_zero,mul_zero]

theorem sharp_error_BD : sharpError A01.B A01.D sharpB sharpD = sharpScale * q 4 := by
    rw [error_eval numBD sharp_count_BD,abs_minus_four rfl]

theorem sharp_error_CD : sharpError A01.C A01.D sharpC sharpD = sharpScale * q 4 := by
    rw [error_eval numCD sharp_count_CD,abs_plus_four rfl]

theorem sharp_scale_exact : sharpScale = q 512 * inv (q 305) := by
    have h2 : q 2 * q 305 = q 610 := by rw [← natCast_mul]; rfl
    have h512 : q 512 ≠ 𝟘 := LocalStar.ne_zero_of_pos (natCast_pos (TreeN.zero_lt_succ _))
    have h305 : q 305 ≠ 𝟘 := LocalStar.ne_zero_of_pos (natCast_pos (TreeN.zero_lt_succ _))
    have htwo : q 2 = 𝟙 + 𝟙 := natCast_cons _ _
    have hn : A01.normalizer = inv (q 512) * q 305 := by
        change A01.unit * TreeQ.ofZ (z 610) = _
        rw [z,← TreeQ.natCast_eq_ofZ]
        change A01.unit * q 610 = _
        have hu : A01.unit = eps (K := QStar) (TreeN.succ (tn 9)) := rfl
        have hv : eps (K := QStar) (tn 9) = inv (q 512) :=
            congrArg (fun n : TreeN => inv (natCast (K := QStar) n)) (show twoPow (tn 9) = tn 512 from rfl)
        rw [hu,← h2,← mul_assoc,htwo,left_distrib,mul_one,eps_succ_add,hv]
    apply TField.mul_left_cancel' (LocalStar.ne_zero_of_pos A01.normalizer_pos)
    unfold sharpScale
    rw [mul_inv_cancel' (LocalStar.ne_zero_of_pos A01.normalizer_pos)]
    calc
        𝟙 = (inv (q 512) * q 512) * (q 305 * inv (q 305)) := by
            rw [inv_mul_cancel' h512,mul_inv_cancel' h305,one_mul]
        _ = A01.normalizer * (q 512 * inv (q 305)) := by
            rw [hn,mul_assoc (inv (q 512)),mul_assoc (inv (q 512)),
                mul_left_comm (q 512) (q 305)]

theorem sharp_radius_exact : sharpScale * q 4 = q 2048 * inv (q 305) := by
    have h : q 4 * q 512 = q 2048 := (natCast_mul (tn 4) (tn 512)).symm.trans
        (congrArg (natCast (K := QStar)) (show tn 4 * tn 512 = tn 2048 from rfl))
    rw [sharp_scale_exact,mul_comm (q 512 * inv (q 305)),← mul_assoc,h]

theorem sharp_attainment (e : QStar) :
    (sharpError A01.A A01.B sharpA sharpB ≤ e ∧
     sharpError A01.A A01.C sharpA sharpC ≤ e ∧
     sharpError A01.A A01.D sharpA sharpD ≤ e ∧
     sharpError A01.B A01.C sharpB sharpC ≤ e ∧
     sharpError A01.B A01.D sharpB sharpD ≤ e ∧
     sharpError A01.C A01.D sharpC sharpD ≤ e) ↔ q 2048 * inv (q 305) ≤ e := by
    rw [sharp_error_AB,sharp_error_AC,sharp_error_AD,sharp_error_BC,sharp_error_BD,sharp_error_CD,
        ← sharp_radius_exact]
    constructor
    · exact fun h => h.1
    · intro h
      have h0 := TOField.le_trans (TOField.le_of_lt (mul_pos sharp_scale_pos
        (natCast_pos (TreeN.zero_lt_succ _)))) h
      exact ⟨h,h,h0,h0,h,h⟩

theorem sharp_actual_resistance_table :
    A01.resistance A01.A A01.B = sharpScale * q 50 ∧
    A01.resistance A01.A A01.C = sharpScale * q 93 ∧
    A01.resistance A01.A A01.D = sharpScale * q 93 ∧
    A01.resistance A01.B A01.C = sharpScale * q 63 ∧
    A01.resistance A01.B A01.D = sharpScale * q 63 ∧
    A01.resistance A01.C A01.D = sharpScale * q 122 := by
    simp only [resistance_factor,numAB,numAC,numAD,numBC,numBD,numCD,and_self]

end LocalStar.Rootless
