import Phase3_0211.A01BinaryCalibration
import LocalStar.GlobalResistance
-- CR-dot-f579d47818ae4500899e5bf617b3ec52 (claim 704296e69f654d4495c9941e5005294d): accepted candidate file candidates/CR-dot-f579d47818ae4500899e5bf617b3ec52/704296e69f654d4495c9941e5005294d/Sharp.lean, body verbatim; integrated as native module Phase3_0216.CRf579Sharp.

open CSR CRing TField TOField ListOps

namespace LocalStar.Rootless

open LocalStar LocalStar.FTree

set_option maxRecDepth 16384
local instance : DecidableEq QStar := decEqK

private abbrev LL := A01.left
private abbrev RR := A01.right
private abbrev W := Word A01.Letter
private abbrev n2 : TreeN := TreeN.two
private abbrev n4 : TreeN := n2+n2
private abbrev n5 : TreeN := TreeN.succ n4
private abbrev n6 : TreeN := n4+n2
private abbrev n7 : TreeN := TreeN.succ n6
private abbrev n8 : TreeN := n4+n4
private abbrev n9 : TreeN := TreeN.succ n8
private abbrev n16 : TreeN := n8+n8
private abbrev n32 : TreeN := n16+n16
private abbrev n35 : TreeN := TreeN.succ (n32+n2)
private abbrev n37 : TreeN := TreeN.succ (n32+n4)
private abbrev n38 : TreeN := n32+n6
private abbrev n40 : TreeN := n32+n8
private abbrev n46 : TreeN := n40+n6
private abbrev n50 : TreeN := n32+n16+n2
private abbrev n56 : TreeN := n32+n16+n8
private abbrev n63 : TreeN := n56+n7
private abbrev n67 : TreeN := n63+n4
private abbrev n93 : TreeN := TreeN.succ (n50+n40+n2)
private abbrev n97 : TreeN := n93+n4
private abbrev n118 : TreeN := n56+n56+n6
private abbrev n122 : TreeN := n118+n4
private abbrev n305 : TreeN := n50*n6+n5
private abbrev n512 : TreeN := twoPow n9
private abbrev n610 : TreeN := n2*n305
private abbrev n2048 : TreeN := n4*n512

private abbrev q (n : TreeN) : QStar := natCast n
private abbrev rep (n : TreeN) (c : A01.Letter) : W := UnaryPath.iterate (List.cons c) n []

def sharpA : W := rep n38 LL
def sharpB : W := rep n8 RR
def sharpC : W := appL (rep n56 RR) [LL,RR,RR]
def sharpD : W := appL (rep n56 LL) [RR,LL,LL]

def sharpScale : QStar := inv A01.normalizer

theorem sharp_scale_pos : (𝟘 : QStar) < sharpScale := inv_pos A01.normalizer_pos

private theorem left_ne_right : LL ≠ RR := by decide +kernel

private theorem counted {u v a a' m : W} (h : DivergeAt u v a a' m) :
    globalR u v = natCast (K := QStar) (Word.depth a + Word.depth a') := by
    rw [globalR_lca h,depthQ_eq_natCast,depthQ_eq_natCast,natCast_add]

private theorem disjoint {a b : W} (h : Diverge a b) : DivergeAt a b a b [] :=
    ⟨(appL_nil a).symm,(appL_nil b).symm,h⟩

theorem sharp_count_AB : globalR sharpA sharpB = q n46 := by
    exact counted (disjoint (diverge_last (p := rep n37 LL) (p' := rep n7 RR) left_ne_right))

theorem sharp_count_AC : globalR sharpA sharpC = q n97 := by
    exact counted (disjoint (diverge_last (p := rep n37 LL)
        (p' := appL (rep n56 RR) [LL,RR]) left_ne_right))

theorem sharp_count_AD : globalR sharpA sharpD = q n93 := by
    exact counted ⟨rfl,rfl,diverge_last (p := rep n35 LL) (p' := rep n56 LL) left_ne_right⟩

theorem sharp_count_BC : globalR sharpB sharpC = q n63 := by
    exact counted ⟨rfl,rfl,diverge_last (p := rep n5 RR) (p' := rep n56 RR) (Ne.symm left_ne_right)⟩

theorem sharp_count_BD : globalR sharpB sharpD = q n67 := by
    exact counted (disjoint (diverge_last (p := rep n7 RR)
        (p' := appL (rep n56 LL) [RR,LL]) (Ne.symm left_ne_right)))

theorem sharp_count_CD : globalR sharpC sharpD = q n118 := by
    exact counted (disjoint (diverge_last (p := appL (rep n56 RR) [LL,RR])
        (p' := appL (rep n56 LL) [RR,LL]) (Ne.symm left_ne_right)))

private def num (a b : A01.Vertex) : QStar :=
    Option.elim a 𝟘 (fun i => Option.elim b 𝟘 (A01.inverseNumerator i))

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

private def z (n : TreeN) : TreeZ := TreeZ.ofN n

private def zg (a b : A01.Vertex) : TreeZ :=
    Option.elim a TreeZ.zeroZ (fun i =>
      Option.elim b TreeZ.zeroZ (fun j =>
        if i.1 = j.1 then
          Option.elim i.2 (Option.elim j.2 (z n50) (fun _ => z n40)) (fun c =>
            Option.elim j.2 (z n40) (fun d => if c = d then z n93 else z n32))
        else TreeZ.zeroZ))

private theorem cast_zero : TreeQ.ofZ (α := ChildOmega) TreeZ.zeroZ = 𝟘 :=
    of_decide_eq_true (inst := decEqK _ _) rfl

private theorem cast_neg (x : TreeZ) : TreeQ.ofZ (α := ChildOmega) (-x) = -TreeQ.ofZ x := by
    apply eq_of_add_neg_eq_zero
    rw [neg_neg,← TreeQ.ofZ_add,TreeZ.neg_add_cancel',cast_zero]

private theorem cast_zg (a b : A01.Vertex) : TreeQ.ofZ (zg a b) = num a b := by
    cases a with
    | none => exact cast_zero
    | some i =>
      cases b with
      | none => exact cast_zero
      | some j =>
        obtain ⟨i, c⟩ := i
        obtain ⟨j, d⟩ := j
        cases c <;> cases d <;> rfl

private def zr (a b : A01.Vertex) : TreeZ := zg a a + zg b b + -zg a b + -zg b a

private theorem cast_zr (a b : A01.Vertex) : TreeQ.ofZ (zr a b) = rnum a b := by
    unfold zr rnum
    simp only [TreeQ.ofZ_add,cast_neg,cast_zg]

private theorem num_of_zr {a b : A01.Vertex} {n : TreeN} (h : zr a b = z n) : rnum a b = q n := by
    rw [← cast_zr,h,z,← TreeQ.natCast_eq_ofZ]

private theorem numAB : rnum A01.A A01.B = q n50 := num_of_zr (by decide +kernel)
private theorem numAC : rnum A01.A A01.C = q n93 := num_of_zr (by decide +kernel)
private theorem numAD : rnum A01.A A01.D = q n93 := num_of_zr (by decide +kernel)
private theorem numBC : rnum A01.B A01.C = q n63 := num_of_zr (by decide +kernel)
private theorem numBD : rnum A01.B A01.D = q n63 := num_of_zr (by decide +kernel)
private theorem numCD : rnum A01.C A01.D = q n122 := num_of_zr (by decide +kernel)

def sharpError (u v : A01.Vertex) (a b : W) : QStar :=
    TOField.abs (A01.resistance u v + -(sharpScale * globalR a b))

private theorem error_eval {u v : A01.Vertex} {a b : W} {m n : TreeN}
    (huv : rnum u v = q m) (hab : globalR a b = q n) :
    sharpError u v a b = sharpScale * TOField.abs (q m + -q n) := by
    unfold sharpError
    rw [resistance_factor,huv,hab,← mul_neg,← left_distrib,abs_mul,
        abs_of_nonneg (nonneg_of_zero_le (TOField.le_of_lt sharp_scale_pos))]

private theorem abs_plus_four {m n : TreeN} (h : n4 + n = m) :
    TOField.abs (q m + -q n) = q n4 := by
    have he : q n4 + q n = q m := by rw [← natCast_add,h]
    rw [← he,add_assoc,add_neg_cancel,add_zero,abs_of_nonneg]
    exact nonneg_of_zero_le (show (𝟘 : QStar) ≤ q n4 from TOField.le_of_lt (natCast_pos (TreeN.zero_lt_succ _)))

private theorem abs_minus_four {m n : TreeN} (h : n4 + m = n) :
    TOField.abs (q m + -q n) = q n4 := by
    rw [← abs_plus_four h,← abs_neg (q n + -q m),neg_add,neg_neg,add_comm]

theorem sharp_error_AB : sharpError A01.A A01.B sharpA sharpB = sharpScale * q n4 := by
    rw [error_eval numAB sharp_count_AB,abs_plus_four (m := n50) (n := n46) rfl]

theorem sharp_error_AC : sharpError A01.A A01.C sharpA sharpC = sharpScale * q n4 := by
    rw [error_eval numAC sharp_count_AC,abs_minus_four (m := n93) (n := n97) rfl]

theorem sharp_error_AD : sharpError A01.A A01.D sharpA sharpD = 𝟘 := by
    rw [error_eval numAD sharp_count_AD,add_neg_cancel,abs_zero,mul_zero]

theorem sharp_error_BC : sharpError A01.B A01.C sharpB sharpC = 𝟘 := by
    rw [error_eval numBC sharp_count_BC,add_neg_cancel,abs_zero,mul_zero]

theorem sharp_error_BD : sharpError A01.B A01.D sharpB sharpD = sharpScale * q n4 := by
    rw [error_eval numBD sharp_count_BD,abs_minus_four (m := n63) (n := n67) rfl]

theorem sharp_error_CD : sharpError A01.C A01.D sharpC sharpD = sharpScale * q n4 := by
    rw [error_eval numCD sharp_count_CD,abs_plus_four (m := n122) (n := n118) rfl]

theorem sharp_scale_exact : sharpScale = q n512 * inv (q n305) := by
    have h2 : q n2 * q n305 = q n610 := by rw [← natCast_mul]
    have h512 : q n512 ≠ 𝟘 := LocalStar.ne_zero_of_pos (natCast_pos (TreeN.zero_lt_succ _))
    have h305 : q n305 ≠ 𝟘 := LocalStar.ne_zero_of_pos (natCast_pos (TreeN.zero_lt_succ _))
    have htwo : q n2 = 𝟙 + 𝟙 := natCast_cons _ _
    have hn : A01.normalizer = inv (q n512) * q n305 := by
        change A01.unit * TreeQ.ofZ (z n610) = _
        rw [z,← TreeQ.natCast_eq_ofZ]
        change A01.unit * q n610 = _
        have hu : A01.unit = eps (K := QStar) (TreeN.succ n9) := rfl
        have hv : eps (K := QStar) n9 = inv (q n512) :=
            congrArg (fun n : TreeN => inv (natCast (K := QStar) n)) (show twoPow n9 = n512 from rfl)
        rw [hu,← h2,← mul_assoc,htwo,left_distrib,mul_one,eps_succ_add,hv]
    apply TField.mul_left_cancel' (LocalStar.ne_zero_of_pos A01.normalizer_pos)
    unfold sharpScale
    rw [mul_inv_cancel' (LocalStar.ne_zero_of_pos A01.normalizer_pos)]
    calc
        𝟙 = (inv (q n512) * q n512) * (q n305 * inv (q n305)) := by
            rw [inv_mul_cancel' h512,mul_inv_cancel' h305,one_mul]
        _ = A01.normalizer * (q n512 * inv (q n305)) := by
            rw [hn,mul_assoc (inv (q n512)),mul_assoc (inv (q n512)),
                mul_left_comm (q n512) (q n305)]

theorem sharp_radius_exact : sharpScale * q n4 = q n2048 * inv (q n305) := by
    have h : q n4 * q n512 = q n2048 := (natCast_mul n4 n512).symm.trans
        (congrArg (natCast (K := QStar)) (show n4 * n512 = n2048 from rfl))
    rw [sharp_scale_exact,mul_comm (q n512 * inv (q n305)),← mul_assoc,h]

theorem sharp_attainment (e : QStar) :
    (sharpError A01.A A01.B sharpA sharpB ≤ e ∧
     sharpError A01.A A01.C sharpA sharpC ≤ e ∧
     sharpError A01.A A01.D sharpA sharpD ≤ e ∧
     sharpError A01.B A01.C sharpB sharpC ≤ e ∧
     sharpError A01.B A01.D sharpB sharpD ≤ e ∧
     sharpError A01.C A01.D sharpC sharpD ≤ e) ↔ q n2048 * inv (q n305) ≤ e := by
    rw [sharp_error_AB,sharp_error_AC,sharp_error_AD,sharp_error_BC,sharp_error_BD,sharp_error_CD,
        ← sharp_radius_exact]
    constructor
    · exact fun h => h.1
    · intro h
      have h0 := TOField.le_trans (TOField.le_of_lt (mul_pos sharp_scale_pos
        (natCast_pos (TreeN.zero_lt_succ _)))) h
      exact ⟨h,h,h0,h0,h,h⟩

theorem sharp_actual_resistance_table :
    A01.resistance A01.A A01.B = sharpScale * q n50 ∧
    A01.resistance A01.A A01.C = sharpScale * q n93 ∧
    A01.resistance A01.A A01.D = sharpScale * q n93 ∧
    A01.resistance A01.B A01.C = sharpScale * q n63 ∧
    A01.resistance A01.B A01.D = sharpScale * q n63 ∧
    A01.resistance A01.C A01.D = sharpScale * q n122 := by
    simp only [resistance_factor,numAB,numAC,numAD,numBC,numBD,numCD,and_self]

end LocalStar.Rootless
