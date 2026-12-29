import Rootless_Global.G579HistoricalCliffordRelations
import LocalStar.Wedge

open CSR CRing TField TOField FinSum
open LocalStar LocalStar.Rootless LocalStar.PLie LocalStar.PolyId LocalStar.Zorn

namespace CNNA.PaperC.StageDefect

variable {n : TreeN}

def outside (A B : Child n → Bool) : Child n → Bool := fun i => A i && !B i

private def inside (A B : Child n → Bool) : Child n → Bool := fun i => B i && A i

def stage (B : Child n → Bool) : Op n :=
    opSub (opSmul (inv (card (K := QStar) n B + 𝟙)) (opSub (respR B) (respP B)))
        (respP B)

def defect (A B : Child n → Bool) : Op n :=
    fun x y => opMul (stage B) (comm (respR B) (respR A)) x y +
        opMul (comm (respR B) (respR A)) (stage B) x y

def frobeniusSq (X : Op n) : QStar :=
    sumV n (fun u => sumV n (fun w => X u w * X u w))

theorem stage_four (B : Child four → Bool) : stage B = r160StageReflection B := rfl

private theorem symm_stage (B : Child n → Bool) : IsSymm (stage B) := by
    intro x y
    unfold stage opSub opSmul
    dsimp only
    rw [respR_symm B x y, respP_symm B x y]

private theorem mean_sum (B : Child n → Bool) (hb : ∃ i, B i = true)
        (f : LV n → QStar) :
        card (K := QStar) n B * meanA B f = sumC n (fun i => ind (K := QStar) (B i) * f (LV.leaf i)) := by
    obtain ⟨i, hi⟩ := hb
    unfold meanA
    rw [← mul_assoc, mul_inv_self (card_ne_zero (K := QStar) hi), one_mul]

private theorem longitudinal (B : Child n → Bool) (hb : ∃ i, B i = true)
        (f : LV n → QStar) (x : LV n) :
        act (respR B) f x + -act (respP B) f x =
            sigR B x * (meanA B f + -f LV.center) := by
    cases x with
    | center =>
        rw [act_respR_center, act_respP_center, neg_zero, add_zero]
        change -sumC n (fun j => ind (B j) * (f (LV.leaf j) + -f LV.center)) =
            -card (K := QStar) n B * (meanA B f + -f LV.center)
        have h (j : Child n) :
                ind (B j) * (f (LV.leaf j) + -f LV.center) =
                    ind (B j) * f (LV.leaf j) + -(ind (B j) * f LV.center) := by
            rw [left_distrib, mul_neg]
        rw [sumC_congr h, sumC_sub, sumC_mul_right, ← card_eq_sum (K := QStar) n B,
            neg_mul, left_distrib, mul_neg, mean_sum B hb f]
    | leaf i =>
        rw [act_respR_leaf, act_respP_leaf]
        change ind (K := QStar) (B i) * (f (LV.leaf i) + -f LV.center) +
            -(ind (K := QStar) (B i) * (f (LV.leaf i) + -meanA B f)) =
                ind (K := QStar) (B i) * (meanA B f + -f LV.center)
        exact polyCheck_sound (lookup [ind (K := QStar) (B i), f (LV.leaf i), f LV.center, meanA B f])
            (show polyCheck
                (vv i0 * (vv i1 + -vv i2) + -(vv i0 * (vv i1 + -vv i3)))
                (vv i0 * (vv i3 + -vv i2)) = true from by decide +kernel)

private theorem projected (A B : Child n → Bool) (hb : ∃ i, B i = true) (x : LV n) :
        act (respP B) (sigR A) x =
            sigR (inside A B) x + -(sigR B x * meanA B (sigR A)) := by
    cases x with
    | center =>
        have hc : card (K := QStar) n B * meanA B (sigR A) = card (K := QStar) n (inside A B) := by
            rw [mean_sum B hb, card_eq_sum (K := QStar) n (inside A B)]
            exact sumC_congr fun i => (ind_and (K := QStar) (B i) (A i)).symm
        rw [act_respP_center]
        change (𝟘 : QStar) = -card (K := QStar) n (inside A B) + -(-card (K := QStar) n B * meanA B (sigR A))
        rw [neg_mul, hc, neg_neg, neg_add_cancel]
    | leaf i =>
        rw [act_respP_leaf]
        change ind (K := QStar) (B i) * (ind (A i) + -meanA B (sigR A)) =
            ind (B i && A i) + -(ind (K := QStar) (B i) * meanA B (sigR A))
        rw [ind_and, left_distrib, mul_neg]

private theorem stage_action (B : Child n → Bool) (f : LV n → QStar) (x : LV n) :
        act (stage B) f x = inv (card (K := QStar) n B + 𝟙) *
            (act (respR B) f x + -act (respP B) f x) + -act (respP B) f x := by
    let V : Op n := fun i _ => f i
    have e : opMul (stage B) V x x = inv (card (K := QStar) n B + 𝟙) *
            (opMul (respR B) V x x + -opMul (respP B) V x x) + -opMul (respP B) V x x := by
        unfold stage
        rw [opMul_sub_left, opMul_smul_left, opMul_sub_left]
    exact e

private def coeff (A B : Child n → Bool) : QStar :=
    inv (card (K := QStar) n B + 𝟙) * (meanA B (sigR A) + -sigR A LV.center) + meanA B (sigR A)

private theorem on_selection (A B : Child n → Bool) (hb : ∃ i, B i = true) (x : LV n) :
        act (stage B) (sigR A) x = coeff A B * sigR B x + -sigR (inside A B) x := by
    rw [stage_action, longitudinal B hb, projected A B hb]
    unfold coeff
    exact polyCheck_sound (lookup [inv (card (K := QStar) n B + 𝟙), sigR B x, meanA B (sigR A),
        sigR A LV.center, sigR (inside A B) x])
        (show polyCheck
            (vv i0 * (vv i1 * (vv i2 + -vv i3)) + -(vv i4 + -(vv i1 * vv i2)))
            ((vv i0 * (vv i2 + -vv i3) + vv i2) * vv i1 + -vv i4) = true
            from by decide +kernel)

private theorem on_longitudinal (B : Child n → Bool) (hb : ∃ i, B i = true) (x : LV n) :
        act (stage B) (sigR B) x = sigR B x := by
    obtain ⟨i, hi⟩ := hb
    have hmean : meanA B (sigR B) = 𝟙 := by
        have hconst (j : Child n) (hj : B j = true) :
                sigR B (LV.leaf j) = sigR B (LV.leaf i) := by
            change ind (K := QStar) (B j) = ind (K := QStar) (B i)
            rw [hj, hi]
        rw [meanA_const B hi (sigR B) hconst]
        change ind (K := QStar) (B i) = 𝟙
        rw [hi, ind_true]
    have hn : card (K := QStar) n B + 𝟙 ≠ 𝟘 :=
        LocalStar.ne_zero_of_pos (TOField.lt_trans (card_pos (K := QStar) hi)
            (TOField.lt_add_of_pos_right TOField.zero_lt_one))
    have hc : coeff B B = 𝟙 + 𝟙 := by
        change inv (card (K := QStar) n B + 𝟙) * (meanA B (sigR B) + -(-card (K := QStar) n B)) +
            meanA B (sigR B) = (𝟙 : QStar) + 𝟙
        rw [hmean, neg_neg, add_comm (𝟙 : QStar) (card (K := QStar) n B), inv_mul_self hn]
    have hbb : inside B B = B := by
        funext j
        change (B j && B j) = B j
        cases B j <;> rfl
    rw [on_selection B B ⟨i, hi⟩, hc, hbb, two_mul', add_assoc, add_neg_cancel, add_zero]

private theorem split_selection (A B : Child n → Bool) (x : LV n) :
        sigR A x = sigR (outside A B) x + sigR (inside A B) x := by
    have sub : ∀ i, inside A B i = true → A i = true :=
        fun i hi => ((and_true_iff' (B i) (A i)).mp hi).2
    have hd : (fun i => A i && !inside A B i) = outside A B := by
        funext i
        change (A i && !(B i && A i)) = (A i && !B i)
        cases A i <;> cases B i <;> rfl
    have he := sigR_split sub x
    rwa [hd] at he

private theorem left_wedge (S : Op n) (u v : LV n → QStar) (x y : LV n) :
        opMul S (wedge u v) x y =
            act S u x * v y + -(act S v x * u y) := by
    unfold opMul wedge act
    rw [← sumV_mul_right, ← sumV_mul_right, ← sumV_sub]
    apply sumV_congr
    intro z
    rw [left_distrib, mul_neg, mul_assoc (S x z) (u z) (v y),
        mul_assoc (S x z) (v z) (u y)]

private theorem right_wedge (S : Op n) (hs : IsSymm S) (u v : LV n → QStar) (x y : LV n) :
        opMul (wedge u v) S x y =
            u x * act S v y + -(v x * act S u y) := by
    unfold opMul wedge act
    rw [← sumV_mul_left, ← sumV_mul_left, ← sumV_sub]
    apply sumV_congr
    intro z
    rw [hs z y, right_distrib, neg_mul, mul_assoc (u x) (v z) (S y z),
        mul_assoc (v x) (u z) (S y z), mul_comm (v z) (S y z), mul_comm (u z) (S y z)]

private theorem defect_nonempty (A B : Child n → Bool) (hb : ∃ i, B i = true)
        (x y : LV n) : defect A B x y = comm (respR B) (respR (outside A B)) x y := by
    have hk : comm (respR B) (respR A) = wedge (sigR B) (sigR A) :=
        funext fun u => funext fun v => comm_respR_wedge A B u v
    unfold defect
    rw [hk, left_wedge, right_wedge _ (symm_stage B),
        on_longitudinal B hb x, on_longitudinal B hb y,
        on_selection A B hb x, on_selection A B hb y,
        split_selection A B x, split_selection A B y, comm_respR_wedge]
    unfold wedge
    exact polyCheck_sound (lookup [sigR B x, sigR B y, sigR (outside A B) x,
        sigR (outside A B) y, sigR (inside A B) x, sigR (inside A B) y, coeff A B])
        (show polyCheck
            ((vv i0 * (vv i3 + vv i5) + -((vv i6 * vv i0 + -vv i4) * vv i1)) +
                (vv i0 * (vv i6 * vv i1 + -vv i5) + -((vv i2 + vv i4) * vv i1)))
            (vv i0 * vv i3 + -(vv i2 * vv i1)) = true from by decide +kernel)

theorem defect_eq (A B : Child n → Bool) :
        defect A B = comm (respR B) (respR (outside A B)) := by
    funext x y
    cases h : anyC n B with
    | true => exact defect_nonempty A B ((anyC_true_iff n B).mp h) x y
    | false =>
        have hz := respR_empty B ((anyC_false_iff n B).mp h)
        have hk : IsZeroOp (comm (respR B) (respR A)) := comm_zero_left hz
        have hd : IsZeroOp (comm (respR B) (respR (outside A B))) := comm_zero_left hz
        have hl : opMul (stage B) (comm (respR B) (respR A)) x y = 𝟘 :=
            sumV_eq_zero fun z => by rw [hk z y, mul_zero]
        have hr : opMul (comm (respR B) (respR A)) (stage B) x y = 𝟘 :=
            sumV_eq_zero fun z => by rw [hk x z, zero_mul]
        unfold defect
        rw [hl, hr, add_zero, hd x y]

theorem defect_wedge (A B : Child n → Bool) (x y : LV n) :
        defect A B x y = wedge (sigR B) (sigR (outside A B)) x y := by
    rw [defect_eq, comm_respR_wedge]

theorem outside_column (A B : Child n → Bool) (j : Child n)
        (ha : A j = true) (hb : B j = false) (x : LV n) :
        defect A B x (LV.leaf j) = sigR B x := by
    have hd : outside A B j = true := (and_not_true_iff _ _).mpr ⟨ha, hb⟩
    rw [defect_wedge]
    change sigR B x * ind (outside A B j) + -(sigR (outside A B) x * ind (B j)) = _
    rw [hd, hb, ind_true, ind_false, mul_one, mul_zero, neg_zero, add_zero]

theorem defect_zero_iff (A B : Child n → Bool) :
        IsZeroOp (defect A B) ↔
            (∀ i, B i = false) ∨ (∀ i, A i = true → B i = true) := by
    rw [defect_eq]
    constructor
    · intro hz
      cases hb : anyC n B with
      | false => exact Or.inl ((anyC_false_iff n B).mp hb)
      | true =>
        cases exists_diff_or A B with
        | inr h => exact Or.inr h
        | inl h =>
            obtain ⟨i, ha, hi⟩ := h
            have hd : outside A B i = true :=
                (and_not_true_iff (A i) (B i)).mpr ⟨ha, hi⟩
            have he : B = outside A B :=
                (commRR_zero_iff (A := B) (B := outside A B)
                    ((anyC_true_iff n B).mp hb) ⟨i, hd⟩).mp hz
            have hh : B i = true := (congrFun he i).trans hd
            exact False.elim (bool_ne_true hi hh)
    · intro h
      cases h with
      | inl hb => exact comm_zero_left (respR_empty B hb)
      | inr sub =>
        have hd (i : Child n) : outside A B i = false := by
            unfold outside
            cases ha : A i with
            | false => rfl
            | true => exact congrArg (fun t : Bool => true && !t) (sub i ha)
        exact comm_zero_right (respR_empty (outside A B) hd)

theorem anticomm_iff (A B : Child n → Bool) :
        opMul (stage B) (comm (respR B) (respR A)) =
            opSmul (-𝟙) (opMul (comm (respR B) (respR A)) (stage B)) ↔
            (∀ i, B i = false) ∨ (∀ i, A i = true → B i = true) := by
    rw [← defect_zero_iff]
    let X := opMul (stage B) (comm (respR B) (respR A))
    let Y := opMul (comm (respR B) (respR A)) (stage B)
    change X = opSmul (-𝟙) Y ↔ ∀ x y, X x y + Y x y = 𝟘
    constructor
    · intro he x y
      have hh : X x y = -𝟙 * Y x y := congrFun (congrFun he x) y
      rw [hh, neg_mul, one_mul, neg_add_cancel]
    · intro hz
      funext x y
      change X x y = -𝟙 * Y x y
      rw [neg_mul, one_mul]
      apply (sub_eq_zero_iff _ _).mp
      rw [neg_neg]
      exact hz x y

theorem anticomm_nonempty_iff (A B : Child n → Bool) (hb : ∃ i, B i = true) :
        opMul (stage B) (comm (respR B) (respR A)) =
            opSmul (-𝟙) (opMul (comm (respR B) (respR A)) (stage B)) ↔
            ∀ i, A i = true → B i = true := by
    rw [anticomm_iff]
    constructor
    · intro h
      cases h with
      | inl hempty =>
        obtain ⟨i, hi⟩ := hb
        exact False.elim (bool_ne_true (hempty i) hi)
      | inr hsub => exact hsub
    · exact Or.inr

theorem historical_anticomm_iff (A B : Child four → Bool) :
        opMul (r160StageReflection B) (comm (respR B) (respR A)) =
            opSmul (-𝟙) (opMul (comm (respR B) (respR A)) (r160StageReflection B)) ↔
            (∀ i, B i = false) ∨ (∀ i, A i = true → B i = true) :=
    anticomm_iff A B

private theorem sq_scalar (a b c d : QStar) :
        (a * d + -(b * c)) * (a * d + -(b * c)) =
            (a * a * (d * d) + b * b * (c * c)) +
                -(a * b * (c * d) + a * b * (c * d)) := by
    exact polyCheck_sound (lookup [a, b, c, d])
        (show polyCheck
            ((vv i0 * vv i3 + -(vv i1 * vv i2)) * (vv i0 * vv i3 + -(vv i1 * vv i2)))
            ((vv i0 * vv i0 * (vv i3 * vv i3) + vv i1 * vv i1 * (vv i2 * vv i2)) +
                -(vv i0 * vv i1 * (vv i2 * vv i3) + vv i0 * vv i1 * (vv i2 * vv i3))) =
                true from by decide +kernel)

private theorem row_sq (u v : LV n → QStar) (x : LV n) :
        sumV n (fun y => wedge u v x y * wedge u v x y) =
            (u x * u x * pair v v + v x * v x * pair u u) +
                -(u x * v x * pair u v + u x * v x * pair u v) := by
    unfold wedge
    rw [sumV_congr (fun y => sq_scalar (u x) (v x) (u y) (v y)), sumV_sub,
        sumV_add, sumV_add]
    unfold pair
    simp only [sumV_mul_left]

theorem wedge_frobenius (u v : LV n → QStar) :
        frobeniusSq (wedge u v) = (pair u u * pair v v + pair v v * pair u u) +
            -(pair u v * pair u v + pair u v * pair u v) := by
    unfold frobeniusSq
    rw [sumV_congr (row_sq u v), sumV_sub, sumV_add, sumV_add]
    unfold pair
    simp only [sumV_mul_right]

private theorem pair_self (A : Child n → Bool) :
        pair (sigR A) (sigR A) = card (K := QStar) n A * card (K := QStar) n A + card (K := QStar) n A := by
    change -card (K := QStar) n A * -card (K := QStar) n A +
        sumC n (fun i => ind (K := QStar) (A i) * ind (A i)) = _
    rw [neg_mul_neg, sumC_congr (fun i => ind_mul_self (K := QStar) (A i)),
        ← card_eq_sum (K := QStar) n A]

private theorem pair_outside (A B : Child n → Bool) :
        pair (sigR B) (sigR (outside A B)) = card (K := QStar) n B * card (K := QStar) n (outside A B) := by
    have hz (i : Child n) : ind (K := QStar) (B i) * ind (outside A B i) = 𝟘 := by
        unfold outside
        cases B i with
        | false => exact zero_mul _
        | true =>
            cases A i with
            | false => exact mul_zero _
            | true => exact mul_zero _
    change -card (K := QStar) n B * -card (K := QStar) n (outside A B) +
        sumC n (fun i => ind (K := QStar) (B i) * ind (outside A B i)) = _
    rw [neg_mul_neg, sumC_eq_zero hz, add_zero]

private theorem count_identity (b d : QStar) :
        ((b * b + b) * (d * d + d) + (d * d + d) * (b * b + b)) +
            -(b * d * (b * d) + b * d * (b * d)) =
        (𝟙 + 𝟙) * b * d * (b + d + 𝟙) := by
    let x := vv i0
    let y := vv i1
    exact polyCheck_sound (lookup [b, d])
        (show polyCheck
            (((x * x + x) * (y * y + y) + (y * y + y) * (x * x + x)) +
                -(x * y * (x * y) + x * y * (x * y)))
            ((PE.one + PE.one) * x * y * (x + y + PE.one)) = true from by decide +kernel)

theorem defect_frobenius (A B : Child n → Bool) :
        frobeniusSq (defect A B) = (𝟙 + 𝟙) * card (K := QStar) n B * card (K := QStar) n (outside A B) *
            (card (K := QStar) n B + card (K := QStar) n (outside A B) + 𝟙) := by
    have hw : defect A B = wedge (sigR B) (sigR (outside A B)) :=
        funext fun x => funext fun y => defect_wedge A B x y
    rw [hw, wedge_frobenius, pair_self B, pair_self (outside A B), pair_outside A B]
    exact count_identity _ _

end CNNA.PaperC.StageDefect
