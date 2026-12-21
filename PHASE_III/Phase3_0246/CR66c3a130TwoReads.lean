import Phase3_0246.CR66c3a130Relay

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.ResponseDynamics.Relay
open PolyId Binary

local notation "R" => TreeR QStar

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

section Forms
variable {α : Type} [Add α] [Mul α] [Neg α]

def sourceCost (v : Triple α) :=
    let x := v.x
    let y := v.y
    let z := v.z
    sq (x + nine y + -z) +
    sq (-x + tri y + dbl z) +
    sq (x + y + -z) +
    sq (x + y + tri z) +
    sq (x + y + -z)

def targetCost (v : Triple α) :=
    let x := v.x
    let y := v.y
    let z := v.z
    sq (x + nine y + -tri z) +
    sq (-x + tri y + -dbl z) +
    sq (x + y + -z) +
    sq (x + y + -z) +
    sq (x + y + z)

end Forms

private def vars : Triple PE :=
    ⟨PE.var TreeN.zero, PE.var TreeN.one, PE.var TreeN.two⟩

theorem two_source (v : Triple R) :
    sixteen (source v) + sq (sweep16 v).x =
    four (Binary.pair v v) + sourceCost v := by
    have hc : polyCheck (sixteen (source vars) + sq (sweep16 vars).x)
        (four (Binary.pair vars vars) + sourceCost vars) = true := by decide +kernel
    exact polyCheck_sound (lookup [v.x,v.y,v.z]) hc

theorem two_target (v : Triple R) :
    sixteen (target v) + sq (sweep16 v).x =
    four (Binary.pair v v) + targetCost v := by
    have hc : polyCheck (sixteen (target vars) + sq (sweep16 vars).x)
        (four (Binary.pair vars vars) + targetCost vars) = true := by decide +kernel
    exact polyCheck_sound (lookup [v.x,v.y,v.z]) hc

private theorem combine {x y : R} (h : 𝟘 ≤ x) (g : 𝟘 ≤ y) : 𝟘 ≤ x + y :=
    (nonneg_iff _).2 (rnonneg_add ((nonneg_iff _).1 h) ((nonneg_iff _).1 g))

private theorem sum_nonneg (a b c d e : R) :
    𝟘 ≤ sq a + sq b + sq c + sq d + sq e :=
    combine (combine (combine (combine (omegaReal_square_nonneg a)
        (omegaReal_square_nonneg b)) (omegaReal_square_nonneg c))
        (omegaReal_square_nonneg d)) (omegaReal_square_nonneg e)

private theorem add_cost (x y : R) (h : 𝟘 ≤ y) : x ≤ x + y := by
    have h' := TreeR.add_le_add_right x h
    rw [zero_add,add_comm] at h'
    exact h'

theorem both_lower (v : Triple R) :
    four (Binary.pair v v) ≤ sixteen (source v) + sq (sweep16 v).x ∧
    four (Binary.pair v v) ≤ sixteen (target v) + sq (sweep16 v).x := by
    rw [two_source,two_target]
    exact ⟨add_cost _ _ (sum_nonneg _ _ _ _ _),add_cost _ _ (sum_nonneg _ _ _ _ _)⟩

def turn (v : Triple R) := map3 (fun x => h16*x) (sweep16 v)

private theorem half_apply (x : R) : dbl (h2*x) = x := by
    have hh : (𝟙+𝟙 : R)*h2 = 𝟙 := by
        have hn : (𝟙+𝟙 : QStar) ≠ 𝟘 := LocalStar.ne_zero_of_pos
            (TOField.lt_trans TOField.zero_lt_one (lt_add_of_pos_right TOField.zero_lt_one))
        rw [h2,← ofQ_one,← ofQ_add,← ofQ_mul,mul_inv_cancel' hn]
    rw [dbl,← right_distrib]
    have h := congrArg (fun t : R => t*x) hh
    rw [right_distrib,one_mul,one_mul] at h
    exact h

theorem turn_scale (v : Triple R) : map3 sixteen (turn v) = sweep16 v := by
    have h (x : R) : sixteen (h16*x) = x := by
        simp only [sixteen,eight,four,h16,h8,h4,mul_assoc,half_apply]
    exact triple_ext (h _) (h _) (h _)

private theorem pair_twice (v : Triple R) :
    Binary.pair (map3 dbl v) (map3 dbl v) = four (Binary.pair v v) := by
    have hc : polyCheck (Binary.pair (map3 dbl vars) (map3 dbl vars))
        (four (Binary.pair vars vars)) = true := by decide +kernel
    exact polyCheck_sound (lookup [v.x,v.y,v.z]) hc

private theorem pair_scale (v : Triple R) :
    Binary.pair (map3 sixteen v) (map3 sixteen v) = sixteen (sixteen (Binary.pair v v)) := by
    change Binary.pair (map3 dbl (map3 dbl (map3 dbl (map3 dbl v))))
        (map3 dbl (map3 dbl (map3 dbl (map3 dbl v)))) = _
    rw [pair_twice,pair_twice,pair_twice,pair_twice]
    rfl

theorem turn_pair (v : Triple R) : Binary.pair (turn v) (turn v) = Binary.pair v v := by
    have he := sweep_pair v v
    rw [← turn_scale, pair_scale] at he
    have h {x y : R} (e : dbl x = dbl y) : x = y := by
        rw [← half_apply x,← half_apply y]
        have h' := congrArg (fun a : R => h2*a) e
        dsimp only [dbl] at h'
        rw [left_distrib,left_distrib] at h'
        exact h'
    exact h (h (h (h (h (h (h (h he)))))))

private theorem square_twice (x : R) : sq (dbl x) = four (sq x) := by
    simp only [sq,dbl,right_distrib,left_distrib,four]

private theorem lift_bound (v : Triple R) (u w : R)
    (h : four (Binary.pair v v) ≤ sixteen u + sq (sweep16 v).x) :
    four (Binary.pair v v) ≤ sixteen u + sixteen (sixteen (sq (turn v).x + sq w)) := by
    rw [← turn_scale] at h
    change four (Binary.pair v v) ≤ sixteen u + sq (dbl (dbl (dbl (dbl (turn v).x)))) at h
    rw [square_twice,square_twice,square_twice,square_twice] at h
    have l := add_cost (sq (turn v).x) (sq w) (omegaReal_square_nonneg _)
    have m {x y : R} (hxy : x ≤ y) : dbl x ≤ dbl y := TreeR.add_le_add hxy hxy
    exact TreeR.le_trans h (TreeR.add_le_add_left _ (m (m (m (m (m (m (m (m l)))))))))

def orbit (v : Triple R) : TreeN → Triple R
    | [] => v
    | _ :: n => turn (orbit v n)

theorem orbit_pair (v : Triple R) (n : TreeN) :
    Binary.pair (orbit v n) (orbit v n) = Binary.pair v v := by
    induction n with
    | nil => rfl
    | cons _ n ih => rw [orbit,turn_pair,ih]

theorem no_late_dark_pair (v : Triple R) (n : TreeN) :
    let x := orbit v n
    let y := orbit v (TreeN.succ n)
    four (Binary.pair v v) ≤ sixteen (source x) + sixteen (sixteen (source y)) ∧
    four (Binary.pair v v) ≤ sixteen (target x) + sixteen (sixteen (target y)) := by
    dsimp only
    rw [← orbit_pair v n]
    obtain ⟨hl,hr⟩ := both_lower (orbit v n)
    exact ⟨lift_bound _ _ ((turn (orbit v n)).z + (turn (orbit v n)).y) hl,
        lift_bound _ _ (dark (turn (orbit v n))) hr⟩

end LocalStar.Rootless.ResponseDynamics.Relay
