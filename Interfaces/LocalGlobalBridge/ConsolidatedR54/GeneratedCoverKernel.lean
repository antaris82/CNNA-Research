/-
R54 · Claude host review: kernel candidate for the cover C10 → C5 on the actually generated
Clifford powers. Contents: the host-patched R54CliffordGeneratedMonoid.lean verbatim, plus the kernel
theorems at the end. Status: kandidat.
-/
import ConsolidatedR51.CyclicCliffordActionFiber
import ConsolidatedR53.CyclicOrderFive
import LocalStar.UnaryUniversalProperty

open CSR CRing TField TOField

namespace LocalStar.Cliff


def r54UPowerSetoid : Setoid TreeN where
  r := fun n m => upow n = upow m
  iseqv := by
    constructor
    · intro n
      rfl
    · intro n m h
      exact h.symm
    · intro a b c hab hbc
      exact hab.trans hbc

def r54UPowerCarrier : Type := Quotient r54UPowerSetoid

def r54UPowerClass (n : TreeN) : r54UPowerCarrier :=
  Quotient.mk r54UPowerSetoid n

def r54UPowerMul : r54UPowerCarrier → r54UPowerCarrier → r54UPowerCarrier :=
  Quotient.lift
    (fun n : TreeN =>
      Quotient.lift (fun m : TreeN => r54UPowerClass (n+m))
        (by
          intro m m' hm
          apply Quotient.sound
          change upow (n+m) = upow (n+m')
          calc
            upow (n+m) = LS.mul (upow n) (upow m) := r51_upow_add n m
            _ = LS.mul (upow n) (upow m') := congrArg (LS.mul (upow n)) hm
            _ = upow (n+m') := (r51_upow_add n m').symm))
    (by
      intro n n' hn
      funext y
      induction y using Quotient.ind with
      | _ m =>
        apply Quotient.sound
        change upow (n+m) = upow (n'+m)
        calc
          upow (n+m) = LS.mul (upow n) (upow m) := r51_upow_add n m
          _ = LS.mul (upow n') (upow m) := congrArg (fun x => LS.mul x (upow m)) hn
          _ = upow (n'+m) := (r51_upow_add n' m).symm)

def r54UPowerUnit : r54UPowerCarrier := r54UPowerClass TreeN.zero

def r54UPowerEval : r54UPowerCarrier → C4 QStar :=
  Quotient.lift upow (by intro n m h; exact h)

theorem r54UPowerMul_on (n m : TreeN) :
    r54UPowerMul (r54UPowerClass n) (r54UPowerClass m) =
      r54UPowerClass (n+m) := rfl

theorem r54UPowerMul_assoc (x y z : r54UPowerCarrier) :
    r54UPowerMul (r54UPowerMul x y) z =
      r54UPowerMul x (r54UPowerMul y z) := by
  induction x using Quotient.ind with
  | _ a =>
    induction y using Quotient.ind with
    | _ b =>
      induction z using Quotient.ind with
      | _ c =>
        change r54UPowerClass ((a+b)+c) = r54UPowerClass (a+(b+c))
        rw [TreeN.add_assoc]

theorem r54UPowerMul_one_left (x : r54UPowerCarrier) :
    r54UPowerMul r54UPowerUnit x = x := by
  induction x using Quotient.ind with
  | _ n =>
    change r54UPowerClass (TreeN.zero+n) = r54UPowerClass n
    rw [TreeN.zero_add]

theorem r54UPowerMul_one_right (x : r54UPowerCarrier) :
    r54UPowerMul x r54UPowerUnit = x := by
  induction x using Quotient.ind with
  | _ n =>
    change r54UPowerClass (n+TreeN.zero) = r54UPowerClass n
    rw [TreeN.add_zero]

theorem r54UPowerEval_mul (x y : r54UPowerCarrier) :
    r54UPowerEval (r54UPowerMul x y) =
      LS.mul (r54UPowerEval x) (r54UPowerEval y) := by
  induction x using Quotient.ind with
  | _ a =>
    induction y using Quotient.ind with
    | _ b =>
      change upow (a+b) = LS.mul (upow a) (upow b)
      exact r51_upow_add a b

theorem r54UPowerEval_injective (x y : r54UPowerCarrier)
    (h : r54UPowerEval x = r54UPowerEval y) : x = y := by
  induction x using Quotient.ind with
  | _ a =>
    induction y using Quotient.ind with
    | _ b =>
      apply Quotient.sound
      exact h


theorem r54UPowerMul_comm (x y : r54UPowerCarrier) :
    r54UPowerMul x y = r54UPowerMul y x := by
  induction x using Quotient.ind with
  | _ a =>
    induction y using Quotient.ind with
    | _ b =>
      change r54UPowerClass (a+b) = r54UPowerClass (b+a)
      rw [TreeN.add_comm]

private theorem r54_upow_multiple_ten (n : TreeN) :
    upow (n*n10) = LS.one := by
  induction n with
  | nil => rfl
  | cons c n ih =>
    cases c
    change upow (n10 + n*n10) = LS.one
    rw [r51_upow_add, upow_ten, ih]
    exact one_cmul (d1 := dG1 𝟙 Quat.h2) (d2 := dG1 𝟙 Quat.h2)
      (d3 := dG3 Quat.h2) (d4 := dG4 𝟙 Quat.h2) LS.one

private theorem r54_upow_multiple_congr (k a b : TreeN)
    (h : upow a = upow b) : upow (k*a) = upow (k*b) := by
  induction k with
  | nil => rfl
  | cons c k ih =>
    cases c
    change upow (a + k*a) = upow (b + k*b)
    rw [r51_upow_add, r51_upow_add, h, ih]

def r54UPowerInv : r54UPowerCarrier → r54UPowerCarrier :=
  Quotient.lift
    (fun n : TreeN => r54UPowerClass (n9*n))
    (by
      intro n m h
      apply Quotient.sound
      exact r54_upow_multiple_congr n9 n m h)

theorem r54UPowerInv_left (x : r54UPowerCarrier) :
    r54UPowerMul (r54UPowerInv x) x = r54UPowerUnit := by
  induction x using Quotient.ind with
  | _ n =>
    change r54UPowerClass (n9*n+n) = r54UPowerClass TreeN.zero
    rw [TreeN.add_comm (n9*n) n, ← TreeN.succ_mul]
    apply Quotient.sound
    change upow (n10*n) = upow TreeN.zero
    rw [TreeN.mul_comm n10 n, r54_upow_multiple_ten]
    rfl

/-- The actual Clifford powers form a commutative group; quotienting by
    equality in the Clifford carrier makes evaluation faithful. -/
def r54CliffordGeneratedGroup : UnaryUniversal.CommGroupData r54UPowerCarrier where
  mon := {
    op := r54UPowerMul
    unit := r54UPowerUnit
    assoc := r54UPowerMul_assoc
    unit_left := r54UPowerMul_one_left
    unit_right := r54UPowerMul_one_right
  }
  inv := r54UPowerInv
  inv_left := r54UPowerInv_left
  comm := r54UPowerMul_comm

theorem r54_clifford_generated_group_nonempty :
    Nonempty (UnaryUniversal.CommGroupData r54UPowerCarrier) :=
  ⟨r54CliffordGeneratedGroup⟩


private theorem r54_upow_comm (n m : TreeN) :
    LS.mul (upow n) (upow m) = LS.mul (upow m) (upow n) := by
  calc
    LS.mul (upow n) (upow m) = upow (n+m) := (r51_upow_add n m).symm
    _ = upow (m+n) := congrArg upow (TreeN.add_comm n m)
    _ = LS.mul (upow m) (upow n) := r51_upow_add m n

private theorem r54_upow_six_eq_neg_u : upow n6 = LS.neg uS := by
  calc
    upow n6 = upow (n5+n1) := rfl
    _ = LS.mul (upow n5) (upow n1) := r51_upow_add n5 n1
    _ = LS.mul (LS.scal (-𝟙)) uS := by rw [upow_five, upow_1]
    _ = LS.mul (LS.neg LS.one) uS := by
      rw [← neg_scalC]
      rfl
    _ = LS.neg (LS.mul LS.one uS) := neg_cmul _ _ _ _ _ _
    _ = LS.neg uS := by rw [one_cmul (d1 := dG1 𝟙 Quat.h2)
      (d2 := dG1 𝟙 Quat.h2) (d3 := dG3 Quat.h2) (d4 := dG4 𝟙 Quat.h2)]

theorem r54_nupow_eq_upow_six_multiple (n : TreeN) :
    nupow n = upow (n6*n) := by
  induction n with
  | nil => rfl
  | cons c n ih =>
    cases c
    change LS.mul (nupow n) (LS.neg uS) = upow (n6*(TreeN.succ n))
    rw [TreeN.mul_succ, r51_upow_add, ih, r54_upow_comm n6 (n6*n), r54_upow_six_eq_neg_u]

private theorem r54_nupow_congr_of_upow (n m : TreeN)
    (h : upow n = upow m) : nupow n = nupow m := by
  rw [r54_nupow_eq_upow_six_multiple, r54_nupow_eq_upow_six_multiple]
  exact r54_upow_multiple_congr n6 n m h

def r54NUPowerSetoid : Setoid TreeN where
  r := fun n m => nupow n = nupow m
  iseqv := by
    constructor
    · intro n
      rfl
    · intro n m h
      exact h.symm
    · intro a b c hab hbc
      exact hab.trans hbc

def r54NUPowerCarrier : Type := Quotient r54NUPowerSetoid

def r54NUPowerClass (n : TreeN) : r54NUPowerCarrier :=
  Quotient.mk r54NUPowerSetoid n


/-- Multiplication on the actually generated powers of the opposite lift. -/
def r54NUPowerMul : r54NUPowerCarrier → r54NUPowerCarrier → r54NUPowerCarrier :=
  Quotient.lift
    (fun n : TreeN =>
      Quotient.lift (fun m : TreeN => r54NUPowerClass (n+m))
        (by
          intro m m' hm
          apply Quotient.sound
          change nupow (n+m) = nupow (n+m')
          calc
            nupow (n+m) = LS.mul (nupow n) (nupow m) := r51_nupow_add n m
            _ = LS.mul (nupow n) (nupow m') := congrArg (LS.mul (nupow n)) hm
            _ = nupow (n+m') := (r51_nupow_add n m').symm))
    (by
      intro n n' hn
      funext y
      induction y using Quotient.ind with
      | _ m =>
        apply Quotient.sound
        change nupow (n+m) = nupow (n'+m)
        calc
          nupow (n+m) = LS.mul (nupow n) (nupow m) := r51_nupow_add n m
          _ = LS.mul (nupow n') (nupow m) := congrArg (fun x => LS.mul x (nupow m)) hn
          _ = nupow (n'+m) := (r51_nupow_add n' m).symm)

theorem r54NUPowerMul_on (n m : TreeN) :
    r54NUPowerMul (r54NUPowerClass n) (r54NUPowerClass m) =
      r54NUPowerClass (n+m) := rfl

def r54GeneratedCover : r54UPowerCarrier → r54NUPowerCarrier :=
  Quotient.lift r54NUPowerClass (by
    intro n m h
    exact Quotient.sound (r54_nupow_congr_of_upow n m h))

theorem r54GeneratedCover_mul (x y : r54UPowerCarrier) :
    r54GeneratedCover (r54UPowerMul x y) =
      r54NUPowerMul (r54GeneratedCover x) (r54GeneratedCover y) := by
  induction x using Quotient.ind with
  | _ n =>
    induction y using Quotient.ind with
    | _ m =>
      rfl

theorem r54GeneratedCover_surjective :
    ∀ y : r54NUPowerCarrier, ∃ x : r54UPowerCarrier, r54GeneratedCover x = y := by
  intro y
  induction y using Quotient.ind with
  | _ n => exact ⟨r54UPowerClass n, rfl⟩

def r54GeneratedCoverSection : r54NUPowerCarrier → r54UPowerCarrier :=
  Quotient.lift (fun n => r54UPowerClass (n6*n)) (by
    intro n m h
    apply Quotient.sound
    exact (r54_nupow_eq_upow_six_multiple n).symm.trans
      (h.trans (r54_nupow_eq_upow_six_multiple m)))

private theorem r54_nupow_multiple_five (n : TreeN) :
    nupow (n*n5) = LS.one := by
  induction n with
  | nil => rfl
  | cons c n ih =>
    cases c
    change nupow (n5 + n*n5) = LS.one
    rw [r51_nupow_add, nupow_five, ih]
    exact one_cmul (d1 := dG1 𝟙 Quat.h2) (d2 := dG1 𝟙 Quat.h2)
      (d3 := dG3 Quat.h2) (d4 := dG4 𝟙 Quat.h2) LS.one

theorem r54GeneratedCoverSection_right_inverse
    (y : r54NUPowerCarrier) :
    r54GeneratedCover (r54GeneratedCoverSection y) = y := by
  induction y using Quotient.ind with
  | _ n =>
    apply Quotient.sound
    change nupow (n6*n) = nupow n
    calc
      nupow (n6*n) = nupow (n+n5*n) := by
        rw [← TreeN.succ_mul]
        rfl
      _ = LS.mul (nupow n) (nupow (n5*n)) := r51_nupow_add n (n5*n)
      _ = LS.mul (nupow n) LS.one := by
        rw [TreeN.mul_comm n5 n, r54_nupow_multiple_five]
      _ = nupow n := cmul_one (d1 := dG1 𝟙 Quat.h2)
        (d2 := dG1 𝟙 Quat.h2) (d3 := dG3 Quat.h2) (d4 := dG4 𝟙 Quat.h2) (nupow n)

theorem r54GeneratedCoverSection_mul (x y : r54NUPowerCarrier) :
    r54GeneratedCoverSection (r54NUPowerMul x y) =
      r54UPowerMul (r54GeneratedCoverSection x) (r54GeneratedCoverSection y) := by
  induction x using Quotient.ind with
  | _ a =>
    induction y using Quotient.ind with
    | _ b =>
      apply Quotient.sound
      change upow (n6*(a+b)) = upow (n6*a+n6*b)
      calc
        upow (n6*(a+b)) = nupow (a+b) :=
          (r54_nupow_eq_upow_six_multiple (a+b)).symm
        _ = LS.mul (nupow a) (nupow b) := r51_nupow_add a b
        _ = LS.mul (upow (n6*a)) (upow (n6*b)) := by
          rw [r54_nupow_eq_upow_six_multiple,
            r54_nupow_eq_upow_six_multiple]
        _ = upow (n6*a+n6*b) := (r51_upow_add (n6*a) (n6*b)).symm

theorem r54GeneratedCoverSection_injective (x y : r54NUPowerCarrier)
    (h : r54GeneratedCoverSection x = r54GeneratedCoverSection y) : x = y := by
  have hh := congrArg r54GeneratedCover h
  rw [r54GeneratedCoverSection_right_inverse,
    r54GeneratedCoverSection_right_inverse] at hh
  exact hh


/-! ## Kernel of the generated cover (Claude, R54 host review) -/

private def r54KP (n : TreeN) : Prop := nupow n = LS.one → upow n = LS.one ∨ upow n = upow n5

private theorem r54KP_step (n : TreeN) (h : r54KP n) : r54KP (n + n5) := by
  intro h5
  rw [r51_nupow_add, nupow_five,
    cmul_one (d1 := dG1 𝟙 Quat.h2) (d2 := dG1 𝟙 Quat.h2) (d3 := dG3 Quat.h2)
      (d4 := dG4 𝟙 Quat.h2) (nupow n)] at h5
  rw [r51_upow_add]
  rcases h h5 with h1 | h1
  · right
    rw [h1]
    exact one_cmul (d1 := dG1 𝟙 Quat.h2) (d2 := dG1 𝟙 Quat.h2) (d3 := dG3 Quat.h2)
      (d4 := dG4 𝟙 Quat.h2) (upow n5)
  · left
    rw [h1, ← r51_upow_add]
    exact upow_ten

private theorem r54KP_block (n : TreeN) :
    r54KP n ∧ r54KP (n + n1) ∧ r54KP (n + n2) ∧ r54KP (n + n3) ∧ r54KP (n + n4) := by
  obtain ⟨_, h1, h2, h3, h4⟩ := r53_neg_lift_exact_order_five
  induction n with
  | nil =>
      refine ⟨fun _ => Or.inl rfl, ?_, ?_, ?_, ?_⟩
      · intro h; exact (h1 h).elim
      · intro h; exact (h2 h).elim
      · intro h; exact (h3 h).elim
      · intro h; exact (h4 h).elim
  | cons c n ih =>
      cases c
      obtain ⟨k0, k1, k2, k3, k4⟩ := ih
      have s0 : (UnitChild.only :: n : TreeN) = n + n1 := by
        rw [show n1 = TreeN.succ TreeN.zero from rfl, TreeN.add_succ, TreeN.add_zero]
        rfl
      have e : ∀ k : TreeN, TreeN.succ n + k = n + (n1 + k) := fun k => by
        rw [show TreeN.succ n = n + n1 from s0, TreeN.add_assoc]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [s0]; exact k1
      · change r54KP (TreeN.succ n + n1); rw [e, show n1 + n1 = n2 from rfl]; exact k2
      · change r54KP (TreeN.succ n + n2); rw [e, show n1 + n2 = n3 from rfl]; exact k3
      · change r54KP (TreeN.succ n + n3); rw [e, show n1 + n3 = n4 from rfl]; exact k4
      · change r54KP (TreeN.succ n + n4); rw [e, show n1 + n4 = n5 from rfl]
        exact r54KP_step n k0

/-- On representatives: `(-u)^n = 1` forces `u^n ∈ {1, u^5}`. -/
theorem r54_kernel_representative (n : TreeN) (h : nupow n = LS.one) :
    upow n = LS.one ∨ upow n = upow n5 :=
  (r54KP_block n).1 h

/-- **Kernel of the generated cover:** exactly the classes of `u^0` and `u^5`. -/
theorem r54GeneratedCover_kernel (x : r54UPowerCarrier) :
    r54GeneratedCover x = r54NUPowerClass TreeN.zero ↔
      x = r54UPowerClass TreeN.zero ∨ x = r54UPowerClass n5 := by
  induction x using Quotient.ind with
  | _ n =>
    constructor
    · intro h
      have hn : nupow n = LS.one := Quotient.exact h
      rcases r54_kernel_representative n hn with h1 | h1
      · exact Or.inl (Quotient.sound h1)
      · exact Or.inr (Quotient.sound h1)
    · rintro (h | h)
      · rw [h]; rfl
      · rw [h]; exact Quotient.sound nupow_five

/-- The two kernel elements are distinct. -/
theorem r54GeneratedCover_kernel_two_elements :
    r54UPowerClass TreeN.zero ≠ r54UPowerClass n5 := by
  intro h
  have h5 : upow TreeN.zero = upow n5 := Quotient.exact h
  exact upow_ne_one.2.2.2.2.1 h5.symm

end LocalStar.Cliff

#print axioms LocalStar.Cliff.r54UPowerInv_left
#print axioms LocalStar.Cliff.r54_clifford_generated_group_nonempty
#print axioms LocalStar.Cliff.r54GeneratedCover_mul
#print axioms LocalStar.Cliff.r54GeneratedCover_surjective
#print axioms LocalStar.Cliff.r54GeneratedCoverSection_mul
#print axioms LocalStar.Cliff.r54GeneratedCoverSection_right_inverse
#print axioms LocalStar.Cliff.r54_kernel_representative
#print axioms LocalStar.Cliff.r54GeneratedCover_kernel
#print axioms LocalStar.Cliff.r54GeneratedCover_kernel_two_elements
