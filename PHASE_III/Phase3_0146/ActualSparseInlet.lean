import Phase3_0146.ProvenanceMoments

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

local notation "oZ" => (fun z : TreeZ => (OmegaNode.spine z : OmegaNode TreeN.zero))
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "ip" => omegaHaarCompletion_pair
local notation "inp" => (fun z j => p3raIncoming z j)
local notation "L" => p3csStep
local notation "ad" => omegaHaarCompletion_add
local notation "sc" => omegaHaarCompletion_scale
local notation "zz" => omegaHaarCompletion_zero

theorem p3si_pullback (z : TreeZ) (j lag : TreeN) (x : H (oZ z)) :
    ip (oZ z) (inp z j) (p3pmIter z lag x) = ip (oZ z) (inp z (j+lag)) x := by
  induction lag generalizing j with
  | nil => exact congrArg (fun t => ip (oZ z) (inp z t) x) (TreeN.add_zero j).symm
  | cons u k ih =>
    cases u
    rw [p3pmIter,p3ca_step_adj]
    change ip (oZ z) (inp z (TreeN.succ j)) (p3pmIter z k x) = _
    rw [ih]
    rw [TreeN.succ_add, ← TreeN.add_succ]; rfl

theorem p3si_mode_no_overlap (z : TreeZ) (lag a b : TreeN) (h : a+lag ≠ b) :
    ip (oZ z) (inp z a) (p3pmIter z lag (inp z b)) = 𝟘 := by
  rw [p3si_pullback]
  exact p3ra_i_orth z _ _ h

def p3siVector (z : TreeZ) : List (TreeN × TreeR QStar) → H (oZ z)
  | [] => zz (oZ z)
  | (n,a)::xs => ad (oZ z) (sc (oZ z) a (inp z n)) (p3siVector z xs)

theorem p3si_basis_vector_zero (z : TreeZ) (a : TreeN) (ys : List (TreeN × TreeR QStar))
    (h : ∀ b ∈ ys, a ≠ b.1) :
    ip (oZ z) (inp z a) (p3siVector z ys) = 𝟘 := by
  induction ys with
  | nil => exact omegaHaarCompletion_pair_zero_right _ _
  | cons b ys ih =>
    change ip (oZ z) (inp z a) (ad (oZ z) (sc (oZ z) b.2 (inp z b.1)) (p3siVector z ys)) = 𝟘
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
      p3ra_i_orth z _ _ (fun h' => h b List.mem_cons_self h'),
      mul_zero,zero_add]
    exact ih (fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem p3si_vector_pair_zero (z : TreeZ) (lag : TreeN) (xs ys : List (TreeN × TreeR QStar))
    (h : ∀ a ∈ xs, ∀ b ∈ ys, a.1 + lag ≠ b.1) :
    ip (oZ z) (p3siVector z xs) (p3pmIter z lag (p3siVector z ys)) = 𝟘 := by
  induction xs with
  | nil => exact omegaHaarCompletion_pair_zero_left _ _
  | cons a xs ih =>
    change ip (oZ z) (ad (oZ z) (sc (oZ z) a.2 (inp z a.1)) (p3siVector z xs)) _ = 𝟘
    rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,p3si_pullback]
    rw [p3si_basis_vector_zero z _ _ (h a List.mem_cons_self), mul_zero,zero_add]
    exact ih (fun a ha => h a (List.mem_cons_of_mem _ ha))

local notation "hld" => (fun z => p3daBinaryMode (oZ z) [p3daBinaryChild])
local notation "n2" => TreeN.succ TreeN.one
local notation "n3" => TreeN.succ n2
local notation "n4" => TreeN.succ n3
local notation "n5" => TreeN.succ n4
local notation "half" => TreeR.ofQ (inv (natCast n2) : QStar)
local notation "c" => TreeR.ofQ ((natCast n4 : QStar) * inv (natCast n5))

def p3siScore (z : TreeZ) (x : H (oZ z)) : TreeR QStar :=
  half * (ip (oZ z) x x + ip (oZ z) x (L z x))

theorem p3si_exact_one_lag_gap (z : TreeZ) (xs : List (TreeN × TreeR QStar))
    (hno : ∀ a ∈ xs, ∀ b ∈ xs, a.1 + TreeN.one ≠ b.1)
    (hu : ip (oZ z) (p3siVector z xs) (p3siVector z xs) = 𝟙) :
    p3siScore z (hld z) = p3siScore z (p3siVector z xs) + half*c := by
  have hz := p3si_vector_pair_zero z TreeN.one xs xs hno
  change ip (oZ z) (p3siVector z xs) (L z (p3siVector z xs)) = 𝟘 at hz
  unfold p3siScore
  rw [p3da_binary_mode_unit,p3pm_hold_one,hu,hz,add_zero,left_distrib]


set_option maxRecDepth 4000 in
theorem p3si_rational_gap : half*c = TreeR.ofQ ((natCast n2 : QStar)*inv (natCast n5)) := by
  rw [← TreeR.ofQ_mul]
  apply congrArg TreeR.ofQ
  exact of_decide_eq_true (inst := LocalStar.decEqK _ _) rfl


def p3siParity : TreeN → Bool
  | [] => false
  | _::n => !(p3siParity n)

theorem p3si_parity_succ (n : TreeN) : p3siParity (TreeN.succ n) = !(p3siParity n) := rfl

theorem p3si_same_parity_no_neighbor (a b : TreeN)
    (h : p3siParity a = p3siParity b) : a + TreeN.one ≠ b := by
  intro he
  have hs : a + TreeN.one = TreeN.succ a := by
    change a + TreeN.succ TreeN.zero = TreeN.succ a
    rw [TreeN.add_succ,TreeN.add_zero]
  rw [hs] at he
  rw [← he,p3si_parity_succ] at h
  revert h; cases p3siParity a <;> intro h <;> cases h

theorem p3si_every_other_exact_gap (z : TreeZ) (r : Bool) (xs : List (TreeN × TreeR QStar))
    (hs : ∀ a ∈ xs, p3siParity a.1 = r)
    (hu : ip (oZ z) (p3siVector z xs) (p3siVector z xs) = 𝟙) :
    p3siScore z (hld z) = p3siScore z (p3siVector z xs) +
      TreeR.ofQ ((natCast n2 : QStar)*inv (natCast n5)) := by
  rw [← p3si_rational_gap]
  apply p3si_exact_one_lag_gap z xs _ hu
  intro a ha b hb
  exact p3si_same_parity_no_neighbor a.1 b.1 ((hs a ha).trans (hs b hb).symm)

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3si_pullback
#print axioms LocalStar.Rootless.p3si_mode_no_overlap
#print axioms LocalStar.Rootless.p3si_basis_vector_zero
#print axioms LocalStar.Rootless.p3si_vector_pair_zero
#print axioms LocalStar.Rootless.p3si_exact_one_lag_gap
#print axioms LocalStar.Rootless.p3si_rational_gap
#print axioms LocalStar.Rootless.p3si_parity_succ
#print axioms LocalStar.Rootless.p3si_same_parity_no_neighbor
#print axioms LocalStar.Rootless.p3si_every_other_exact_gap
