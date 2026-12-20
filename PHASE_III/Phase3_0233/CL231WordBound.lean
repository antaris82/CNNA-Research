import Phase3_0231.CL229TurnBound
import Phase3_0229.CL227EdgeLift

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.WordBound
open Energy FTree Ground PolyId

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "J" => OmegaOrientedEdge o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "D" => omegaHaarCompletion_difference
local notation "G" => omegaHaarCompletion_neg
local notation "S" => omegaHaarCompletion_scale
local notation "A" => omegaHaarCompletion_add
local notation "U" => r163EdgeUnit
local notation "δ" => r73HaarSqDist

abbrev Letter := N × TreeN × TreeN
abbrev Schedule := List Letter

def run (p : N) : Schedule → H p → H p
  | [], x => x
  | j :: w, x => OtherRoot.move p j.1 j.2.1 j.2.2 (run p w x)

def parity : Schedule → N → Bool
  | [], _ => false
  | j :: w, a => xor (SignMask.row j.1 a) (parity w a)

def admissible (k : TreeN) (w : Schedule) : Prop :=
  ∀ j, InL j w → TreeN.PathLE k j.2.1 ∧ TreeN.PathLE j.2.1 j.2.2

def cost (k r : TreeN) : QStar :=
  (natCast r * natCast r) * RootLayer.twice (RootLayer.twice (RootLayer.twice (inv (r249P k))))

theorem run_pair (p : N) (w : Schedule) (x y : H p) :
    B p (run p w x) (run p w y) = B p x y := by
    induction w with
    | nil => rfl
    | cons j w ih => rw [run,run,OtherRoot.move_pair,ih]

theorem weighted (p : N) (x y : H p) (a : F) :
    a * E p (A p x y) + E p (D p x (S p a y)) =
      (𝟙+a)*E p x + (a*(𝟙+a))*E p y := by
    rw [← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self,
      ← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self,
      omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
      omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_left,
      omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
      omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
      omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
      omegaHaarCompletion_pair_comm p y x]
    let r := PE.var o
    let u := PE.var TreeN.one
    let v := PE.var TreeN.two
    let z := PE.var (s TreeN.two)
    have h : polyCheck
      (r*((u+v)+(v+z)) + ((u + -(r*v)) + -(r*v + -(r*(r*z)))))
      ((PE.one+r)*u + (r*(PE.one+r))*z) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [a,B p x x,B p x y,B p y y]) h

theorem weighted_step (p : N) (x y z : H p) (r : TreeN) (d : QStar)
    (hx : δ p x y ≤ ofQ ((natCast (s r) * natCast (s r))*d))
    (hy : δ p y z ≤ ofQ d) :
    δ p x z ≤ ofQ ((natCast (s (s r)) * natCast (s (s r)))*d) := by
    let a : QStar := natCast (s r)
    let b := ofQ a
    have hu : D p x z = A p (D p x y) (D p y z) := by
      apply omegaHaarCompletion_pair_ext p
      intro w
      rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
        ← add_assoc,LocalStar.sub_add_cancel']
    have hv := TreeR.add_le_add_left (b * E p (A p (D p x y) (D p y z)))
      (omegaHaarCompletion_energy_nonneg p (D p (D p x y) (S p b (D p y z))))
    rw [add_zero,weighted,← hu] at hv
    have ha : (𝟘 : QStar) < a := TOField.natCast_pos (TreeN.zero_lt_succ _)
    have h1 : (𝟘 : F) ≤ 𝟙 + b := by
      unfold b
      rw [← ofQ_one,← ofQ_add,← ofQ_zero]
      exact TreeR.ofQ_le_ofQ (TOField.natCast_nonneg (s (s r)))
    have h2 : (𝟘 : F) ≤ b * (𝟙 + b) := by
      unfold b
      rw [← ofQ_one,← ofQ_add,← ofQ_mul,← ofQ_zero]
      exact TreeR.ofQ_le_ofQ (TOField.mul_nonneg (TOField.le_of_lt ha) (TOField.natCast_nonneg (s (s r))))
    have hs := TreeR.le_trans hv (TreeR.add_le_add (TreeR.mul_le_mul_of_nonneg_left h1 hx)
      (TreeR.mul_le_mul_of_nonneg_left h2 hy))
    have ht : (𝟙 + b)*ofQ (a*a*d) + (b*(𝟙+b))*ofQ d =
        b * ofQ ((𝟙 + a)*(𝟙 + a)*d) := by
      unfold b
      rw [← ofQ_one,← ofQ_add,← ofQ_mul,← ofQ_mul,← ofQ_mul,← ofQ_add,← ofQ_mul]
      apply congrArg ofQ
      let u := PE.var o
      let v := PE.var TreeN.one
      have hh : polyCheck
        ((PE.one+u)*(u*u*v) + (u*(PE.one+u))*v)
        (u*((PE.one+u)*(PE.one+u)*v)) = true := by decide +kernel
      exact polyCheck_sound (ρ := lookup [a,d]) hh
    change b * δ p x z ≤ (𝟙+b)*ofQ (a*a*d) + (b*(𝟙+b))*ofQ d at hs
    rw [ht] at hs
    have hi : (𝟘 : F) ≤ ofQ (inv a) := by
      rw [← ofQ_zero]
      exact ofQ_le_ofQ (TOField.le_of_lt (TOField.inv_pos ha))
    have hg := TreeR.mul_le_mul_of_nonneg_left hi hs
    have he : ofQ (inv a) * b = 𝟙 := by
      rw [show b = ofQ a from rfl,← ofQ_mul,TField.inv_mul_cancel' (LocalStar.ne_zero_of_pos ha),ofQ_one]
    rw [← mul_assoc,← mul_assoc,he,one_mul,one_mul] at hg
    exact hg

theorem mask_neg (p : N) (f : N → Bool) (x : H p) :
    SignMask.flip p f (G p x) = G p (SignMask.flip p f x) := by
    apply omegaHaarCompletion_pair_ext p
    intro w
    rw [← SignMask.self,omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_neg_right,
      SignMask.self]

theorem neg_distance (p : N) (x y : H p) : δ p (G p x) (G p y) = δ p x y := by
    apply EdgeLift.isometry p (G p) _ x y
    intro a b
    rw [omegaHaarCompletion_pair_neg_left,omegaHaarCompletion_pair_neg_right,neg_neg]

def rate (k : TreeN) : QStar :=
    RootLayer.twice (RootLayer.twice (RootLayer.twice (inv (r249P k))))

theorem parity_step (p : N) (j : Letter) (w : Schedule) (k : TreeN) (e : J)
    (hk : TreeN.PathLE (TurnBound.base e.1 e.2) k)
    (hj : TreeN.PathLE k j.2.1 ∧ TreeN.PathLE j.2.1 j.2.2) :
    δ p (OtherRoot.move p j.1 j.2.1 j.2.2 (SignMask.flip p (parity w) (U p e)))
      (SignMask.flip p (parity (j :: w)) (U p e)) ≤ ofQ (rate k) := by
    have hh := TurnBound.estimate_le p j.1 e.1 e.2 j.2.1 j.2.2 k hk hj.1 hj.2
    have ht : parity (j :: w) = fun a => xor (SignMask.row j.1 a) (parity w a) := rfl
    rw [ht,← SignMask.combine,SignMask.edge p (parity w) e]
    cases h : parity w e.1 with
    | false => exact hh
    | true =>
      change δ p (OtherRoot.move p j.1 j.2.1 j.2.2 (G p (U p e)))
        (SignMask.flip p (SignMask.row j.1) (G p (U p e))) ≤ _
      rw [TurnBound.move_neg,mask_neg,neg_distance]
      exact hh

theorem word_bound (p : N) (w : Schedule) (k : TreeN) (e : J)
    (hk : TreeN.PathLE (TurnBound.base e.1 e.2) k) (hw : admissible k w) :
    δ p (run p w (U p e)) (SignMask.flip p (parity w) (U p e)) ≤ ofQ (cost k (Word.depth w)) := by
    induction w with
    | nil =>
      change δ p (U p e) (SignMask.flip p (fun _ => false) (U p e)) ≤ ofQ ((𝟘 * 𝟘) * rate k)
      rw [SignMask.none,r73HaarSqDist,← omegaHaarCompletion_pair_self,
        (omegaHaarCompletion_pair_definite p _).mpr ((omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl),
        zero_mul,zero_mul,ofQ_zero]
      exact TreeR.le_refl _
    | cons j w ih =>
      have hj := hw j (Or.inl rfl)
      have hr : admissible k w := fun a ha => hw a (Or.inr ha)
      have hy := parity_step p j w k e hk hj
      let g := OtherRoot.move p j.1 j.2.1 j.2.2
      have hx : δ p (g (run p w (U p e))) (g (SignMask.flip p (parity w) (U p e))) ≤
          ofQ (cost k (Word.depth w)) := by
        rw [EdgeLift.isometry p g (OtherRoot.move_pair p j.1 j.2.1 j.2.2)]
        exact ih hr
      cases w with
      | nil =>
        change δ p (g (SignMask.flip p (fun _ => false) (U p e))) _ ≤ _ at hy
        rw [SignMask.none] at hy
        change δ p (g (U p e)) _ ≤ ofQ (((𝟙 + 𝟘) * (𝟙 + 𝟘)) * rate k)
        rw [add_zero,one_mul,one_mul]
        exact hy
      | cons a w =>
        exact weighted_step p _ _ _ (Word.depth w) (rate k) hx hy

theorem run_append (p : N) (w v : Schedule) (x : H p) :
    run p (w ++ v) x = run p w (run p v x) := by
    induction w with
    | nil => rfl
    | cons j w ih =>
      change OtherRoot.move p j.1 j.2.1 j.2.2 (run p (w ++ v) x) =
        OtherRoot.move p j.1 j.2.1 j.2.2 (run p w (run p v x))
      rw [ih]

theorem parity_append (w v : Schedule) (a : N) :
    parity (w ++ v) a = xor (parity w a) (parity v a) := by
    induction w with
    | nil =>
      change parity v a = xor false (parity v a)
      cases parity v a <;> rfl
    | cons j w ih =>
      change xor (SignMask.row j.1 a) (parity (w ++ v) a) =
        xor (xor (SignMask.row j.1 a) (parity w a)) (parity v a)
      rw [ih,Bool.xor_assoc]

theorem parity_double (w : Schedule) : parity (w ++ w) = fun _ => false := by
    funext a
    rw [parity_append,Bool.xor_self]

theorem admissible_append (k : TreeN) (w v : Schedule) (hw : admissible k w) (hv : admissible k v) :
    admissible k (w ++ v) := by
    intro j hj
    rw [← p3wl_appL_eq_append] at hj
    rcases inL_appL_cases w v hj with h | h
    · exact hw j h
    · exact hv j h

theorem double_bound (p : N) (w : Schedule) (k : TreeN) (e : J)
    (hk : TreeN.PathLE (TurnBound.base e.1 e.2) k) (hw : admissible k w) :
    δ p (run p w (run p w (U p e))) (U p e) ≤ ofQ (cost k (Word.depth w + Word.depth w)) := by
    have hh := word_bound p (w ++ w) k e hk (admissible_append k w w hw hw)
    rw [run_append,parity_double,SignMask.none,← p3wl_appL_eq_append,WordAlg.depth_appL] at hh
    exact hh

end LocalStar.Rootless.WordBound
