import Phase3_0253.CR5901637bMemoryWitness

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent CNNA.PairedRadiation CNNA.EmissionBalance
open CNNA.FeedbackLaw CNNA.MemoryGeometry CNNA.MemoryLaw

namespace CNNA.BankEigen

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "K" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "I" => cnnaMemory_iter
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable (p : N) (c : Ports) (b : TreeN) (t : K)
local notation "a" => cl104A b
local notation "r" => (a*a)
local notation "M" => ray p c b t
local notation "F" => drive p c b t
local notation "G" => MemoryLaw.inverse p c b t
local notation "E" => evolve p c b t
local notation "κ" => (t*(a+a))

def sign (minus : Bool) : K := if minus then -𝟙 else 𝟙

def axis (minus : Bool) : V p :=
    A p (M false) (S p (sign minus) (M true))

def rate (weak minus : Bool) : K := if weak && minus then -r else r

local notation "X" => axis p c b t

theorem rate_sq (weak minus : Bool) :
    rate b weak minus * rate b weak minus = r*r := by
    unfold rate
    split
    · exact neg_mul_neg _ _
    · rfl

theorem first (ht : (𝟙+r)*t=𝟙) (minus : Bool) :
    B p (X minus) (M false) = 𝟙 + sign minus * κ := by
    rw [axis,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
        ray_unit p c b t ht,ray_gram p c b t ht true false,
        ite_eq_right (by intro h; cases h)]

theorem second (ht : (𝟙+r)*t=𝟙) (minus : Bool) :
    B p (X minus) (M true) = sign minus * B p (X minus) (M false) := by
    rw [first p c b t ht,axis,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
        ray_unit p c b t ht,ray_gram p c b t ht false true,
        ite_eq_right (by intro h; cases h)]
    cases minus <;> simp only [sign,ite_true,Bool.false_eq_true,ite_false,neg_mul,
        one_mul,neg_add,neg_neg,add_comm κ]

theorem orthogonal (ht : (𝟙+r)*t=𝟙) (minus : Bool) :
    B p (X minus) (X (!minus)) = 𝟘 := by
    change B p (X minus) (A p (M false) (S p (sign (!minus)) (M true))) = _
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        second p c b t ht]
    cases minus <;> simp only [Bool.not_false,Bool.not_true,sign,Bool.false_eq_true,ite_false,
        ite_true,neg_mul,one_mul,add_neg_cancel]

theorem weight (ht : (𝟙+r)*t=𝟙) (minus : Bool) :
    B p (X minus) (X minus) =
        (𝟙 + sign minus * κ) + (𝟙 + sign minus * κ) := by
    change B p (X minus) (A p (M false) (S p (sign minus) (M true))) = _
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        second p c b t ht,first p c b t ht]
    cases minus <;> simp only [sign,Bool.false_eq_true,ite_false,ite_true,neg_mul,one_mul,neg_neg]

include p c in
theorem first_pos (ht : (𝟙+r)*t=𝟙) (minus : Bool) : 𝟘 < 𝟙 + sign minus * κ := by
    have hu := DirectionWalk.positive b false
    rw [DirectionWalk.length_sq] at hu
    cases minus
    · change 𝟘 < 𝟙 + 𝟙 * κ
      rw [one_mul]
      have ht' : 𝟘 < t := by
          apply c109_pos_of_mul_pos hu
          rw [mul_comm,ht]
          exact zero_lt_one
      have ha := PaperFNativeSampling.native_outlet_amplitude_pos b
      exact r177Positive_add _ _ zero_lt_one (TreeR.mul_pos ht' (r177Positive_add _ _ ha ha))
    · change 𝟘 < 𝟙 + (-𝟙) * κ
      rw [neg_mul,one_mul]
      have hr : 𝟘 < r := (PaperFNativeSampling.native_outlet_survival_interval b).1
      apply c109_pos_of_mul_pos hr
      have h := TreeR.add_lt_add_right (-(r*κ)) (alternating_below p c b t ht)
      rw [add_neg_cancel] at h
      rw [mul_comm,left_distrib,mul_one,mul_neg]
      exact h

theorem positive (ht : (𝟙+r)*t=𝟙) (minus : Bool) :
    𝟘 < B p (X minus) (X minus) := by
    rw [weight p c b t ht]
    exact r177Positive_add _ _ (first_pos p c b t ht minus) (first_pos p c b t ht minus)

theorem one_step (ht : (𝟙+r)*t=𝟙) (weak minus d : Bool) :
    r * B p (X minus) (M (follow weak d)) = rate b weak minus * B p (X minus) (M d) := by
    cases weak
    · rfl
    · cases minus <;> cases d <;>
          simp only [follow,Bool.not_false,Bool.not_true,rate,Bool.true_and,Bool.false_eq_true,
            ite_false,ite_true,second p c b t ht,sign,neg_mul,one_mul,mul_neg,neg_neg]

theorem coeff (ht : (𝟙+r)*t=𝟙) (weak minus d : Bool) (n : TreeN) :
    cl104Pow r n * B p (X minus) (M (orders weak d n)) =
      cl104Pow (rate b weak minus) n * B p (X minus) (M d) := by
    induction n with
    | nil => rfl
    | cons h n ih =>
        cases h
        change cl104Pow r (s n) * B p (X minus) (M (follow weak (orders weak d n))) =
            cl104Pow (rate b weak minus) (s n) * B p (X minus) (M d)
        rw [cl104_pow_succ,cl104_pow_succ,mul_comm r,mul_assoc,one_step p c b t ht,
            mul_left_comm,ih,mul_assoc]

theorem column (ht : (𝟙+r)*t=𝟙) (weak minus d : Bool) (n : TreeN) :
    B p (X minus) (E weak d n) =
      cl104Pow (rate b weak minus) n * B p (X minus) (M d) := by
    have hz : B p (X minus) (train p c b (orders weak d) n o) = 𝟘 := by
        rw [axis,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
            silent,silent,mul_zero,add_zero]
    rw [unrolled p c b t ht,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        hz,add_zero,coeff p c b t ht]

theorem track (weak minus : Bool) (n : TreeN) :
    I p (F weak) n (X minus) = A p (E weak false n) (S p (sign minus) (E weak true n)) := by
    induction n with
    | nil => rfl
    | cons h n ih =>
        cases h
        change F weak (I p (F weak) n (X minus)) =
            A p (F weak (E weak false n)) (S p (sign minus) (F weak (E weak true n)))
        rw [ih,linear_add,linear_scale]

theorem transport (ht : (𝟙+r)*t=𝟙) (weak minus other : Bool) (n : TreeN) :
    B p (X minus) (I p (F weak) n (X other)) =
      cl104Pow (rate b weak minus) n * B p (X minus) (X other) := by
    rw [track,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        column p c b t ht,column p c b t ht,mul_left_comm (sign other),← left_distrib]
    rw [axis,axis,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right]

theorem forward (ht : (𝟙+r)*t=𝟙) (weak minus : Bool) (n : TreeN) :
    B p (X minus) (I p (F weak) n (X minus)) =
      cl104Pow (rate b weak minus) n * B p (X minus) (X minus) :=
    transport p c b t ht weak minus minus n

theorem orthogonal_forward (ht : (𝟙+r)*t=𝟙) (weak minus : Bool) (n : TreeN) :
    B p (X minus) (I p (F weak) n (X (!minus))) = 𝟘 := by
    rw [transport p c b t ht,orthogonal p c b t ht,mul_zero]

theorem shift (weak : Bool) (x : V p) (n : TreeN) :
    I p (F weak) n (F weak x) = F weak (I p (F weak) n x) := by
    induction n with
    | nil => rfl
    | cons h n ih =>
        cases h
        exact congrArg (F weak) ih

theorem adjoint (ht : (𝟙+r)*t=𝟙) (weak : Bool) (x y : V p) (n : TreeN) :
    B p x (I p (G weak) n y) = B p (I p (F weak) n x) y := by
    induction n generalizing x with
    | nil => rfl
    | cons h n ih =>
        cases h
        change B p x (G weak (I p (G weak) n y)) = B p (F weak (I p (F weak) n x)) y
        rw [← MemoryLaw.pair p c b t ht weak x,
            (reversible p c b t ht weak _).2,ih,shift]

theorem backward (ht : (𝟙+r)*t=𝟙) (weak minus : Bool) (n : TreeN) :
    B p (X minus) (I p (G weak) n (X minus)) =
      cl104Pow (rate b weak minus) n * B p (X minus) (X minus) := by
    rw [adjoint p c b t ht,omegaHaarCompletion_pair_comm,forward p c b t ht]

theorem orthogonal_backward (ht : (𝟙+r)*t=𝟙) (weak minus : Bool) (n : TreeN) :
    B p (X minus) (I p (G weak) n (X (!minus))) = 𝟘 := by
    rw [adjoint p c b t ht,omegaHaarCompletion_pair_comm,transport p c b t ht,
        omegaHaarCompletion_pair_comm,orthogonal p c b t ht,mul_zero]

end CNNA.BankEigen
