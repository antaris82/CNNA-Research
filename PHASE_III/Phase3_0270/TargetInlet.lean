import Phase3_0270.EarlyInlet
import Phase3_0269.StreamSynthesis

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.JointStep CNNA.SixArmBudget CNNA.SixArmDecision CNNA.FiniteGain
open CNNA.ReducedScores
namespace CNNA.EarlyInlet

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "D" => r173RotationNorm
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "W" => omegaHaarCompletion_energy
local notation "R" => nativeOutletSurvival
local notation "P" => cl104Pow
local notation "E" => (fun k => (ofQ (eps k) : F))
local infix:50 " ≤ₚ " => TreeN.PathLE

open CNNA.StreamSynthesis
local notation "H" => c109Half
local notation "K" => OmegaHaarNamedEnergyCauchy
local notation "J" => omegaHaarNamedEnergy_class
local notation "B" => omegaHaarCompletion_pair

def projectAxis (d : Bool) (z : C) : C :=
    let a := axis d z * H
    (a,if d then -a else a)

theorem axis_project (d : Bool) (z : C) : axis d (projectAxis d z) = axis d z := by
    have e : axis d (projectAxis d z) = axis d z * H + axis d z * H := by
        cases d
        · rfl
        · change axis true z * H + -(-(axis true z * H)) = _
          rw [neg_neg]
    rw [e,← left_distrib,c109_half_double,mul_one]

theorem axis_orthogonal (d : Bool) (z : C) : axis (!d) (projectAxis d z) = 𝟘 := by
    cases d <;> exact add_neg_cancel _

theorem project_energy (d : Bool) (z : C) : D (projectAxis d z) = weight d z := by
    let a := axis d z * H
    have e : D (projectAxis d z) = a*a + a*a := by
        cases d
        · rfl
        · change a*a + (-a)*(-a) = _
          rw [neg_mul_neg]
    have h : a + a = axis d z := by
        unfold a
        rw [← left_distrib,c109_half_double,mul_one]
    rw [e,← left_distrib,h]
    rw [mul_comm]
    exact (mul_assoc (axis d z) (axis d z) H).symm

theorem projected_prefix (d : Bool) (a : Stream) (n : TreeN) :
        inputPrefix (fun j => projectAxis d (a j)) n = tally (weight d) n a := by
    induction n with
    | nil => rfl
    | cons j n ih =>
        cases j
        change D (projectAxis d (a n)) + inputPrefix (fun i => projectAxis d (a i)) n =
            tally (weight d) (s n) a
        rw [project_energy,ih,tally_last]

def projectName (d : Bool) (z : PairName) : PairName :=
    let h := constSeq (inv (𝟙+𝟙 : QStar))
    let a := mulSeq (addSeq z.1 (if d then negSeq z.2 else z.2)) h
    (a,if d then negSeq a else a)

theorem project_name (d : Bool) (z : PairName) :
        val (projectName d z) = projectAxis d (val z) := by
    cases d <;> rfl

variable (p : N) (c : SixArm.Site)
local notation "U" => (fun x => scale H (SixArm.bank p c x))
local notation "A" => (fun x d j => projectAxis d (SixArm.inlet p c x j))

def startName (X : K p) : K p :=
    let h := constSeq (inv (𝟙+𝟙 : QStar))
    omegaHaarNamedSum p
        (omegaHaarNamedScale p (mulSeq h (bankName p c X).1)
            (ffNamedBlock p c.g.first.node c.g.first.arity (ffBufferWord c.g.first.arity c.k o)))
        (omegaHaarNamedScale p (mulSeq h (bankName p c X).2)
            (ffNamedBlock p c.g.second.node c.g.second.arity (ffBufferWord c.g.second.arity c.l o)))

def targetPrefix (x : V p) (d : Bool) := preparePrefix p c (U x) (A x d)

def targetNames (X : K p) (d : Bool) :=
    sumsName p c (startName p c X) (fun j => projectName d (inputName p c X j))

theorem target_names (X : K p) (d : Bool) (n : TreeN) :
        J p (targetNames p c X d n) = targetPrefix p c (J p X) d n := by
    induction n with
    | nil => rfl
    | cons j n ih =>
        cases j
        let z := projectName d (inputName p c X n)
        have hz : val z = A (J p X) d n := by
            unfold z
            rw [project_name,input_name_eq]
        change omegaHaarCompletion_add p
            (r169Frame p (J p (arrivingName p c.g.first n)) (J p (arrivingName p c.g.second n))
                (val z).1 (val z).2)
            (J p (targetNames p c X d n)) = preparePrefix p c _ _ (s n)
        rw [add_one,ih,hz,arriving_name,arriving_name]
        rfl

theorem target_cauchy (X : K p) (d : Bool) :
        RCauchyMod (inputPrefix (A (J p X) d)) (inletMod p X) := by
    intro k i j hi hj
    change inputPrefix (fun n => projectAxis d (SixArm.inlet p c (J p X) n)) i ≤
        inputPrefix (fun n => projectAxis d (SixArm.inlet p c (J p X) n)) j + E k
    rw [projected_prefix,projected_prefix]
    exact TreeR.le_trans (after_mod p c X d k i hi) (TreeR.add_le_add_right _ (tally_mono d _ hj))


theorem target_pinned (X : K p) (d : Bool) :
        (fun n => omegaHaarNamedEnergyLimit p (targetNames p c X d n)) =
        (fun n => omegaHaarNamedEnergyCompletion_pinned p (targetPrefix p c (J p X) d n)) :=
    funext (fun n => congrArg (omegaHaarNamedEnergyCompletion_pinned p) (target_names p c X d n))

theorem target_pinned_cauchy (X : K p) (d : Bool) :
        OmegaPinnedRealEnergyCauchy
            (fun n => omegaHaarNamedEnergyLimit p (targetNames p c X d n)) (inletMod p X) := by
    rw [target_pinned]
    exact prefix_cauchy p c _ _ _ (target_cauchy p c X d)

def namedTarget (X : K p) (d : Bool) : V p :=
    J p (omegaHaarNamedDiagonal p (targetNames p c X d) (inletMod p X) (target_pinned_cauchy p c X d))

theorem named_target_limit (X : K p) (d : Bool) :
        OmegaHaarCompletionConverges p (targetPrefix p c (J p X) d) (namedTarget p c X d) := by
    unfold OmegaHaarCompletionConverges
    rw [← target_pinned]
    exact omegaHaarNamedDiagonal_strong p _ _ (target_pinned_cauchy p c X d)

def target (x : V p) (d : Bool) : V p :=
    Quotient.lift (fun X => namedTarget p c X d) (by
        intro X Y h
        have hxy : J p X = J p Y := Quotient.sound h
        have hx := named_target_limit p c X d
        rw [hxy] at hx
        exact omegaHaarCompletion_limit_unique p _ _ _ hx (named_target_limit p c Y d)) x

theorem target_limit (x : V p) (d : Bool) :
        OmegaHaarCompletionConverges p (targetPrefix p c x d) (target p c x d) := by
    induction x using Quotient.ind with
    | _ X => exact named_target_limit p c X d

theorem target_bank (x : V p) (d : Bool) :
        SixArm.bank p c (target p c x d) = scale H (SixArm.bank p c x) :=
    (limit_read p c _ _ _ (target_limit p c x d)).1

theorem target_inlet (x : V p) (d : Bool) :
        SixArm.inlet p c (target p c x d) = (fun j => projectAxis d (SixArm.inlet p c x j)) :=
    (limit_read p c _ _ _ (target_limit p c x d)).2.1

theorem target_tape (x : V p) (d : Bool) :
        SixArm.tape p c (target p c x d) = (fun _ => czero) :=
    (limit_read p c _ _ _ (target_limit p c x d)).2.2

theorem projected_limit (x : V p) (d : Bool) :
        ConvergesTo (inputPrefix (A x d)) (mass p c x d) := by
    have e : inputPrefix (A x d) =
            (fun n => tally (weight d) n (SixArm.inlet p c x)) :=
        funext (projected_prefix d (SixArm.inlet p c x))
    rw [e]
    exact mass_limit p c x d

theorem target_energy (x : V p) (d : Bool) :
        W p (target p c x d) = H*H * D (SixArm.bank p c x) + mass p c x d := by
    rw [← omegaHaarCompletion_pair_self,← scale_norm]
    exact limit_energy p c _ _ _ (target_limit p c x d) _ (projected_limit p c x d)


theorem target_minimal (x : V p) (d : Bool) (y : V p)
        (hb : SixArm.bank p c y = scale H (SixArm.bank p c x))
        (ha : SixArm.inlet p c y = (fun j => projectAxis d (SixArm.inlet p c x j))) :
        W p (target p c x d) ≤ W p y ∧
        (W p y = W p (target p c x d) ↔ y = target p c x d) := by
    constructor
    · rw [target_energy,← scale_norm,← omegaHaarCompletion_pair_self]
      exact least_bound p c _ _ _ hb ha _ (projected_limit p c x d)
    · rw [← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self]
      exact equality_characterization p c _ _ _ _ (target_limit p c x d) hb ha

theorem target_tail (x : V p) (d : Bool) (n : TreeN) :
        r73HaarSqDist p (target p c x d) (targetPrefix p c x d n) +
            tally (weight d) n (SixArm.inlet p c x) = mass p c x d := by
    rw [← projected_prefix]
    exact tail_identity p c _ _ _ (target_limit p c x d) _ (projected_limit p c x d) n

theorem mass_target (x : V p) (d : Bool) :
        mass p c (target p c x d) d = mass p c x d := by
    have h := mass_limit p c (target p c x d) d
    rw [target_inlet] at h
    have he (n : TreeN) : tally (weight d) n (A x d) =
            tally (weight d) n (SixArm.inlet p c x) := by
        induction n with
        | nil => rfl
        | cons j n ih =>
            cases j
            change tally (weight d) (s n) (A x d) = tally (weight d) (s n) (SixArm.inlet p c x)
            have e (z : C) : weight d (projectAxis d z) = weight d z := by
                rw [weight,axis_project]
                rfl
            rw [tally_last,tally_last,ih]
            exact congrArg (fun r => r + tally (weight d) n (SixArm.inlet p c x)) (e _)
    change ConvergesTo (fun n => tally (weight d) n (A x d)) _ at h
    rw [funext he] at h
    exact TreeR.limit_unique h (mass_limit p c x d)

theorem target_other (x : V p) (d : Bool) :
        mass p c (target p c x d) (!d) = 𝟘 := by
    have h := mass_limit p c (target p c x d) (!d)
    rw [target_inlet] at h
    have he (n : TreeN) : tally (weight (!d)) n (A x d) = 𝟘 := by
        induction n with
        | nil => rfl
        | cons j n ih =>
            cases j
            change tally (weight (!d)) (s n) (A x d) = 𝟘
            rw [tally_last,ih,add_zero]
            change weight (!d) (projectAxis d (SixArm.inlet p c x n)) = 𝟘
            rw [weight,axis_orthogonal,zero_mul,zero_mul]
    change ConvergesTo (fun n => tally (weight (!d)) n (A x d)) _ at h
    rw [funext he] at h
    exact TreeR.limit_unique h (omegaRealConverges_constant 𝟘)


local notation "Δ" => omegaHaarCompletion_difference

theorem axis_sub (d : Bool) (x y : C) :
        axis d (c106Diff x y) = axis d x + -axis d y := by
    cases d
    · change x.1 + -y.1 + (x.2 + -y.2) = x.1+x.2 + -(y.1+y.2)
      rw [neg_add,add_add_add_comm]
    · change x.1 + -y.1 + -(x.2 + -y.2) = x.1+ -x.2 + -(y.1+ -y.2)
      rw [neg_add,neg_add,add_add_add_comm]

theorem mass_sub_target (x : V p) (d : Bool) :
        mass p c (Δ p x (target p c x d)) d = 𝟘 := by
    let y := Δ p x (target p c x d)
    have h := mass_limit p c y d
    have he (n : TreeN) : tally (weight d) n (SixArm.inlet p c y) = 𝟘 := by
        induction n with
        | nil => rfl
        | cons j n ih =>
            cases j
            change tally (weight d) (s n) (SixArm.inlet p c y) = 𝟘
            rw [tally_last,ih,add_zero]
            unfold y
            rw [TruncatedScores.inlet_difference,target_inlet,weight,axis_sub,axis_project,
                add_neg_cancel,zero_mul,zero_mul]
    rw [funext he] at h
    exact TreeR.limit_unique h (omegaRealConverges_constant 𝟘)

theorem bank_target (x : V p) (d : Bool) :
        D (SixArm.bank p c (target p c x d)) = H * H * D (SixArm.bank p c x) := by
    rw [target_bank,scale_norm]

theorem bank_residual (x : V p) (d : Bool) :
        SixArm.bank p c (Δ p x (target p c x d)) = SixArm.bank p c (target p c x d) := by
    have he (t : F) : t + -(H*t) = H*t := by
        have h : H*t + H*t = t := by rw [← right_distrib,c109_half_double,one_mul]
        have h1 := congrArg (fun z => z + -(H*t)) h.symm
        change t + -(H*t) = H*t + H*t + -(H*t) at h1
        rw [add_assoc,add_neg_cancel,add_zero] at h1
        exact h1
    rw [TruncatedScores.bank_difference,target_bank]
    exact Prod.ext (he _) (he _)

theorem bank_sub_target (x : V p) (d : Bool) :
        D (SixArm.bank p c (Δ p x (target p c x d))) = H * H * D (SixArm.bank p c x) := by
    rw [bank_residual,bank_target]

end CNNA.EarlyInlet
