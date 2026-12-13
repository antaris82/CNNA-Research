import Phase3_0185.GenesisDRPPhasePreparation
import Phase3_0185.GenesisDRPMetastability

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless
open Energy

local notation "N" => OmegaNode TreeN.zero
local notation "R" => TreeR QStar
local notation "c" => ffRecordSelfAmplitude
local notation "d" => ffDRPPortTransfer

def ffDRPLoadPower (x : R) : TreeN → R
    | [] => 𝟙
    | _ :: n => ffDRPLoadPower x n * x

def ffDRPLoadMouth (g : FFLateralSite) (f : TreeN) (b : R) : TreeN → R
    | [] => 𝟘
    | _ :: n => -((b * ffDRPLoadPower (c g f) n) * d g f)

def ffDRPLoadTrain (g : FFLateralSite) (f : TreeN) (b : R) : TreeN → List R
    | [] => []
    | _ :: n => ffDRPLoadMouth g f b n :: ffDRPLoadTrain g f b n

def ffDRPLoadBank (g : FFLateralSite) (f : TreeN) : TreeN → R → List R → List R
    | [], _, bs => bs
    | _ :: n, e, bs => ffDRPLoadBank g f n (e * c g f) (e * d g f :: bs)

theorem ff_drp_load_one (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (v e : R) :
    ffDRPNext g f (-(v*d g f)) (v*c g f + e) = v + e*c g f ∧
        ffDRPEmit g f (-(v*d g f)) (v*c g f + e) = e*d g f := by
    have hc := ff_drp_phase_prep_coeff_sum p g f hf
    have ha : (v*d g f)*omegaRealTwo + (v*c g f)*c g f = v := by
        calc
            _ = v*(c g f*c g f + omegaRealTwo*d g f) := by
                rw [left_distrib]
                simp only [mul_comm,mul_left_comm,add_comm]
            _ = v := by rw [hc,mul_one]
    constructor
    · change -(v*d g f)*(-omegaRealTwo)+(v*c g f+e)*c g f = _
      rw [neg_mul_neg,right_distrib,← add_assoc,ha]
    · change -(v*d g f)*c g f+(v*c g f+e)*d g f = _
      rw [neg_mul,right_distrib,← add_assoc]
      have h : (v*d g f)*c g f = (v*c g f)*d g f := by
          simp only [mul_assoc,mul_comm,mul_left_comm]
      rw [h,neg_add_cancel,zero_add]

theorem ff_drp_load_run (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (b : R) (n : TreeN) (e : R) (bs : List R) :
    ffDRPRun p g f n (ffDRPState p g f (ffDRPLoadMouth g f b n)
        (b*ffDRPLoadPower (c g f) n+e) (ffDRPLoadTrain g f b n) bs) =
    ffDRPState p g f 𝟘 (b+e*ffDRPLoadPower (c g f) n) []
        (ffDRPLoadBank g f n e bs) := by
    induction n generalizing e bs with
    | nil => simp only [ffDRPRun,ffDRPLoadMouth,ffDRPLoadPower,mul_one,ffDRPLoadTrain,ffDRPLoadBank]
    | cons k n ih =>
        cases k
        rw [ffDRPRun,ffDRPLoadTrain,ff_drp_autonomous_round p g f hf]
        have h : b*ffDRPLoadPower (c g f) (UnitChild.only :: n)+e = (b*ffDRPLoadPower (c g f) n)*c g f+e := by
            rw [ffDRPLoadPower,mul_assoc]
        rw [h,ffDRPLoadMouth]
        have hh := ff_drp_load_one p g f hf (b*ffDRPLoadPower (c g f) n) e
        rw [hh.1,hh.2,ih,ffDRPLoadBank]
        rw [mul_assoc,mul_comm (c g f) (ffDRPLoadPower (c g f) n),← ffDRPLoadPower]

theorem ff_drp_load_empty (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (b : R) (n : TreeN) :
    ffDRPRun p g f n (ffDRPState p g f (ffDRPLoadMouth g f b n) 𝟘
        (ffDRPLoadTrain g f b n) []) =
    ffDRPState p g f 𝟘 (b*(𝟙 + -(ffDRPLoadPower (c g f) n*ffDRPLoadPower (c g f) n))) []
        (ffDRPLoadBank g f n (-(b*ffDRPLoadPower (c g f) n)) []) := by
    have h := ff_drp_load_run p g f hf b n (-(b*ffDRPLoadPower (c g f) n)) []
    rw [add_neg_cancel] at h
    rw [h,neg_mul,mul_assoc,left_distrib,mul_one,mul_neg]

#print axioms LocalStar.Rootless.ff_drp_load_one
#print axioms LocalStar.Rootless.ff_drp_load_run
#print axioms LocalStar.Rootless.ff_drp_load_empty


def ffDRPLoadWeight (g : FFLateralSite) (f : TreeN) : R :=
    (𝟙 + -ffRecordAngle g f)*ffRecordAngle g f

local notation "q" => ffDRPLoadWeight

private theorem drp_load_sq_mul (a b : R) : (a*b)*(a*b) = a*a*(b*b) := by
    rw [mul_assoc a b,← mul_assoc b a,mul_comm b a,mul_assoc a b,← mul_assoc a a]

private theorem drp_load_energy_step (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (v : R) :
    (v*d g f)*(v*d g f)+(v*c g f)*(v*c g f)*q g f = v*v*q g f := by
    have h := ff_drp_phase_prep_coeff_sum p g f hf
    calc
        _ = v*v*q g f*(c g f*c g f+omegaRealTwo*d g f) := by
            rw [left_distrib]
            change (v*(omegaRealTwo*q g f))*(v*(omegaRealTwo*q g f))+
                (v*c g f)*(v*c g f)*q g f =
                v*v*q g f*(c g f*c g f)+v*v*q g f*(omegaRealTwo*(omegaRealTwo*q g f))
            let w := omegaRealTwo
            let z := q g f
            have hz : (w*z)*(w*z) = z*(w*(w*z)) := by
                calc
                    _ = (z*w)*(w*z) := congrArg (fun a => a*(w*z)) (mul_comm w z)
                    _ = _ := mul_assoc z w (w*z)
            rw [drp_load_sq_mul v (w*z),drp_load_sq_mul v (c g f),hz,add_comm]
            congr 1
            · rw [mul_assoc (v*v),mul_comm (c g f*c g f) (q g f),← mul_assoc]
            · exact (mul_assoc (v*v) z (w*(w*z))).symm
        _ = _ := by rw [h,mul_one]

def ffDRPLoadSum (g : FFLateralSite) (f : TreeN) (b : R) (n : TreeN) : R :=
    ffDRPLoadMouth g f b n * ffDRPLoadMouth g f b n +
        ffDRPTrainInputEnergy (ffDRPLoadTrain g f b n)

theorem ff_drp_load_inlet_budget (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (b : R) (n : TreeN) :
    ffDRPLoadSum g f b n+
        (b*ffDRPLoadPower (c g f) n)*(b*ffDRPLoadPower (c g f) n)*q g f = b*b*q g f := by
    induction n with
    | nil => simp only [ffDRPLoadSum,ffDRPLoadMouth,ffDRPLoadTrain,ffDRPLoadPower,
        ffDRPTrainInputEnergy,zero_mul,zero_add,mul_one]
    | cons k n ih =>
        cases k
        rw [ffDRPLoadSum,ffDRPLoadMouth,neg_mul_neg,ffDRPLoadTrain,ffDRPTrainInputEnergy,
            ffDRPLoadPower,← mul_assoc b]
        let v := b*ffDRPLoadPower (c g f) n
        change (v*d g f)*(v*d g f)+ffDRPLoadSum g f b n+(v*c g f)*(v*c g f)*q g f = _
        rw [add_comm _ (ffDRPLoadSum g f b n),add_assoc,drp_load_energy_step p g f hf,ih]

theorem ff_drp_load_bank_budget (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (n : TreeN) (e : R) (bs : List R) :
    ffDRPTrainInputEnergy (ffDRPLoadBank g f n e bs)+
        (e*ffDRPLoadPower (c g f) n)*(e*ffDRPLoadPower (c g f) n)*q g f =
        ffDRPTrainInputEnergy bs+e*e*q g f := by
    induction n generalizing e bs with
    | nil => simp only [ffDRPLoadBank,ffDRPLoadPower,mul_one]
    | cons k n ih =>
        cases k
        have hp : e*ffDRPLoadPower (c g f) (UnitChild.only :: n) = (e*c g f)*ffDRPLoadPower (c g f) n := by
            rw [ffDRPLoadPower,mul_comm (ffDRPLoadPower (c g f) n),← mul_assoc]
        rw [ffDRPLoadBank,hp,ih,ffDRPTrainInputEnergy,add_comm _ (ffDRPTrainInputEnergy bs),add_assoc,
            drp_load_energy_step p g f hf]

#print axioms LocalStar.Rootless.ff_drp_load_inlet_budget
#print axioms LocalStar.Rootless.ff_drp_load_bank_budget


private theorem drp_load_pyth_factor (x b u v : R)
    (h : x+(b*u)*(b*u)*v=b*b*v) :
    x = b*b*v*(𝟙 + -(u*u)) := by
    calc
        x = (x+(b*u)*(b*u)*v)+ -((b*u)*(b*u)*v) := by
            rw [add_assoc,add_neg_cancel,add_zero]
        _ = _ := by
            rw [h,left_distrib,mul_one,mul_neg]
            have ha : (b*u)*(b*u)*v = b*b*v*(u*u) := by
                simp only [mul_comm,mul_left_comm]
            rw [ha]

theorem ff_drp_load_reflection_fraction (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (b : R) (n : TreeN) :
    let u := ffDRPLoadPower (c g f) n
    ffDRPTrainInputEnergy (ffDRPLoadBank g f n (-(b*u)) []) =
        (u*u)*ffDRPLoadSum g f b n := by
    dsimp only
    let u := ffDRPLoadPower (c g f) n
    have hi := drp_load_pyth_factor _ b u (q g f) (ff_drp_load_inlet_budget p g f hf b n)
    have hr := ff_drp_load_bank_budget p g f hf n (-(b*u)) []
    rw [ffDRPTrainInputEnergy,zero_add] at hr
    rw [hi,drp_load_pyth_factor _ (-(b*u)) u (q g f) hr,neg_mul_neg]
    simp only [mul_assoc,mul_comm,mul_left_comm]
    rfl

#print axioms LocalStar.Rootless.ff_drp_load_reflection_fraction


theorem ff_drp_load_inlet_realization (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (b : R) (n : TreeN) :
    ffDRPRun p g f (TreeN.succ n)
        (ffDRPTrain p g TreeN.zero (ffDRPLoadMouth g f b n :: ffDRPLoadTrain g f b n)) =
    ffDRPState p g f 𝟘 (b*(𝟙 + -(ffDRPLoadPower (c g f) n*ffDRPLoadPower (c g f) n))) []
        (ffDRPLoadBank g f n (-(b*ffDRPLoadPower (c g f) n)) []) := by
    change ffDRPRun p g f (UnitChild.only :: n) _ = _; rw [ffDRPRun,ff_drp_train_at_mouth]
    rw [← ff_drp_load_empty p g f hf b n]
    unfold ffDRPState
    rw [omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero,
        show ffDRPBank p g TreeN.zero [] = omegaHaarCompletion_zero p from rfl,
        omegaHaarCompletion_add_zero]

theorem ff_drp_load_incident_energy (p : N) (g : FFLateralSite) (f : TreeN) (b : R) (n : TreeN) :
    omegaHaarCompletion_energy p
        (ffDRPTrain p g TreeN.zero (ffDRPLoadMouth g f b n :: ffDRPLoadTrain g f b n)) =
        ffDRPLoadSum g f b n := by
    rw [ff_drp_train_input_energy_exact,ffDRPTrainInputEnergy,ffDRPLoadSum]

#print axioms LocalStar.Rootless.ff_drp_load_inlet_realization
#print axioms LocalStar.Rootless.ff_drp_load_incident_energy


local notation "E" => omegaHaarCompletion_energy
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "s" => TreeN.succ
local notation "X" => ffLateralOut

private theorem drp_load_bank_orthogonal (p : N) (g : FFLateralSite) (k j : TreeN)
    (hj : TreeN.PathLT k (s j)) (xs : List R) : B p (X p g k) (ffDRPBank p g j xs) = 𝟘 := by
    induction xs generalizing j with
    | nil => exact omegaHaarCompletion_pair_zero_right p _
    | cons a xs ih =>
        have hn : k ≠ s j := fun he => TreeN.lt_irrefl _ (he ▸ hj)
        have h₀ : B p (X p g k) (X p g (s j)) = 𝟘 :=
            (ff_buffer_arm_gram p g.node g.arity g.out).2 k (s j) hn
        rw [ffDRPBank,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
            h₀,ih (s j) (TreeN.lt_of_lt_of_le hj (TreeN.le_of_lt (TreeN.lt_succ_self j.succ))),mul_zero,add_zero]

theorem ff_drp_load_bank_energy (p : N) (g : FFLateralSite) (j : TreeN) (xs : List R) :
    E p (ffDRPBank p g j xs) = ffDRPTrainInputEnergy xs := by
    induction xs generalizing j with
    | nil =>
        rw [ffDRPBank,ffDRPTrainInputEnergy,← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_zero_right]
    | cons a xs ih =>
        let y := X p g (s j)
        let z := ffDRPBank p g (s j) xs
        have ho : B p y z = 𝟘 := drp_load_bank_orthogonal p g (s j) _ (TreeN.lt_succ_self _) xs
        have ho' : B p z y = 𝟘 := by rw [omegaHaarCompletion_pair_comm,ho]
        have hn : B p y y = 𝟙 := (ff_buffer_arm_gram p g.node g.arity g.out).1 (s j)
        change E p (A p (S p a y) z) = a*a + ffDRPTrainInputEnergy xs
        rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_add_left,
            omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
            omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
            omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
            hn,ho,ho',mul_zero,add_zero,zero_add,mul_one,
            omegaHaarCompletion_pair_self p z]
        exact congrArg (fun t => a*a+t) (ih (s j))

theorem ff_drp_load_native_reflection_fraction (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (b : R) (n : TreeN) :
    let u := ffDRPLoadPower (c g f) n
    E p (ffDRPBank p g TreeN.zero (ffDRPLoadBank g f n (-(b*u)) [])) =
        (u*u)*E p (ffDRPTrain p g TreeN.zero (ffDRPLoadMouth g f b n :: ffDRPLoadTrain g f b n)) := by
    dsimp only
    rw [ff_drp_load_bank_energy,ff_drp_load_incident_energy]
    exact ff_drp_load_reflection_fraction p g f hf b n

#print axioms LocalStar.Rootless.ff_drp_load_bank_energy
#print axioms LocalStar.Rootless.ff_drp_load_native_reflection_fraction


theorem ff_drp_load_native_store_fraction (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (b : R) (n : TreeN) :
    let u := ffDRPLoadPower (c g f) n
    E p (S p (b*(𝟙 + -(u*u))) (ffRecordTransverse p g f)) =
        (𝟙 + -(u*u))*E p (ffDRPTrain p g TreeN.zero (ffDRPLoadMouth g f b n :: ffDRPLoadTrain g f b n)) := by
    dsimp only
    let u := ffDRPLoadPower (c g f) n
    rw [omegaHaarCompletion_energy_scale,ff_record_foreign_transverse_energy p g f hf,
        ff_drp_load_incident_energy,
        drp_load_pyth_factor _ b u (q g f) (ff_drp_load_inlet_budget p g f hf b n)]
    change (b*(𝟙 + -(u*u)))*(b*(𝟙 + -(u*u)))*q g f =
        (𝟙 + -(u*u))*(b*b*q g f*(𝟙 + -(u*u)))
    simp only [mul_assoc,mul_comm,mul_left_comm]

#print axioms LocalStar.Rootless.ff_drp_load_native_store_fraction

end LocalStar.Rootless
