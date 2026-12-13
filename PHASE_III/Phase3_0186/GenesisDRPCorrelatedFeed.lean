import Phase3_0185.GenesisDRPMatchedLoading
open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless

local notation "drpN3" => (TreeN.succ TreeN.two)
open Energy

local notation "o" => TreeN.zero
local notation "i1" => TreeN.one
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "R" => TreeR QStar
local notation "E" => omegaHaarCompletion_energy
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero

local notation "c" => ffRecordSelfAmplitude
local notation "d" => ffDRPPortTransfer
local notation "w" => omegaRealTwo

def ffDRPProfileSign (sg : Bool) (x : R) : R := if sg then -x else x

def ffDRPProfileNextSign (alt sg : Bool) : Bool := if alt then !sg else sg

def profileDrive (g : FFLateralSite) : R := w*d g i1

def ffDRPProfileIn (g : FFLateralSite) (sg : Bool) : R := ffDRPProfileSign sg (profileDrive g)

def ffDRPProfileSeed (g : FFLateralSite) (alt sg : Bool) : R :=
    ffDRPProfileSign sg (if alt then -(𝟙 + -c g i1) else 𝟙+c g i1)

def ffDRPProfileMemory (g : FFLateralSite) (alt sg : Bool) : R :=
    (-w)*ffDRPProfileSeed g alt sg

def ffDRPProfileOut (g : FFLateralSite) (alt sg : Bool) : R :=
    ffDRPProfileSign sg (ffDRPProfileIn g (!alt))

theorem ff_drp_profile_seed_exact (g : FFLateralSite) (alt sg : Bool) :
    (-w)*ffDRPProfileSeed g alt sg = ffDRPProfileMemory g alt sg := rfl

theorem ff_drp_profile_step (p : N) (g : FFLateralSite) (h : g.arity = o) (alt sg : Bool) :
    ffDRPNext g i1 (ffDRPProfileIn g sg) (ffDRPProfileMemory g alt sg) =
        ffDRPProfileMemory g alt (ffDRPProfileNextSign alt sg) ∧
    ffDRPEmit g i1 (ffDRPProfileIn g sg) (ffDRPProfileMemory g alt sg) = ffDRPProfileOut g alt sg := by
    have hf : TreeN.PathLE g.arity i1 := h ▸ TreeN.zero_le i1
    let x := c g i1
    let y := d g i1
    have hsum : x*x+w*y = 𝟙 := ff_drp_phase_prep_coeff_sum p g i1 hf
    have hplus : w*y + (𝟙+x)*x = 𝟙+x := by
        rw [right_distrib,one_mul]
        calc
            _ = (x*x+w*y)+x := by simp only [add_comm,add_left_comm]
            _ = _ := by rw [hsum]
    have hminus : w*y + -((𝟙 + -x)*x) = 𝟙 + -x := by
        rw [right_distrib,one_mul,neg_mul,neg_add,neg_neg]
        calc
            _ = (x*x+w*y)+ -x := by simp only [add_assoc,add_comm]
            _ = _ := by rw [hsum]
    have hnp : ffDRPNext g i1 (w*y) ((-w)*(𝟙+x)) = (-w)*(𝟙+x) := by
        change (w*y)*(-w) + ((-w)*(𝟙+x))*x = _
        rw [mul_comm (w*y) (-w),mul_assoc,← left_distrib,hplus]
    have hnm : ffDRPNext g i1 (w*y) ((-w)*(-(𝟙 + -x))) = (-w)*(𝟙 + -x) := by
        change (w*y)*(-w) + ((-w)*(-(𝟙 + -x)))*x = _
        rw [mul_comm (w*y) (-w),mul_assoc,neg_mul (𝟙 + -x) x,← left_distrib,hminus]
    have hep : ffDRPEmit g i1 (w*y) ((-w)*(𝟙+x)) = -(w*y) := by
        change (w*y)*x + ((-w)*(𝟙+x))*y = _
        have hr : ((-w)*(𝟙+x))*y = (w*y)*(-(𝟙+x)) := by
            simp only [neg_mul,mul_neg,mul_assoc,mul_comm,mul_left_comm]
        rw [hr,← left_distrib,neg_add,← add_assoc,add_comm x (-𝟙),add_assoc,add_neg_cancel,add_zero,mul_neg,mul_one]
    have hem : ffDRPEmit g i1 (w*y) ((-w)*(-(𝟙 + -x))) = w*y := by
        change (w*y)*x + ((-w)*(-(𝟙 + -x)))*y = _
        have hr : ((-w)*(-(𝟙 + -x)))*y = (w*y)*(𝟙 + -x) := by
            simp only [neg_mul_neg,mul_assoc,mul_comm,mul_left_comm]
        rw [hr,← left_distrib,← add_assoc,add_comm x 𝟙,add_assoc,add_neg_cancel,add_zero,mul_one]
    have hs (m : Bool) :
        ffDRPNext g i1 (ffDRPProfileIn g false) (ffDRPProfileMemory g m false) =
            ffDRPProfileMemory g m (ffDRPProfileNextSign m false) ∧
        ffDRPEmit g i1 (ffDRPProfileIn g false) (ffDRPProfileMemory g m false) = ffDRPProfileOut g m false := by
        cases m
        · exact ⟨hnp,hep⟩
        · simpa only [ffDRPProfileNextSign,ffDRPProfileMemory,ffDRPProfileSeed,ffDRPProfileIn,
              ffDRPProfileOut,ffDRPProfileSign,profileDrive,Bool.false_eq_true,ite_true,ite_false,
              Bool.not_false,Bool.not_true,neg_neg] using And.intro hnm hem
    cases sg
    · exact hs alt
    · have hnext : ffDRPNext g i1 (-ffDRPProfileIn g false) (-ffDRPProfileMemory g alt false) =
          -ffDRPNext g i1 (ffDRPProfileIn g false) (ffDRPProfileMemory g alt false) := by
          simp only [ffDRPNext,neg_mul,neg_add]
      have hout : ffDRPEmit g i1 (-ffDRPProfileIn g false) (-ffDRPProfileMemory g alt false) =
          -ffDRPEmit g i1 (ffDRPProfileIn g false) (ffDRPProfileMemory g alt false) := by
          simp only [ffDRPEmit,neg_mul,neg_add]
      have hn : ffDRPProfileMemory g alt true = -ffDRPProfileMemory g alt false := by
          unfold ffDRPProfileMemory
          change (-w)*(-(if alt then -(𝟙 + -x) else 𝟙+x)) = _
          rw [mul_neg]
          rfl
      change ffDRPNext g i1 (-ffDRPProfileIn g false) (ffDRPProfileMemory g alt true) = _ ∧
          ffDRPEmit g i1 (-ffDRPProfileIn g false) (ffDRPProfileMemory g alt true) = _
      rw [hn,hnext,hout,(hs alt).1,(hs alt).2]
      cases alt <;> simp only [ffDRPProfileNextSign,ffDRPProfileMemory,ffDRPProfileSeed,ffDRPProfileOut,
          ffDRPProfileSign,Bool.false_eq_true,ite_false,ite_true,Bool.not_false,Bool.not_true,
          mul_neg,neg_neg,and_self]

theorem ff_drp_profile_same_occupancy (g : FFLateralSite) (alt sg : Bool) :
    ffDRPProfileOut g alt sg * ffDRPProfileOut g alt sg = profileDrive g * profileDrive g ∧
    ffDRPProfileIn g sg * ffDRPProfileIn g sg = profileDrive g * profileDrive g := by
    cases alt <;> cases sg <;>
      simp only [ffDRPProfileOut,ffDRPProfileIn,ffDRPProfileSign,Bool.false_eq_true,
        ite_false,ite_true,Bool.not_false,Bool.not_true,neg_neg,neg_mul_neg,and_self]

def ffDRPProfileFuture (g : FFLateralSite) (alt sg : Bool) : TreeN → List R
    | [] => []
    | _ :: n =>
      let sg' := ffDRPProfileNextSign alt sg
      ffDRPProfileIn g sg' :: ffDRPProfileFuture g alt sg' n

def ffDRPProfileSignAt (alt sg : Bool) : TreeN → Bool
    | [] => sg
    | _ :: n => ffDRPProfileSignAt alt (ffDRPProfileNextSign alt sg) n

def ffDRPProfileBank (g : FFLateralSite) (alt sg : Bool) : TreeN → List R → List R
    | [], bs => bs
    | _ :: n, bs => ffDRPProfileBank g alt (ffDRPProfileNextSign alt sg) n (ffDRPProfileOut g alt sg :: bs)

theorem ff_drp_profile_run (p : N) (g : FFLateralSite) (h : g.arity = o)
    (alt sg : Bool) (n : TreeN) (bs : List R) :
    ffDRPRun p g i1 n (ffDRPState p g i1 (ffDRPProfileIn g sg) (ffDRPProfileMemory g alt sg)
        (ffDRPProfileFuture g alt sg n) bs) =
    ffDRPState p g i1 (ffDRPProfileIn g (ffDRPProfileSignAt alt sg n))
        (ffDRPProfileMemory g alt (ffDRPProfileSignAt alt sg n)) []
        (ffDRPProfileBank g alt sg n bs) := by
    have hf : TreeN.PathLE g.arity i1 := h ▸ TreeN.zero_le i1
    induction n generalizing sg bs with
    | nil => rfl
    | cons drpUnit n ih =>
        cases drpUnit
        rw [ffDRPRun,ffDRPProfileFuture,ff_drp_autonomous_round p g i1 hf,
            (ff_drp_profile_step p g h alt sg).1,(ff_drp_profile_step p g h alt sg).2,
            ffDRPProfileSignAt,ffDRPProfileBank]
        exact ih (ffDRPProfileNextSign alt sg) _

def ffDRPProfileInput (p : N) (g : FFLateralSite) (alt sg : Bool) (n : TreeN) : H p :=
    let k := ffDRPProfileSeed g alt sg
    ffDRPTrain p g o (ffDRPPrepPulseOne g i1 k :: ffDRPPrepPulseTwo g i1 k ::
      ffDRPProfileIn g sg :: ffDRPProfileFuture g alt sg n)

theorem ff_drp_profile_prepared_from_source (p : N) (g : FFLateralSite) (h : g.arity = o)
    (alt sg : Bool) (n : TreeN) :
    ffDRPRun p g i1 drpN3 (ffDRPProfileInput p g alt sg n) =
    ffDRPState p g i1 (ffDRPProfileIn g sg) (ffDRPProfileMemory g alt sg)
      (ffDRPProfileFuture g alt sg n) [𝟘, ffDRPPrepRadiation g i1 (ffDRPProfileSeed g alt sg), 𝟘] := by
    have hf : TreeN.PathLE g.arity i1 := h ▸ TreeN.zero_le i1
    let k := ffDRPProfileSeed g alt sg
    let xs := ffDRPPrepPulseOne g i1 k :: ffDRPPrepPulseTwo g i1 k ::
      ffDRPProfileIn g sg :: ffDRPProfileFuture g alt sg n
    have he : ffDRPState p g i1 𝟘 𝟘 xs [] = ffDRPTrain p g o xs := by
        simp only [ffDRPState,ffDRPBank,omegaHaarCompletion_scale_zero,omegaHaarCompletion_zero_add,
            omegaHaarCompletion_add_zero]
    have h0 : ffDRPNext g i1 𝟘 𝟘 = 𝟘 := by simp only [ffDRPNext,zero_mul,add_zero]
    have h1 : ffDRPEmit g i1 𝟘 𝟘 = 𝟘 := by simp only [ffDRPEmit,zero_mul,add_zero]
    have hr : ffDRPEmit g i1 (ffDRPPrepPulseOne g i1 k) 𝟘 = ffDRPPrepRadiation g i1 k := by
        simp only [ffDRPPrepRadiation,ffDRPEmit,zero_mul,add_zero]
    have hk := ff_drp_prep_pulse_cancellation p g i1 hf k
    dsimp only at hk
    change ffDRPRun p g i1 (UnitChild.only :: UnitChild.only :: UnitChild.only :: []) (ffDRPTrain p g o xs) = _
    rw [← he]
    dsimp only [xs]
    rw [ffDRPRun,ff_drp_autonomous_round p g i1 hf,h0,h1,
        ffDRPRun,ff_drp_autonomous_round p g i1 hf,hr,
        ffDRPRun,ff_drp_autonomous_round p g i1 hf,hk.1,hk.2]
    change ffDRPState p g i1 (ffDRPProfileIn g sg) ((-omegaRealTwo)*ffDRPProfileSeed g alt sg) _ _ = _
    rfl

theorem ff_drp_profile_port_readout (p : N) (g : FFLateralSite) (h : g.arity = o)
    (alt sg : Bool) (n : TreeN) (bs : List R) :
    B p (ffLateralOut p g (TreeN.succ o)) (ffRecordMixedStep p g i1
        (ffDRPState p g i1 (ffDRPProfileIn g sg) (ffDRPProfileMemory g alt sg)
          (ffDRPProfileFuture g alt sg ((TreeN.succ n))) bs)) = ffDRPProfileOut g alt sg := by
    have hf : TreeN.PathLE g.arity i1 := h ▸ TreeN.zero_le i1
    rw [show ffDRPProfileFuture g alt sg (TreeN.succ n) = ffDRPProfileIn g (ffDRPProfileNextSign alt sg) :: ffDRPProfileFuture g alt (ffDRPProfileNextSign alt sg) n from rfl,ff_drp_fixed_readout p g i1 hf,(ff_drp_profile_step p g h alt sg).2]

def ffDRPProfileCutFuture (g : FFLateralSite) (alt sg : Bool) : TreeN → List R
    | [] => [𝟘]
    | _ :: n =>
      let sg' := ffDRPProfileNextSign alt sg
      ffDRPProfileIn g sg' :: ffDRPProfileCutFuture g alt sg' n

theorem ff_drp_profile_cut_run (p : N) (g : FFLateralSite) (h : g.arity = o)
    (alt sg : Bool) (n : TreeN) (bs : List R) :
    ffDRPRun p g i1 ((TreeN.succ n))
        (ffDRPState p g i1 (ffDRPProfileIn g sg) (ffDRPProfileMemory g alt sg)
          (ffDRPProfileCutFuture g alt sg n) bs) =
    ffDRPState p g i1 𝟘 (ffDRPProfileMemory g alt (ffDRPProfileSignAt alt sg ((TreeN.succ n)))) []
        (ffDRPProfileBank g alt sg ((TreeN.succ n)) bs) := by
    have hf : TreeN.PathLE g.arity i1 := h ▸ TreeN.zero_le i1
    induction n generalizing sg bs with
    | nil =>
        unfold TreeN.succ UnaryPath.extend; rw [ffDRPRun,ffDRPProfileCutFuture,ff_drp_autonomous_round p g i1 hf,
            (ff_drp_profile_step p g h alt sg).1,(ff_drp_profile_step p g h alt sg).2]
        rfl
    | cons drpUnit n ih =>
        cases drpUnit
        unfold TreeN.succ UnaryPath.extend; rw [ffDRPRun,ffDRPProfileCutFuture,ff_drp_autonomous_round p g i1 hf,
            (ff_drp_profile_step p g h alt sg).1,(ff_drp_profile_step p g h alt sg).2,
            ffDRPProfileSignAt,ffDRPProfileBank]
        exact ih (ffDRPProfileNextSign alt sg) _

theorem ff_drp_profile_transient_step (p : N) (g : FFLateralSite) (h : g.arity = o)
    (alt sg : Bool) (e : R) :
    ffDRPNext g i1 (ffDRPProfileIn g sg) (ffDRPProfileMemory g alt sg+e) =
        ffDRPProfileMemory g alt (ffDRPProfileNextSign alt sg)+e*ffRecordSelfAmplitude g i1 ∧
    ffDRPEmit g i1 (ffDRPProfileIn g sg) (ffDRPProfileMemory g alt sg+e) =
        ffDRPProfileOut g alt sg+e*ffDRPPortTransfer g i1 := by
    constructor
    · have hp := (ff_drp_profile_step p g h alt sg).1
      unfold ffDRPNext at hp ⊢
      rw [right_distrib,← add_assoc,hp]
    · have hp := (ff_drp_profile_step p g h alt sg).2
      unfold ffDRPEmit at hp ⊢
      rw [right_distrib,← add_assoc,hp]
      rfl

def ffDRPProfileTransientBank (g : FFLateralSite) (alt sg : Bool) : TreeN → R → List R → List R
    | [], _, bs => bs
    | _ :: n, e, bs =>
      ffDRPProfileTransientBank g alt (ffDRPProfileNextSign alt sg) n
        (e*ffRecordSelfAmplitude g i1) ((ffDRPProfileOut g alt sg+e*ffDRPPortTransfer g i1)::bs)

theorem ff_drp_profile_transient_run (p : N) (g : FFLateralSite) (h : g.arity = o)
    (alt sg : Bool) (n : TreeN) (e : R) (bs : List R) :
    ffDRPRun p g i1 n (ffDRPState p g i1 (ffDRPProfileIn g sg) (ffDRPProfileMemory g alt sg+e)
        (ffDRPProfileFuture g alt sg n) bs) =
    ffDRPState p g i1 (ffDRPProfileIn g (ffDRPProfileSignAt alt sg n))
        (ffDRPProfileMemory g alt (ffDRPProfileSignAt alt sg n)+e*ffDRPLoadPower (ffRecordSelfAmplitude g i1) n)
        [] (ffDRPProfileTransientBank g alt sg n e bs) := by
    have hf : TreeN.PathLE g.arity i1 := h ▸ TreeN.zero_le i1
    induction n generalizing sg e bs with
    | nil => rw [ffDRPRun,ffDRPProfileFuture,ffDRPProfileSignAt,ffDRPLoadPower,mul_one,ffDRPProfileTransientBank]
    | cons drpUnit n ih =>
        cases drpUnit
        rw [ffDRPRun,ffDRPProfileFuture,ff_drp_autonomous_round p g i1 hf,
            (ff_drp_profile_transient_step p g h alt sg e).1,(ff_drp_profile_transient_step p g h alt sg e).2,
            ih,ffDRPProfileSignAt,ffDRPProfileTransientBank,ffDRPLoadPower,mul_assoc]
        rw [mul_comm (ffRecordSelfAmplitude g i1) (ffDRPLoadPower (ffRecordSelfAmplitude g i1) n)]

theorem ff_drp_profile_from_empty_memory (p : N) (g : FFLateralSite) (h : g.arity = o)
    (alt sg : Bool) (n : TreeN) :
    ffDRPRun p g i1 n (ffDRPState p g i1 (ffDRPProfileIn g sg) 𝟘 (ffDRPProfileFuture g alt sg n) []) =
    ffDRPState p g i1 (ffDRPProfileIn g (ffDRPProfileSignAt alt sg n))
        (ffDRPProfileMemory g alt (ffDRPProfileSignAt alt sg n)+
          (-ffDRPProfileMemory g alt sg)*ffDRPLoadPower (ffRecordSelfAmplitude g i1) n)
        [] (ffDRPProfileTransientBank g alt sg n (-ffDRPProfileMemory g alt sg) []) := by
    have ht := ff_drp_profile_transient_run p g h alt sg n (-ffDRPProfileMemory g alt sg) []
    rw [add_neg_cancel] at ht
    exact ht

theorem ff_drp_profile_pure_inlet (p : N) (g : FFLateralSite) (h : g.arity = o)
    (alt sg : Bool) (n : TreeN) :
    ffDRPRun p g i1 ((TreeN.succ n))
      (ffDRPTrain p g o (ffDRPProfileIn g sg :: ffDRPProfileFuture g alt sg n)) =
    ffDRPState p g i1 (ffDRPProfileIn g (ffDRPProfileSignAt alt sg n))
        (ffDRPProfileMemory g alt (ffDRPProfileSignAt alt sg n)+
          (-ffDRPProfileMemory g alt sg)*ffDRPLoadPower (ffRecordSelfAmplitude g i1) n)
        [] (ffDRPProfileTransientBank g alt sg n (-ffDRPProfileMemory g alt sg) []) := by
    change ffDRPRun p g i1 (UnitChild.only :: n) _ = _; rw [ffDRPRun,ff_drp_train_at_mouth]
    rw [← ff_drp_profile_from_empty_memory p g h alt sg n]
    unfold ffDRPState ffDRPBank
    rw [omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero,omegaHaarCompletion_add_zero]

theorem ff_drp_profile_bank_equal_energy (p : N) (g : FFLateralSite) (alt sg : Bool)
    (n : TreeN) (bs : List R) :
    E p (ffDRPBank p g o (ffDRPProfileBank g alt sg n bs)) =
    E p (ffDRPBank p g o (ffDRPProfileBank g false false n bs)) := by
    simp only [ff_drp_load_bank_energy]
    have h : ∀ (mode sign : Bool) (m : TreeN) (ys zs : List R),
        ffDRPTrainInputEnergy ys = ffDRPTrainInputEnergy zs →
        ffDRPTrainInputEnergy (ffDRPProfileBank g mode sign m ys) =
        ffDRPTrainInputEnergy (ffDRPProfileBank g false false m zs) := by
        intro mode sign m
        induction m generalizing sign with
        | nil => intro ys zs hy; exact hy
        | cons drpUnit m ih =>
            cases drpUnit
            intro ys zs hy
            rw [ffDRPProfileBank,ffDRPProfileBank]
            apply ih
            rw [ffDRPTrainInputEnergy,ffDRPTrainInputEnergy,
                (ff_drp_profile_same_occupancy g mode sign).1,(ff_drp_profile_same_occupancy g false false).1,hy]
    exact h alt sg n bs bs rfl

theorem ff_drp_profile_unfed_readout (p : N) (g : FFLateralSite) (h : g.arity = o)
    (alt sg : Bool) (bs : List R) :
    B p (ffLateralOut p g (TreeN.succ o)) (ffRecordMixedStep p g i1
        (ffDRPState p g i1 𝟘 (ffDRPProfileMemory g alt sg) [] bs)) =
    ffDRPProfileMemory g alt sg*d g i1 := by
    have hf : TreeN.PathLE g.arity i1 := h ▸ TreeN.zero_le i1
    have he : ffDRPState p g i1 𝟘 (ffDRPProfileMemory g alt sg) [] bs =
        ffDRPState p g i1 𝟘 (ffDRPProfileMemory g alt sg) [𝟘] bs := by
        simp only [ffDRPState,ffDRPTrain,omegaHaarCompletion_scale_zero,omegaHaarCompletion_zero_add]
    rw [he,ff_drp_fixed_readout p g i1 hf,ffDRPEmit,zero_mul,zero_add]
    rfl

set_option maxRecDepth 8192 in
private theorem profile_seven_ratio (g : FFLateralSite) (h : g.arity = o) :
    𝟙 + -c g i1 = ffDRPFuelDrive * (𝟙+c g i1) := by
    let third : QStar := (natCast : TreeN → QStar) ((TreeN.succ TreeN.two))
    let quarter : QStar := eps (K := QStar) (TreeN.succ i1)
    have hc : ffDRPCQ = -(third*quarter) :=
        of_decide_eq_true (inst := decEqK _ _) rfl
    rw [(ff_drp_binary_ternary_coeffs g h).1,hc]
    unfold ffDRPFuelDrive
    change ofQ (𝟙 : QStar)+ -ofQ (-(third*quarter)) = ofQ _*(ofQ (𝟙 : QStar)+ofQ (-(third*quarter)))
    rw [← ofQ_neg,← ofQ_add,← ofQ_add,← ofQ_mul]
    exact congrArg ofQ (of_decide_eq_true (inst := decEqK _ _) rfl)

theorem ff_drp_profile_hidden_energy_ratio (p : N) (g : FFLateralSite) (h : g.arity = o)
    (altSign constSign : Bool) :
    E p (S p (ffDRPProfileMemory g true altSign) (ffRecordTransverse p g i1)) =
    (ffDRPFuelDrive*ffDRPFuelDrive) *
        E p (S p (ffDRPProfileMemory g false constSign) (ffRecordTransverse p g i1)) := by
    have hr := profile_seven_ratio g h
    cases altSign <;> cases constSign <;>
      simp only [ffDRPProfileMemory,ffDRPProfileSeed,ffDRPProfileSign,Bool.false_eq_true,ite_false,ite_true,
          mul_neg,neg_mul,omegaHaarCompletion_energy_scale,neg_neg,hr] <;>
      simp only [mul_assoc,mul_comm,mul_left_comm]

theorem ff_drp_profile_unfed_energy_ratio (p : N) (g : FFLateralSite) (h : g.arity = o)
    (altSign constSign : Bool) (bs ks : List R) :
    let read := fun (mode sign : Bool) (rs : List R) =>
      B p (ffLateralOut p g (TreeN.succ o)) (ffRecordMixedStep p g i1
        (ffDRPState p g i1 𝟘 (ffDRPProfileMemory g mode sign) [] rs))
    read true altSign bs * read true altSign bs =
        (ffDRPFuelDrive*ffDRPFuelDrive)*(read false constSign ks * read false constSign ks) := by
    dsimp only
    rw [ff_drp_profile_unfed_readout p g h true altSign bs,
        ff_drp_profile_unfed_readout p g h false constSign ks]
    have hr := profile_seven_ratio g h
    cases altSign <;> cases constSign <;>
      simp only [ffDRPProfileMemory,ffDRPProfileSeed,ffDRPProfileSign,Bool.false_eq_true,ite_false,ite_true,
          mul_neg,neg_mul,neg_neg,hr] <;>
      simp only [mul_assoc,mul_comm,mul_left_comm]

#print axioms LocalStar.Rootless.ff_drp_profile_step
#print axioms LocalStar.Rootless.ff_drp_profile_same_occupancy
#print axioms LocalStar.Rootless.ff_drp_profile_run
#print axioms LocalStar.Rootless.ff_drp_profile_seed_exact
#print axioms LocalStar.Rootless.ff_drp_profile_prepared_from_source
#print axioms LocalStar.Rootless.ff_drp_profile_port_readout
#print axioms LocalStar.Rootless.ff_drp_profile_cut_run
#print axioms LocalStar.Rootless.ff_drp_profile_transient_step
#print axioms LocalStar.Rootless.ff_drp_profile_transient_run
#print axioms LocalStar.Rootless.ff_drp_profile_from_empty_memory
#print axioms LocalStar.Rootless.ff_drp_profile_pure_inlet
#print axioms LocalStar.Rootless.ff_drp_profile_bank_equal_energy
#print axioms LocalStar.Rootless.ff_drp_profile_unfed_readout
#print axioms LocalStar.Rootless.ff_drp_profile_hidden_energy_ratio
#print axioms LocalStar.Rootless.ff_drp_profile_unfed_energy_ratio
end LocalStar.Rootless
