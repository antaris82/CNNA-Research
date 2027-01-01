import ClockCheck
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless Energy
namespace CNNA.Relative
open CNNA.Lab
open CNNA.AutoPhase (site)
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "R" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "W" => ffDRPProtectedRound
variable (p : N)
def move := W p site TreeN.one
def orbit : Nat → H p → H p
    | 0, x => x
    | n+1, x => orbit n (move p x)

theorem conserved (n : Nat) (x y : H p) :
    B p (orbit p n x) (orbit p n y) = B p x y := by
    induction n generalizing x y with
    | zero => rfl
    | succ n ih =>
        rw [orbit,orbit,ih]
        exact ff_drp_protected_round_isometry p site rfl _ x y

def labState (x m : R) (xs : List R) (v : R × R) (old : List (R × R)) :=
    frame p x m xs v old [] []

theorem plain (x m : R) (xs : List R) (v : R × R) (old : List (R × R)) :
    labState p x m xs v old = addCell p (body p x xs (bank v) old) m := by
    simp only [labState,frame,world,ffDRPTrain,ffDRPBank,omegaHaarCompletion_add_zero]

theorem law (x m y z : R) (xs : List R) (v : R × R) (old : List (R × R)) :
    move p (labState p x m (y::z::xs) v old) =
    labState p z (leftOver x m y) xs (produced x m y) (v::old) := by
    rw [plain,plain]
    exact Lab.advance p x m y z xs v old

def source (xs : List R) := labState p 𝟘 𝟘 xs blank []
theorem pureTrain (xs : List R) : source p xs = ffDRPTrain p site o xs := by
    rw [source,plain,bodyCell]
    simp only [ffDRPState,bank,blank,neg_zero,add_zero,ffDRPBank,ffDRPStoredTrain,
        omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero,omegaHaarCompletion_zero_add]

theorem empty (xs : List R) (b : Bool) :
    omegaHaarCompletion_reminimize p (ffDRPRegisterCut site b) (source p xs) =
    omegaHaarCompletion_zero p := by
    unfold source labState
    rw [recordProjection,ffDRPStoredTrain,omegaHaarCompletion_reminimize_zero]

theorem idleCell : leftOver 𝟘 𝟘 𝟘 = 𝟘 ∧ produced 𝟘 𝟘 𝟘 = blank := by
    simp only [leftOver,produced,mix,blank,ffDRPNext,ffDRPEmit,zero_mul,add_zero,
        neg_zero,mul_zero,and_self]

theorem blankOld (xs : List R) :
    labState p 𝟘 𝟘 xs blank [blank] = source p xs := by
    rw [plain,source,plain]
    simp only [body,blank,ffDRPStoredTrain,ffDRPStored,omegaHaarCompletion_scale_zero,
        omegaHaarCompletion_add_zero]

theorem translate (n : Nat) (xs : List R) :
    orbit p (n+1) (source p (𝟘::𝟘::xs)) = orbit p n (source p xs) := by
    rw [orbit,source,law,idleCell.1,idleCell.2,blankOld]

def pulses (x y z : R) : List R := [𝟘,x,y,𝟘,z,𝟘,𝟘,𝟘]
theorem equalStock (a b : R) :
    E p (source p (pulses a 𝟘 b)) = E p (source p (pulses 𝟘 a b)) := by
    rw [pureTrain,pureTrain,ff_drp_train_input_energy_exact,ff_drp_train_input_energy_exact]
    simp only [pulses,ffDRPTrainInputEnergy,zero_mul,zero_add]

theorem live (x y z : R) :
    sample p (orbit p 4 (source p (pulses x y z))) = produced 𝟘 (leftOver x 𝟘 y) z := by
    unfold source pulses
    simp only [orbit,law,idleCell.1]
    rw [labState,observed]

theorem budget (xs : List R) (n : Nat) :
    E p (orbit p n (source p xs)) = ffDRPTrainInputEnergy xs := by
    rw [← omegaHaarCompletion_pair_self,conserved,omegaHaarCompletion_pair_self,
        pureTrain,ff_drp_train_input_energy_exact]

theorem retain (x m y : R) :
    leftOver x m y = y*(-omegaRealTwo) + (x*(-omegaRealTwo) + m*Contact.coeff)*Contact.coeff := rfl

theorem order (t : R) :
    leftOver t 𝟘 𝟘 = leftOver 𝟘 𝟘 t * Contact.coeff ∧
    leftOver 𝟘 𝟘 t = t*(-omegaRealTwo) := by
    simp only [retain,zero_mul,zero_add,add_zero,and_self]

def early := (-(𝟙+𝟙) : QStar)*ffDRPCQ
def late := (-(𝟙+𝟙) : QStar)
def response (t : QStar) :=
    let first := t*ffDRPDQ
    let second := ffDRPCQ+(t*ffDRPCQ)*ffDRPDQ
    let h := eps (K := QStar) TreeN.one
    (h*(second+first),h*(second + -first))

theorem lifted (t : QStar) :
    produced 𝟘 (ofQ t) 𝟙 = (ofQ (response t).1,ofQ (response t).2) := by
    obtain ⟨f,g⟩ := ff_drp_binary_ternary_coeffs site rfl
    unfold produced ffDRPEmit ffDRPNext
    rw [f,g]
    simp only [zero_mul,zero_add,one_mul,mix,half,response,ofQ_add,ofQ_mul,ofQ_neg]
    rfl

def firstCase := source p (pulses 𝟙 𝟘 𝟙)
def secondCase := source p (pulses 𝟘 𝟙 𝟙)
def read (x : H p) := sample p (orbit p 4 x)
theorem outcomes :
    read p (firstCase p) = (ofQ (response early).1,ofQ (response early).2) ∧
    read p (secondCase p) = (ofQ (response late).1,ofQ (response late).2) := by
    rw [read,firstCase,live,read,secondCase,live,(order 𝟙).1,(order 𝟙).2,one_mul,
        ← lifted,← lifted,early,late,ofQ_mul,ofQ_neg,ofQ_add,ofQ_one,Contact.constants.1]
    exact ⟨rfl,rfl⟩

def intensity (x : R) := x*x

def wait : Nat → List R → List R
    | 0, xs => xs
    | n+1, xs => 𝟘 :: 𝟘 :: wait n xs

def fade : Nat → R → R
    | 0, m => m
    | n+1, m => fade n ((m*Contact.coeff)*Contact.coeff)

theorem delayLaw (n : Nat) (m z : R) (v : R × R) (old : List (R × R)) :
    sample p (orbit p (n+2) (labState p 𝟘 m (wait n [z,𝟘,𝟘,𝟘]) v old)) =
    produced 𝟘 (fade n m) z := by
    induction n generalizing m v old with
    | zero =>
        simp only [wait,orbit,law,fade]
        rw [labState,observed]
    | succ n ih =>
        rw [wait,orbit,law,ih,retain,zero_mul,zero_add,zero_add,fade]

theorem history (n : Nat) (x y z : R) :
    sample p (orbit p (n+4) (source p (𝟘::x::y::𝟘::wait n [z,𝟘,𝟘,𝟘]))) =
    produced 𝟘 (fade n (leftOver x 𝟘 y)) z := by
    rw [source,orbit,law,idleCell.1,orbit,law,delayLaw]

theorem contrast (x y : R) :
    intensity (mix x y).1 + -intensity (mix x y).2 = x*y := by
    have e (a b : R) : (a+b)*(a + -b) = a*a + -(b*b) := by
        rw [left_distrib,right_distrib,right_distrib,mul_neg,mul_neg,mul_comm b a,
            add_assoc,← add_assoc (a*b),add_neg_cancel,zero_add]
    rw [intensity,intensity,← e,(recovers x y).1,(recovers x y).2]

theorem funded (v : R × R) (n : TreeN) :
    let w := cnnaMemory_iter p (move p) (TreeN.succ n) (ffDRPBank p site o (bank v))
    E p (omegaHaarCompletion_reminimize p (ffDRPRegisterCut site false) w) =
        intensity v.1*(𝟙+𝟙) ∧
    E p (omegaHaarCompletion_reminimize p (ffDRPRegisterCut site true) w) =
        intensity v.2*(𝟙+𝟙) :=
    ff_drp_forever_fixed_energy p site rfl TreeN.one v.1 v.2 n

open CNNA.Contact
theorem pos : 𝟘 < -coeff ∧ 𝟘 < coupling := by
    rw [constants.1,constants.2,← ofQ_neg,← ofQ_zero]
    exact ⟨TreeR.ofQ_lt_ofQ (by decide +kernel),TreeR.ofQ_lt_ofQ (by decide +kernel)⟩

theorem twoPos : 𝟘 < (omegaRealTwo : R) := by
    have h := TreeR.add_lt_add_right (𝟙 : R) TreeR.zero_lt_one
    rw [zero_add] at h
    exact TreeR.lt_trans TreeR.zero_lt_one h

def raw (t : R) := coeff + (t*coeff)*coupling

theorem signals (t : R) :
    produced 𝟘 t 𝟙 = mix (raw t) (t*coupling) := by
    unfold produced ffDRPEmit ffDRPNext
    rw [zero_mul,zero_add,one_mul,zero_mul,zero_add]
    rfl

theorem lateRaw : raw (-omegaRealTwo) = coeff*(coeff*coeff) := by
    have h := CNNA.Cascade.norm
    have k : coeff*coeff = 𝟙 + -(coupling+coupling) := by
        rw [← h,add_assoc,add_neg_cancel,add_zero]
    rw [raw,k,left_distrib,mul_one,mul_neg,neg_mul,neg_mul,omegaRealTwo,
        right_distrib,one_mul,right_distrib,left_distrib]

theorem earlySign : 𝟘 < -(raw ((-omegaRealTwo)*coeff)) := by
    have h := TreeR.mul_pos twoPos pos.1
    rw [mul_neg,← neg_mul] at h
    have k := TreeR.mul_pos (TreeR.mul_pos h pos.1) pos.2
    rw [mul_neg,neg_mul] at k
    unfold raw
    rw [neg_add]
    have t := TreeR.add_lt_add_right (-coeff) k
    rw [zero_add,add_comm _ (-coeff)] at t
    exact TreeR.lt_trans pos.1 t

theorem reversal :
    let l := read p (firstCase p)
    let r := read p (secondCase p)
    𝟘 < -(intensity l.1 + -intensity l.2) ∧
    𝟘 < intensity r.1 + -intensity r.2 := by
    dsimp only [read,firstCase,secondCase]
    rw [live,live,(order 𝟙).1,(order 𝟙).2,one_mul,signals,signals,contrast,contrast]
    constructor
    · have h := TreeR.mul_pos twoPos pos.1
      rw [mul_neg,← neg_mul] at h
      rw [← neg_mul]
      exact TreeR.mul_pos earlySign (TreeR.mul_pos h pos.2)
    · rw [lateRaw]
      have h := TreeR.mul_pos pos.1 pos.1
      rw [neg_mul_neg] at h
      have g := TreeR.mul_pos (TreeR.mul_pos pos.1 h) (TreeR.mul_pos twoPos pos.2)
      rw [neg_mul,neg_mul] at g
      rw [neg_mul,mul_neg]
      exact g

end CNNA.Relative
