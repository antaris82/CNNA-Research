import Phase3_0247.CR56640a52MemoryTrain
import Phase3_0247.CR56640a52PacketAge
import Phase3_0247.CR56640a52JointWriter

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.ContrastBank
open Energy PacketAge

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "R" => TreeR QStar
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "A" => omegaHaarCompletion_add
local notation "P" => omegaHaarCompletion_reminimize
local notation "S" => omegaHaarCompletion_scale
local notation "B" => omegaHaarCompletion_pair
local notation "Z" => omegaHaarCompletion_zero
local notation "E" => omegaHaarCompletion_energy
local notation "C" => ffDRPRegisterCut
local notation "M" => ffDRPRegisterMode
local notation "X" => ffDRPRegisterContrast
local notation "Y" => ffDRPRegisterPacket
local notation "D" => ffDRPRecordCoordinates
local notation "W" => ffDRPProtectedRound
local notation "U" => ffDRPProtectedRounds
local notation "ch" => MemoryTrain.channel

abbrev Row := (R × R) × (R × R)

def charge (b : Bool) (v : Row) : R :=
    let a := ch v.1 b
    let d := ch v.2 b
    (a*a+d*d)*(𝟙+𝟙)

def total (b : Bool) : List Row → R
    | [] => 𝟘
    | v :: vs => charge b v + total b vs

variable (p : N) (g : FFLateralSite)

def row (j : TreeN) (v : Row) : H p :=
    A p (ffDRPStored p g v.1.1 v.1.2 (slot j))
        (A p (S p v.2.1 (X p g false (slot j))) (S p v.2.2 (X p g true (slot j))))

def train (j : TreeN) : List Row → H p
    | [] => Z p
    | v :: vs => A p (row p g j v) (train (s j) vs)

def lane (j : TreeN) (v : Row) (b : Bool) : H p :=
    A p (S p (ch v.1 b) (Y p g b (slot j))) (S p (ch v.2 b) (X p g b (slot j)))

theorem coordinate (x : H p) (b : Bool) (k : TreeN) :
    D p g x b k =
      ofQ (eps (K := QStar) TreeN.one) * B p (Y p g b (slot k)) x := by
    unfold ffDRPRecordCoordinates slot
    congr 6
    induction k with
    | nil => rfl
    | cons c k ih => exact congrArg (fun m => s (s m)) ih

theorem transverse (b : Bool) (i j : TreeN) :
    B p (Y p g b (slot i)) (X p g b (slot j)) = 𝟘 := by
    have gram : ffCycleGram p (M p g b) :=
        ff_buffer_arm_gram p (ffDRPRegisterLane g b).node (ffDRPRegisterLane g b).arity
            (ffDRPRegisterLane g b).out
    simp only [ffDRPRegisterPacket,ffDRPRegisterContrast,omegaHaarCompletion_pair_add_left,
        omegaHaarCompletion_pair_difference_right,gram.2 _ _ (slot_not_tail i j),
        gram.2 _ _ (Ne.symm (slot_not_tail j i)),add_zero,zero_add]
    by_cases h : i = j
    · rw [h,gram.1,gram.1,add_neg_cancel]
    · have h' : slot i ≠ slot j := fun e => h (slot_injective e)
      rw [gram.2 _ _ h',gram.2 _ _ (fun e => h' (TreeN.succ_injective e)),neg_zero,add_zero]

theorem contrast_orth (b : Bool) {i j : TreeN} (h : i ≠ j) :
    B p (X p g b (slot i)) (X p g b (slot j)) = 𝟘 := by
    have gram : ffCycleGram p (M p g b) :=
        ff_buffer_arm_gram p (ffDRPRegisterLane g b).node (ffDRPRegisterLane g b).arity
            (ffDRPRegisterLane g b).out
    have h' : slot i ≠ slot j := fun e => h (slot_injective e)
    simp only [ffDRPRegisterContrast,omegaHaarCompletion_pair_difference_left,
        omegaHaarCompletion_pair_difference_right,gram.2 _ _ (slot_not_tail i j),
        gram.2 _ _ (Ne.symm (slot_not_tail j i)),gram.2 _ _ h',
        gram.2 _ _ (fun e => h' (TreeN.succ_injective e)),neg_zero,add_zero]

theorem contrast_dark (b d : Bool) (i j : TreeN) : D p g (X p g b (slot j)) d i = 𝟘 := by
    rw [← ff_drp_record_coords_regional,ff_drp_register_contrast_cut,coordinate]
    by_cases e : d = b
    · rw [ite_eq_left e,e,transverse,mul_zero]
    · rw [ite_eq_right e,omegaHaarCompletion_pair_zero_right,mul_zero]

theorem contrast_shift (h : g.arity = o) (f : TreeN) (b : Bool) (j : TreeN) :
    W p g f (X p g b (slot j)) = X p g b (slot (s j)) :=
    ff_drp_register_contrast_retains p g h f b _ (Or.inr (TreeN.PathLT.succ_lt _ _ (TreeN.zero_lt_succ _)))

theorem contrast_iterate (h : g.arity = o) (f : TreeN) (b : Bool) (j n : TreeN) :
    U p g f (X p g b (slot j)) n = X p g b (slot (j+n)) := by
    induction n with
    | nil =>
        change X p g b (slot j) = X p g b (slot (j+o))
        rw [TreeN.add_zero]
    | cons c n ih =>
        cases c
        change W p g f (U p g f _ n) = X p g b (slot (j+s n))
        rw [ih,contrast_shift p g h,TreeN.add_succ]

theorem contrast_retained (h : g.arity = o) (f : TreeN) (b : Bool) (j n : TreeN) :
    let x := U p g f (X p g b (slot j)) n
    E p x = 𝟙+𝟙 ∧ P p (C g b) x = x ∧ P p (C g (!b)) x = Z p ∧ ∀ d i, D p g x d i = 𝟘 := by
    dsimp only
    rw [contrast_iterate p g h,← omegaHaarCompletion_pair_self,ff_drp_register_contrast_norm,
        ff_drp_register_contrast_cut,ite_eq_left rfl,ff_drp_register_contrast_cut,
        ite_eq_right (show (!b) ≠ b by cases b <;> decide)]
    exact ⟨rfl,rfl,rfl,fun d i => contrast_dark p g b d i _⟩

theorem row_cut (j : TreeN) (v : Row) (b : Bool) :
    P p (C g b) (row p g j v) = lane p g j v b := by
    rw [row,omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_add,
        omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_reminimize_scale,
        ff_drp_register_contrast_cut,ff_drp_register_contrast_cut]
    cases b
    · rw [(ff_drp_fixed_register_reads p g _ _ _).1,ite_eq_left rfl,
          ite_eq_right (by decide),omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_add_zero]
      rfl
    · rw [(ff_drp_fixed_register_reads p g _ _ _).2,ite_eq_right (by decide),
          ite_eq_left rfl,omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_zero_add]
      rfl

theorem lane_norm (j : TreeN) (v : Row) (b : Bool) :
    B p (lane p g j v b) (lane p g j v b) = charge b v := by
    have e : B p (X p g b (slot j)) (Y p g b (slot j)) = 𝟘 := by
        rw [omegaHaarCompletion_pair_comm,transverse]
    simp only [lane,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
        packet_gram,ite_true,transverse,e,ff_drp_register_contrast_norm,mul_zero,add_zero,zero_add]
    unfold charge
    rw [right_distrib,mul_assoc,mul_assoc (ch v.2 b)]

theorem lane_orth {i j : TreeN} (h : i ≠ j) (v w : Row) (b : Bool) :
    B p (lane p g i v b) (lane p g j w b) = 𝟘 := by
    have e : B p (X p g b (slot i)) (Y p g b (slot j)) = 𝟘 := by
        rw [omegaHaarCompletion_pair_comm,transverse]
    simp only [lane,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
        packet_gram,ite_eq_right h,transverse,e,contrast_orth p g b h,mul_zero,add_zero]

theorem lane_older {i j : TreeN} (h : TreeN.PathLT i j) (v : Row) (xs : List Row) (b : Bool) :
    B p (lane p g i v b) (P p (C g b) (train p g j xs)) = 𝟘 := by
    induction xs generalizing j with
    | nil =>
        rw [train,omegaHaarCompletion_reminimize_zero,omegaHaarCompletion_pair_zero_right]
    | cons w xs ih =>
        rw [train,omegaHaarCompletion_reminimize_add,row_cut,omegaHaarCompletion_pair_add_right,
            lane_orth p g (TreeN.ne_of_lt h),ih (TreeN.lt_trans h (TreeN.lt_succ_self _)),add_zero]

theorem cut_energy (j : TreeN) (xs : List Row) (b : Bool) :
    E p (P p (C g b) (train p g j xs)) = total b xs := by
    induction xs generalizing j with
    | nil =>
        rw [train,omegaHaarCompletion_reminimize_zero,← omegaHaarCompletion_pair_self,
            omegaHaarCompletion_pair_zero_right,total]
    | cons v xs ih =>
        have e := lane_older p g (TreeN.lt_succ_self j) v xs b
        rw [train,omegaHaarCompletion_reminimize_add,row_cut,← omegaHaarCompletion_pair_self,
            omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
            omegaHaarCompletion_pair_add_right,e,lane_norm,omegaHaarCompletion_pair_comm p _ (lane p g j v b),
            e,add_zero,zero_add,omegaHaarCompletion_pair_self,ih,total]

theorem row_silent (h : g.arity = o) (f j : TreeN) (v : Row) :
    W p g f (row p g j v) = row p g (s j) v := by
    have hs : JointWriter.Preserves p (W p g f) := ff_drp_protected_round_isometry p g h f
    rw [row,row,ff_drp_protected_round_add,ff_drp_protected_round_add,
        JointWriter.forced_scale p hs,JointWriter.forced_scale p hs,
        contrast_shift p g h,contrast_shift p g h]
    exact congrArg (fun z => A p z _) (ff_drp_protected_retains p g h f v.1.1 v.1.2 (ffDRPProtectedAge j))

theorem silent (h : g.arity = o) (f j : TreeN) (xs : List Row) :
    W p g f (train p g j xs) = train p g (s j) xs := by
    induction xs generalizing j with
    | nil =>
        rw [train,train]
        have e := ff_drp_protected_train_advance p g h f o []
        exact e
    | cons v xs ih =>
        rw [train,ff_drp_protected_round_add,row_silent p g h,ih]
        rfl

theorem row_read (j : TreeN) (v : Row) (b : Bool) (i : TreeN) :
    D p g (row p g j v) b i = D p g (ffDRPStored p g v.1.1 v.1.2 (slot j)) b i := by
    have e (d : Bool) : B p (Y p g b (slot i)) (X p g d (slot j)) = 𝟘 := by
        rw [← PacketAge.packet_at_slot p g b i,omegaHaarCompletion_reminimize_selfAdjoint,
            ff_drp_register_contrast_cut]
        by_cases hb : b = d
        · rw [ite_eq_left hb,hb,transverse]
        · rw [ite_eq_right hb,omegaHaarCompletion_pair_zero_right]
    rw [coordinate,coordinate,row,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_scale_right,e,e,mul_zero,mul_zero,add_zero,add_zero]

theorem train_read (j : TreeN) (xs : List Row) (b : Bool) (i : TreeN) :
    D p g (train p g j xs) b i =
    D p g (ffDRPStoredTrain p g (slot j) (xs.map Prod.fst)) b i := by
    have ha (x y : H p) : D p g (A p x y) b i = D p g x b i + D p g y b i := by
        rw [coordinate,coordinate,coordinate,omegaHaarCompletion_pair_add_right,left_distrib]
    induction xs generalizing j with
    | nil => rfl
    | cons v xs ih =>
        rw [train,List.map_cons,ffDRPStoredTrain,ha,ha,row_read,ih]
        rfl

theorem read_all (h : g.arity = o) (xs : List Row) (b : Bool) (i : TreeN) :
    D p g (train p g o xs) b i = MemoryTrain.profile (xs.map Prod.fst) b i := by
    rw [train_read]
    exact MemoryTrain.read_all p g h _ b i

theorem captured (j : TreeN) (xs : List Row) :
    ffDRPBankProject p g (train p g j xs) = train p g j xs := by
    induction xs generalizing j with
    | nil =>
        rw [train,ffDRPBankProject,omegaHaarCompletion_reminimize_zero,
            omegaHaarCompletion_reminimize_zero,omegaHaarCompletion_add_zero]
    | cons v xs ih =>
        rw [train,ff_drp_bank_project_add,ih]
        have hv : ffDRPBankProject p g (row p g j v) = row p g j v := by
            rw [ffDRPBankProject,row_cut,row_cut]
            apply omegaHaarCompletion_pair_ext p
            intro z
            simp only [lane,row,ffDRPStored,omegaHaarCompletion_pair_add_right]
            exact add_add_add_comm _ _ _ _
        rw [hv]

theorem energy (j : TreeN) (xs : List Row) :
    E p (train p g j xs) = total false xs + total true xs := by
    rw [← captured p g j xs,ff_drp_bank_project_energy,cut_energy,cut_energy]

theorem prepend (h : g.arity = o) (f : TreeN) (a d : R) (xs : List Row) :
    W p g f (A p (ffDRPBank p g o [a+d,a + -d]) (train p g o xs)) =
        train p g o (((a,d),(𝟘,𝟘)) :: xs) := by
    rw [ff_drp_protected_round_add,ff_drp_protected_first_write p g h,silent p g h,train,row]
    dsimp only
    rw [omegaHaarCompletion_scale_zero,omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero,
        omegaHaarCompletion_add_zero]
    rfl

theorem iterate (h : g.arity = o) (f j n : TreeN) (xs : List Row) :
    U p g f (train p g j xs) n = train p g (j+n) xs := by
    induction n with
    | nil =>
        change train p g j xs = train p g (j+o) xs
        rw [TreeN.add_zero]
    | cons c n ih =>
        cases c
        change W p g f (U p g f _ n) = train p g (j+s n) xs
        rw [ih,silent p g h,TreeN.add_succ]

theorem incoming_energy (h : g.arity = o) (a d : R) (xs : List Row) :
    E p (A p (ffDRPBank p g o [a+d,a + -d]) (train p g o xs)) =
        (a*a+d*d)*(𝟙+𝟙) + E p (train p g o xs) := by
    have hh := ff_drp_protected_round_isometry p g h o
        (A p (ffDRPBank p g o [a+d,a + -d]) (train p g o xs))
        (A p (ffDRPBank p g o [a+d,a + -d]) (train p g o xs))
    rw [prepend p g h,omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self] at hh
    rw [← hh,energy,energy,total,total]
    change ((a*a+𝟘*𝟘)*(𝟙+𝟙) + total false xs) + ((d*d+𝟘*𝟘)*(𝟙+𝟙) + total true xs) = _
    rw [mul_zero,add_zero,add_zero,add_add_add_comm,right_distrib]

end LocalStar.Rootless.ContrastBank
