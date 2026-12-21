import Phase3_0247.CR56640a52MemoryTrain

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.TrainLedger
open Energy MemoryTrain

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "R" => TreeR QStar
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "N" => OmegaNode o
local notation "A" => omegaHaarCompletion_add
local notation "Z" => omegaHaarCompletion_zero
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "P" => omegaHaarCompletion_reminimize
local notation "M" => ffDRPStoredTrain

variable (p : N) (g : FFLateralSite)

local notation "T" => M p g (s (s o))
local notation "C" => ffDRPRegisterCut g
local notation "D" => ffDRPRecordCoordinates p g
local notation "F" => ffDRPSourceCoordinate p g
local notation "W" => ffDRPProtectedRounds p g
local notation "U" => ffDRPBank p g o

theorem advance (h : g.arity = o) (f : TreeN) (xs : List (R × R)) (n : TreeN) :
    W f (T xs) n = M p g (s (s (ffDRPProtectedAge n))) xs := by
    induction n with
    | nil => rfl
    | cons c n ih =>
        cases c
        change ffDRPProtectedRound p g f (W f (T xs) n) = _
        rw [ih,ff_drp_protected_train_advance p g h]
        rfl

theorem intervention (h : g.arity = o) (f : TreeN) (xs : List (R × R)) (x : H p) (n : TreeN) :
    W f (A p x (T xs)) n = A p (W f x n) (M p g (s (s (ffDRPProtectedAge n))) xs) := by
    rw [ff_drp_bank_rounds_add,advance p g h]

theorem source_unchanged (h : g.arity = o) (f : TreeN) (xs : List (R × R))
    (x : H p) (n : TreeN) (b : Bool) :
    F (W f (A p x (T xs)) n) b = F (W f x n) b := by
    rw [intervention p g h,ffDRPSourceCoordinate,omegaHaarCompletion_pair_add_right,left_distrib]
    change F (W f x n) b + F (M p g (s (s (ffDRPProtectedAge n))) xs) b = _
    rw [source_dark p g h,add_zero]

theorem retained_sample (h : g.arity = o) (f : TreeN) (x : H p) (n m : TreeN) (b : Bool) :
    D (W f x (s n + m)) b m = F (W f x n) b := by
    induction m with
    | nil =>
        change D (W f x (s n + o)) b o = _
        rw [TreeN.add_zero,ff_drp_protected_rounds_succ,ff_drp_exact_regional_update p g h]
        rfl
    | cons c m ih =>
        cases c
        change D (W f x (s n + s m)) b (s m) = _
        rw [TreeN.add_succ,ff_drp_protected_rounds_succ,ff_drp_exact_regional_update p g h]
        exact ih

theorem fresh_unchanged (h : g.arity = o) (f : TreeN) (xs : List (R × R))
    (x : H p) (n m : TreeN) (b : Bool) :
    D (W f (A p x (T xs)) (s n + m)) b m = D (W f x (s n + m)) b m := by
    rw [retained_sample p g h,retained_sample p g h,source_unchanged p g h]

def ProtectedWrite (f : TreeN) (x : H p) (n : TreeN) (b : Bool) : Prop :=
    ∃ a : R, a ≠ 𝟘 ∧ ∀ m : TreeN, D (P p (C b) (W f x (s n + m))) b m = a

theorem write_iff (h : g.arity = o) (f : TreeN) (x : H p) (n : TreeN) (b : Bool) :
    ProtectedWrite p g f x n b ↔ F (W f x n) b ≠ 𝟘 := by
    constructor
    · rintro ⟨a,ha,hv⟩
      have hh := hv o
      rw [ff_drp_record_coords_regional,retained_sample p g h] at hh
      rwa [hh]
    · intro he
      refine ⟨_,he,fun m => ?_⟩
      rw [ff_drp_record_coords_regional,retained_sample p g h]

theorem no_veto (h : g.arity = o) (f : TreeN) (xs : List (R × R))
    (x : H p) (n : TreeN) (b : Bool) :
    ProtectedWrite p g f (A p x (T xs)) n b ↔ ProtectedWrite p g f x n b := by
    rw [write_iff p g h,write_iff p g h,source_unchanged p g h]

def onlyLane (b : Bool) (a : R × R) : R × R :=
    if b then (𝟘,a.2) else (a.1,𝟘)

theorem project_train (xs : List (R × R)) (j : TreeN) (b : Bool) :
    P p (C b) (M p g j xs) = M p g j (xs.map (onlyLane b)) := by
    induction xs generalizing j with
    | nil => exact omegaHaarCompletion_reminimize_zero p _
    | cons v xs ih =>
        rw [List.map_cons,ffDRPStoredTrain,ffDRPStoredTrain,omegaHaarCompletion_reminimize_add,ih]
        cases b
        · rw [(ff_drp_fixed_register_reads p g _ _ _).1]
          simp only [onlyLane,Bool.false_eq_true,ite_false,ffDRPStored,omegaHaarCompletion_scale_zero,
            omegaHaarCompletion_add_zero]
        · rw [(ff_drp_fixed_register_reads p g _ _ _).2]
          simp only [onlyLane,ite_true,ffDRPStored,omegaHaarCompletion_scale_zero,
            omegaHaarCompletion_zero_add]

theorem cut_commutes (h : g.arity = o) (f : TreeN) (xs : List (R × R)) (n : TreeN) (b : Bool) :
    P p (C b) (W f (T xs) n) = W f (P p (C b) (T xs)) n := by
    rw [advance p g h,project_train,project_train,advance p g h]

theorem old_new_pair (h : g.arity = o) (f : TreeN) (xs : List (R × R))
    (x : H p) (n : TreeN) (b : Bool) :
    B p (P p (C b) (W f x n)) (P p (C b) (W f (T xs) n)) =
      B p (P p (C b) x) (P p (C b) (T xs)) := by
    rw [omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarCompletion_reminimize_idem,
        cut_commutes p g h,ff_drp_bank_rounds_pair p g h,omegaHaarCompletion_reminimize_selfAdjoint,
        omegaHaarCompletion_reminimize_idem]

theorem per_cut (h : g.arity = o) (f : TreeN) (xs : List (R × R))
    (x : H p) (n : TreeN) (b : Bool) (hx : B p (P p (C b) x) (P p (C b) (T xs)) = 𝟘) :
    E p (P p (C b) (W f (A p x (T xs)) n)) =
      E p (P p (C b) (W f x n)) + E p (P p (C b) (T xs)) := by
    have orth := (old_new_pair p g h f xs x n b).trans hx
    have rev := (omegaHaarCompletion_pair_comm p _ _).trans orth
    rw [ff_drp_bank_rounds_add,omegaHaarCompletion_reminimize_add,← omegaHaarCompletion_pair_self,
        omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_add_right,orth,rev,add_zero,zero_add,omegaHaarCompletion_pair_self,
        omegaHaarCompletion_pair_self,cut_commutes p g h,ff_drp_protected_rounds_energy p g h]

def price (v : R × R) (b : Bool) : R :=
    channel v b * channel v b * (𝟙 + 𝟙)

theorem bank_increment (h : g.arity = o) (f : TreeN) (xs : List (R × R))
    (a d : R) (n : TreeN) (b : Bool) :
    E p (P p (C b) (W f (A p (U [a+d,a + -d]) (T xs)) (s n))) =
        price (a,d) b + E p (P p (C b) (T xs)) := by
    rw [per_cut p g h]
    · have he := ff_drp_forever_fixed_energy p g h f a d n
      cases b
      · exact congrArg (fun y => y + E p (P p (C false) (T xs))) he.1
      · exact congrArg (fun y => y + E p (P p (C true) (T xs))) he.2
    · rw [EventOrder.bank_dark p g h,omegaHaarCompletion_pair_zero_left]

def ledger (b : Bool) : List (R × R) → R
    | [] => 𝟘
    | v :: xs => price v b + ledger b xs

theorem ledger_exact (h : g.arity = o) (xs : List (R × R)) (b : Bool) :
    E p (P p (C b) (T xs)) = ledger b xs := by
    induction xs with
    | nil =>
        rw [ffDRPStoredTrain,omegaHaarCompletion_reminimize_zero,← omegaHaarCompletion_pair_self,
            omegaHaarCompletion_pair_zero_left]
        rfl
    | cons v xs ih =>
        obtain ⟨a,d⟩ := v
        have h₀ := bank_increment p g h o xs a d o b
        change E p (P p (C b) (ffDRPProtectedRound p g o (A p (U [a+d,a + -d]) (T xs)))) = _ at h₀
        rw [ff_drp_protected_train_write p g h,ih] at h₀
        exact h₀

theorem supported (xs : List (R × R)) (j : TreeN) :
    ffDRPBankProject p g (M p g j xs) = M p g j xs := by
    induction xs generalizing j with
    | nil =>
        rw [ffDRPStoredTrain,ffDRPBankProject,omegaHaarCompletion_reminimize_zero,
            omegaHaarCompletion_reminimize_zero,omegaHaarCompletion_zero_add]
    | cons v xs ih =>
        rw [ffDRPStoredTrain,ff_drp_bank_project_add,ff_drp_bank_project_stored,ih]

theorem total_ledger (h : g.arity = o) (xs : List (R × R)) :
    E p (T xs) = ledger false xs + ledger true xs := by
    have he := ff_drp_bank_project_energy p g (T xs)
    rwa [supported,ledger_exact p g h,ledger_exact p g h] at he

theorem total_capture (h : g.arity = o) (f : TreeN) (xs : List (R × R)) (a d : R) (n : TreeN) :
    let x := A p (U [a+d,a + -d]) (T xs)
    E p (W f x (s n)) = E p x ∧ E p x =
        (price (a,d) false + ledger false xs) + (price (a,d) true + ledger true xs) := by
    refine ⟨ff_drp_protected_rounds_energy p g h f _ _,?_⟩
    have he := ff_drp_protected_rounds_energy p g h f (A p (U [a+d,a + -d]) (T xs)) (s o)
    rw [ff_drp_protected_rounds_succ] at he
    change E p (ffDRPProtectedRound p g f (A p (U [a+d,a + -d]) (T xs))) = _ at he
    rw [ff_drp_protected_train_write p g h,total_ledger p g h] at he
    exact he.symm

theorem distance (h : g.arity = o) (f n : TreeN) (x y : H p) :
    r73HaarSqDist p (W f x n) (W f y n) = r73HaarSqDist p x y := by
    unfold r73HaarSqDist
    simp only [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_difference_left,
        omegaHaarCompletion_pair_difference_right,ff_drp_bank_rounds_pair p g h]

theorem strong_transport (h : g.arity = o) (f n : TreeN) (v : TreeN → H p) (r : H p)
    (hr : OmegaHaarCompletionConverges p v r) :
    OmegaHaarCompletionConverges p (fun k => W f (v k) n) (W f r n) := by
    apply (r73_haarConverges_iff_sqDist p _ _).mpr
    intro k
    obtain ⟨j,hj⟩ := (r73_haarConverges_iff_sqDist p _ _).mp hr k
    refine ⟨j,fun i hi => ?_⟩
    rw [distance p g h]
    exact hj i hi

def ClosedStore (r : H p) : Prop :=
    ∃ xs : TreeN → List (R × R), OmegaHaarCompletionConverges p (fun k => T (xs k)) r

theorem closed_source (h : g.arity = o) (f : TreeN) (r : H p) (hr : ClosedStore p g r)
    (n : TreeN) (b : Bool) : F (W f r n) b = 𝟘 := by
    obtain ⟨xs,hxs⟩ := hr
    let u := omegaHaarCompletion_scale p (ofQ (eps (K := QStar) TreeN.one)) (ffDRPPacket p g o b)
    have h₀ (x : H p) : B p u x = F x b := omegaHaarCompletion_pair_scale_left p _ _ _
    rw [← h₀]
    apply p3f_pair_zero_of_strong_limit p _ _ u (strong_transport p g h f n _ _ hxs)
    intro k
    rw [h₀,advance p g h,source_dark p g h]

theorem closed_no_veto (h : g.arity = o) (f : TreeN) (r : H p) (hr : ClosedStore p g r)
    (x : H p) (n : TreeN) (b : Bool) :
    ProtectedWrite p g f (A p x r) n b ↔ ProtectedWrite p g f x n b := by
    rw [write_iff p g h,write_iff p g h,ff_drp_bank_rounds_add,ffDRPSourceCoordinate,
        omegaHaarCompletion_pair_add_right,left_distrib]
    change (F (W f x n) b + F (W f r n) b ≠ 𝟘) ↔ _
    rw [closed_source p g h f r hr,add_zero]

theorem source_bound (x : H p) (b : Bool) :
    F x b * F x b + F x b * F x b ≤ E p x := by
    let c : R := ofQ (eps (K := QStar) TreeN.one)
    let u := omegaHaarCompletion_scale p c (ffDRPPacket p g o b)
    have he (y : H p) : B p u y = F y b := omegaHaarCompletion_pair_scale_left p _ _ _
    have hc : c * (𝟙 + 𝟙) = 𝟙 := by
        change c * (ofQ (𝟙 : QStar) + ofQ (𝟙 : QStar)) = ofQ (𝟙 : QStar)
        dsimp only [c]
        rw [← ofQ_add,← ofQ_mul]
        exact congrArg ofQ (of_decide_eq_true (inst := decEqK _ _) rfl)
    have hu : B p u u = c := by
        dsimp only [u]
        rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
           ff_drp_packet_gram,ite_eq_left rfl,hc,mul_one]
    have hh := r61C_haarPair_cauchySchwarz p u x
    rw [hu,he,omegaHaarCompletion_pair_self] at hh
    have ha := TreeR.add_le_add hh hh
    have hd : c+c = 𝟙 := by rwa [left_distrib,mul_one] at hc
    rwa [← right_distrib c c (E p x),hd,one_mul] at ha

theorem residual_bound (h : g.arity = o) (f : TreeN) (x r z : H p) (hz : ClosedStore p g z)
    (n : TreeN) (b : Bool) :
    let a := F (W f (A p x r) n) b + -F (W f x n) b
    a*a + a*a ≤ r73HaarSqDist p r z := by
    have hs : F (W f (A p x r) n) b + -F (W f x n) b = F (W f r n) b := by
        rw [ff_drp_bank_rounds_add,ffDRPSourceCoordinate,omegaHaarCompletion_pair_add_right,left_distrib]
        change (F (W f x n) b + F (W f r n) b) + -F (W f x n) b = _
        rw [add_comm (F (W f x n) b),add_assoc,add_neg_cancel,add_zero]
    have ht : F (omegaHaarCompletion_difference p (W f r n) (W f z n)) b = F (W f r n) b := by
        rw [ffDRPSourceCoordinate,omegaHaarCompletion_pair_difference_right,left_distrib,mul_neg]
        change F (W f r n) b + -F (W f z n) b = _
        rw [closed_source p g h f z hz,neg_zero,add_zero]
    dsimp only
    rw [hs,← ht,← distance p g h f n]
    exact source_bound p g _ b

theorem veto_cost (h : g.arity = o) (f : TreeN) (x r z : H p) (hz : ClosedStore p g z)
    (n : TreeN) (b : Bool) (hc : F (W f (A p x r) n) b = 𝟘) :
    let a := F (W f x n) b
    a*a+a*a ≤ r73HaarSqDist p r z := by
    have hh := residual_bound p g h f x r z hz n b
    dsimp only at hh
    rwa [hc,zero_add,neg_mul,mul_neg,neg_neg] at hh

theorem protected_below_cost (h : g.arity = o) (f : TreeN) (x r z : H p) (hz : ClosedStore p g z)
    (n : TreeN) (b : Bool)
    (hc : let a := F (W f x n) b
          r73HaarSqDist p r z < a*a+a*a) :
    ProtectedWrite p g f (A p x r) n b := by
    apply (write_iff p g h _ _ _ _).mpr
    intro he
    exact TreeR.lt_irrefl _ (TreeR.lt_of_le_of_lt (veto_cost p g h f x r z hz n b he) hc)

theorem cut_limit (v : TreeN → H p) (r : H p) (b : Bool) (hr : OmegaHaarCompletionConverges p v r) :
    OmegaHaarCompletionConverges p (fun k => P p (C b) (v k)) (P p (C b) r) := by
    apply (r73_haarConverges_iff_sqDist p _ _).mpr
    intro k
    obtain ⟨j,hj⟩ := (r73_haarConverges_iff_sqDist p _ _).mp hr k
    refine ⟨j,fun i hi => ?_⟩
    rw [r73HaarSqDist,← omegaHaarCompletion_reminimize_difference]
    exact TreeR.le_trans (omegaHaarCompletion_reminimize_energy_le p _ _) (hj i hi)

theorem closed_commutes (h : g.arity = o) (f : TreeN) (r : H p) (hr : ClosedStore p g r)
    (n : TreeN) (b : Bool) : P p (C b) (W f r n) = W f (P p (C b) r) n := by
    obtain ⟨xs,hxs⟩ := hr
    have hu := cut_limit p g _ _ b (strong_transport p g h f n _ _ hxs)
    have hv := strong_transport p g h f n _ _ (cut_limit p g _ _ b hxs)
    have he : (fun k => P p (C b) (W f (T (xs k)) n)) =
              (fun k => W f (P p (C b) (T (xs k))) n) :=
        funext (fun k => cut_commutes p g h f (xs k) n b)
    rw [he] at hu
    exact omegaHaarCompletion_limit_unique p _ _ _ hu hv

theorem closed_cut_ledger (h : g.arity = o) (f : TreeN) (r : H p) (hr : ClosedStore p g r)
    (x : H p) (n : TreeN) (b : Bool) (hx : B p (P p (C b) x) (P p (C b) r) = 𝟘) :
    E p (P p (C b) (W f (A p x r) n)) =
      E p (P p (C b) (W f x n)) + E p (P p (C b) r) := by
    have orth : B p (P p (C b) (W f x n)) (P p (C b) (W f r n)) = 𝟘 := by
        rw [omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarCompletion_reminimize_idem,
            closed_commutes p g h f r hr,ff_drp_bank_rounds_pair p g h]
        rwa [omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarCompletion_reminimize_idem] at hx
    have rev := (omegaHaarCompletion_pair_comm p _ _).trans orth
    rw [ff_drp_bank_rounds_add,omegaHaarCompletion_reminimize_add,← omegaHaarCompletion_pair_self,
        omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_add_right,orth,rev,add_zero,zero_add,omegaHaarCompletion_pair_self,
        omegaHaarCompletion_pair_self,closed_commutes p g h f r hr,ff_drp_protected_rounds_energy p g h]

end LocalStar.Rootless.TrainLedger
