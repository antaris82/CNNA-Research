import Phase3_0247.CR56640a52MemoryOrigin
import Phase3_0247.CR56640a52PacketAge

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.LocalVeto
open Energy MemoryTrain MemoryOrigin

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "R" => TreeR QStar
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "N" => OmegaNode o
local notation "A" => omegaHaarCompletion_add
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "Z" => omegaHaarCompletion_zero
local notation "P" => omegaHaarCompletion_reminimize

variable (p : N) (g : FFLateralSite)

local notation "D" => ffDRPRecordCoordinates p g
local notation "C" => ffDRPRegisterCut g
local notation "F" => ffDRPSourceCoordinate p g
local notation "W" => ffDRPProtectedRound p g
local notation "U" => ffDRPProtectedRounds p g
local notation "G" => ffDRPRegisterGenuine p g
local notation "V" => ffDRPRegisterPrecursor p g

def marked (f : TreeN) (b : Bool) (n : TreeN) := U f (G b) (s n)
def foil (f : TreeN) (b : Bool) (n : TreeN) := U f (V b) (s n)

theorem marked_fixed (h : g.arity = o) (f : TreeN) (b : Bool) (n : TreeN) :
    P p (C b) (marked p g f b n) = marked p g f b n := by
    change P p (C b) (cnnaMemory_iter p (W f) (s n) (G b)) = cnnaMemory_iter p (W f) (s n) (G b)
    rw [ff_drp_register_genuine_iterate p g h]
    exact PacketAge.packet_at_slot p g b n

theorem foil_fixed (h : g.arity = o) (f : TreeN) (b : Bool) (n : TreeN) :
    P p (C b) (foil p g f b n) = foil p g f b n := by
    change P p (C b) (cnnaMemory_iter p (W f) (s n) (V b)) = cnnaMemory_iter p (W f) (s n) (V b)
    rw [ff_drp_register_precursor_iterate p g h,ff_drp_register_contrast_cut,ite_eq_left rfl]

theorem source_zero (h : g.arity = o) {x : H p} {b : Bool} (hx : P p (C b) x = x) (c : Bool) :
    F x c = 𝟘 := by
    rw [ffDRPSourceCoordinate,← hx,← omegaHaarCompletion_reminimize_selfAdjoint,
        EventOrder.packet_dark p g h,omegaHaarCompletion_pair_zero_left,mul_zero]

theorem cut_empty {x : H p} (b : Bool) (hx : P p (C b) x = Z p) (j : TreeN) :
    D x b j = 𝟘 := by
    rw [← ff_drp_record_coords_regional p g,hx,ffDRPRecordCoordinates,
        omegaHaarCompletion_pair_zero_right,mul_zero]

theorem precursor_empty (h : g.arity = o) (b c : Bool) : F (V b) c = 𝟘 := by
    have hu : P p (ffPhaseOutput g) (ffDRPPacket p g o c) = ffDRPPacket p g o c := by
        unfold ffDRPPacket
        rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale]
        have hm (j : TreeN) : P p (ffPhaseOutput g) (ffLateralOut p g j) = ffLateralOut p g j :=
            ff_buffer_read_same p g.node g.arity g.out j
        rw [hm,hm]
    rw [ffDRPSourceCoordinate,← hu,omegaHaarCompletion_reminimize_selfAdjoint,
        (ff_drp_register_precursor_dark p g h o c b).2.1,omegaHaarCompletion_pair_zero_right,mul_zero]

theorem foil_empty (h : g.arity = o) (f : TreeN) (b c : Bool) (n j : TreeN) :
    D (foil p g f b n) c j = 𝟘 := by
    induction n generalizing j with
    | nil =>
        change D (W f (V b)) c j = 𝟘
        rw [ff_drp_exact_regional_update p g h]
        cases j with
        | nil => exact precursor_empty p g h b c
        | cons d k => exact cut_empty p g c (ff_drp_register_precursor_dark p g h f c b).1 k
    | cons d n ih =>
        cases d
        change D (W f (foil p g f b n)) c j = 𝟘
        rw [ff_drp_exact_regional_update p g h]
        cases j with
        | nil => exact source_zero p g h (foil_fixed p g h f b n) c
        | cons _ k => exact ih k

theorem marked_recent (h : g.arity = o) (f : TreeN) (b c : Bool) {n j : TreeN}
    (hj : TreeN.PathLT j n) : D (marked p g f b n) c j = 𝟘 := by
    induction hj with
    | zero_lt d n =>
        cases d
        change D (W f (marked p g f b n)) c o = 𝟘
        rw [ff_drp_exact_regional_update p g h]
        exact source_zero p g h (marked_fixed p g h f b n) c
    | @succ_lt j n d e _ ih =>
        cases d
        cases e
        change D (W f (marked p g f b n)) c (s j) = 𝟘
        rw [ff_drp_exact_regional_update p g h]
        exact ih

theorem fresh (b c : Bool) : F (G b) c = channel (pulse b) c := by
    cases b
    · exact MemoryTrain.incoming p g 𝟙 𝟘 c
    · exact MemoryTrain.incoming p g 𝟘 𝟙 c

theorem oldest_mark (h : g.arity = o) (f : TreeN) (b : Bool) (n : TreeN) :
    FirstLabel p g (marked p g f b n) n b := by
    have hs : Single (channel (pulse b)) b := by
        cases b <;> exact ⟨Ne.symm TreeR.zero_ne_one,rfl⟩
    refine ⟨channel (pulse b),?_,hs⟩
    induction n with
    | nil =>
        change Origin p g Lit (W f (G b)) o _
        apply (exact_birth p g h Lit f _ _).mpr
        refine ⟨funext (fresh p g b),?_,fun j he => he ⟨?_,?_⟩⟩
        · intro e
          cases b
          · exact TreeR.zero_ne_one e.1.symm
          · exact TreeR.zero_ne_one e.2.symm
        · exact cut_empty p g false (ff_drp_register_genuine_dark p g h false b) j
        · exact cut_empty p g true (ff_drp_register_genuine_dark p g h true b) j
    | cons c n ih =>
        cases c
        exact (advance_iff p g h Lit f _ n _).mpr ih

def Window (K : TreeN) (x y : H p) : Prop :=
    (∀ c, F x c = F y c) ∧ (∀ c j, TreeN.PathLE j K → D x c j = D y c j)

def Budget (x y : H p) : Prop :=
    E p x = E p y ∧ ∀ c, E p (P p (C c) x) = E p (P p (C c) y)

theorem window_add {K : TreeN} {x y : H p} (hw : Window p g K x y) (z : H p) :
    Window p g K (A p z x) (A p z y) := by
    constructor
    · intro c
      simp only [ffDRPSourceCoordinate,omegaHaarCompletion_pair_add_right,left_distrib]
      exact congrArg (fun u => F z c + u) (hw.1 c)
    · intro c j hj
      simp only [ffDRPRecordCoordinates,omegaHaarCompletion_pair_add_right,left_distrib]
      exact congrArg (fun u => D z c j + u) (hw.2 c j hj)

theorem masked (h : g.arity = o) (f : TreeN) (b : Bool) {K n : TreeN}
    (hn : TreeN.PathLT K n) (z : H p) :
    Window p g K z (A p z (marked p g f b n)) := by
    have hu : Window p g K (Z p) (marked p g f b n) := by
        constructor
        · intro c
          rw [source_zero p g h (marked_fixed p g h f b n),ffDRPSourceCoordinate,
              omegaHaarCompletion_pair_zero_right,mul_zero]
        · intro c j hj
          rw [marked_recent p g h f b c (TreeN.lt_of_le_of_lt hj hn),ffDRPRecordCoordinates,
              omegaHaarCompletion_pair_zero_right,mul_zero]
    have ht := window_add p g hu z
    rwa [omegaHaarCompletion_add_zero] at ht

theorem neutral_energy (h : g.arity = o) (f : TreeN) (b : Bool) (n : TreeN) :
    E p (marked p g f b n) = 𝟙+𝟙 ∧ E p (foil p g f b n) = 𝟙+𝟙 := by
    have eh : E p (foil p g f b n) = 𝟙+𝟙 := by
        change E p (cnnaMemory_iter p (W f) (s n) (V b)) = _
        rw [ff_drp_register_precursor_iterate p g h,← omegaHaarCompletion_pair_self,
            ff_drp_register_contrast_norm]
    have eq : E p (P p (C b) (marked p g f b n)) = E p (P p (C b) (foil p g f b n)) :=
        (ff_drp_register_same_energy_different_lag p g h f b b n).1
    rw [marked_fixed p g h,foil_fixed p g h] at eq
    exact ⟨eq.trans eh,eh⟩

theorem passive_add (h : g.arity = o) (b c : Bool) {x : H p} (hx : P p (C b) x = x) :
    E p (A p (G c) x) = E p (G c) + E p x := by
    have ho : B p (G c) x = 𝟘 := by
        rw [← hx,← omegaHaarCompletion_reminimize_selfAdjoint,ff_drp_register_genuine_dark p g h,
            omegaHaarCompletion_pair_zero_left]
    have ho' : B p x (G c) = 𝟘 := by rw [omegaHaarCompletion_pair_comm,ho]
    rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_add_left,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,ho,ho',zero_add,
        add_zero,omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self]

theorem same_budget (h : g.arity = o) (f : TreeN) (b c : Bool) (m n : TreeN) :
    Budget p g (A p (G c) (foil p g f b m)) (A p (G c) (marked p g f b n)) := by
    constructor
    · rw [passive_add p g h b c (foil_fixed p g h f b m),
          passive_add p g h b c (marked_fixed p g h f b n),
          (neutral_energy p g h f b m).2,(neutral_energy p g h f b n).1]
    · intro d
      have energy (k : TreeN) : E p (P p (C d) (foil p g f b k)) = if d = b then 𝟙+𝟙 else 𝟘 :=
          ff_drp_register_precursor_energy_history p g h f d b k
      have eq : E p (P p (C d) (marked p g f b n)) = E p (P p (C d) (foil p g f b n)) :=
          (ff_drp_register_same_energy_different_lag p g h f d b n).1
      rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_add,
          ff_drp_register_genuine_dark p g h,omegaHaarCompletion_zero_add,
          omegaHaarCompletion_zero_add,eq,energy,energy]

theorem equal_view (h : g.arity = o) (f : TreeN) (b : Bool) (m : TreeN) {K n : TreeN}
    (hn : TreeN.PathLT K n) (z : H p) :
    Window p g K (A p z (foil p g f b m)) (A p z (marked p g f b n)) := by
    apply window_add p g
    constructor
    · intro c
      rw [source_zero p g h (foil_fixed p g h f b m),source_zero p g h (marked_fixed p g h f b n)]
    · intro c j hj
      rw [foil_empty p g h,marked_recent p g h f b c (TreeN.lt_of_le_of_lt hj hn)]

theorem lag_witness (h : g.arity = o) (f : TreeN) (b c : Bool) (m n : TreeN) :
    ffDRPRegisterLag p g f b (A p (G c) (foil p g f b m)) = -𝟙 ∧
    ffDRPRegisterLag p g f b (A p (G c) (marked p g f b n)) = 𝟙 := by
    have he : ffDRPRegisterLag p g f b (foil p g f b m) = -𝟙 :=
        (ff_drp_register_same_energy_different_lag p g h f b b m).2.2
    have hd : ffDRPRegisterLag p g f b (marked p g f b n) = 𝟙 :=
        (ff_drp_register_same_energy_different_lag p g h f b b n).2.1
    unfold ffDRPRegisterLag
    rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_add,
        ff_drp_register_genuine_dark p g h,omegaHaarCompletion_zero_add,omegaHaarCompletion_zero_add]
    exact ⟨he,hd⟩

theorem add_contact (h : g.arity = o) (x : H p) (b c : Bool) (j : TreeN) :
    D (A p (G c) x) b j = D x b j := by
    rw [← ff_drp_record_coords_regional p g,omegaHaarCompletion_reminimize_add,
        ff_drp_register_genuine_dark p g h,omegaHaarCompletion_zero_add,ff_drp_record_coords_regional]

theorem contact_first (h : g.arity = o) (f : TreeN) (b c : Bool) (n : TreeN) :
    FirstLabel p g (A p (G c) (marked p g f b n)) n b := by
    obtain ⟨v,hu,hv⟩ := oldest_mark p g h f b n
    have eq (j : TreeN) : row p g (A p (G c) (marked p g f b n)) j =
        row p g (marked p g f b n) j := funext (fun d => add_contact p g h _ d c j)
    exact ⟨v,⟨(eq n).trans hu.1,hu.2.1,fun k hk he => hu.2.2 k hk ((eq k) ▸ he)⟩,hv⟩

theorem contact_untouched (h : g.arity = o) (f : TreeN) (b c : Bool) (n : TreeN) :
    (∀ d j, D (A p (G c) (foil p g f b n)) d j = 𝟘) ∧
    F (A p (G c) (foil p g f b n)) = channel (pulse c) ∧
    F (A p (G c) (marked p g f b n)) = channel (pulse c) := by
    have eq (x : H p) (hx : P p (C b) x = x) : F (A p (G c) x) = channel (pulse c) := by
        funext d
        rw [ffDRPSourceCoordinate,omegaHaarCompletion_pair_add_right,left_distrib]
        change F (G c) d + F x d = _
        rw [source_zero p g h hx,add_zero,fresh]
    refine ⟨fun d j => ?_,eq _ (foil_fixed p g h f b n),eq _ (marked_fixed p g h f b n)⟩
    rw [add_contact p g h,foil_empty p g h]

def LocalAt (accept : H p → Prop) (x : H p) : Prop :=
    ∃ K, ∀ y, Window p g K x y → accept y

def BudgetLocalAt (accept : H p → Prop) (x : H p) : Prop :=
    ∃ K, ∀ y, Window p g K x y → Budget p g x y → accept y

def Refuses (accept : H p → Prop) (b : Bool) : Prop :=
    ∀ x n, FirstLabel p g x n b → ¬ accept x

theorem delayed_acceptance (h : g.arity = o) (f : TreeN) (b c : Bool) (accept : H p → Prop)
    (ready : LocalAt p g accept (G c)) :
    ∃ K, ∀ n, TreeN.PathLT K n →
        let x := A p (G c) (marked p g f b n)
        FirstLabel p g x n b ∧ accept x ∧ E p x = E p (G c) + (𝟙+𝟙) := by
    obtain ⟨K,hK⟩ := ready
    refine ⟨K,fun n hn => ⟨contact_first p g h f b c n,hK _ (masked p g h f b hn _),?_⟩⟩
    rw [passive_add p g h b c (marked_fixed p g h f b n),(neutral_energy p g h f b n).1]

theorem no_local_veto (h : g.arity = o) (f : TreeN) (b c : Bool) (accept : H p → Prop)
    (ready : LocalAt p g accept (G c)) : ¬ Refuses p g accept b := by
    obtain ⟨K,hK⟩ := delayed_acceptance p g h f b c accept ready
    obtain ⟨he,ha,_⟩ := hK _ (TreeN.lt_succ_self K)
    exact fun r => r _ _ he ha

theorem no_budget_veto (h : g.arity = o) (f : TreeN) (b c : Bool) (m : TreeN)
    (accept : H p → Prop)
    (ready : BudgetLocalAt p g accept (A p (G c) (foil p g f b m))) :
    ¬ Refuses p g accept b := by
    obtain ⟨K,hK⟩ := ready
    have he := hK _ (equal_view p g h f b m (TreeN.lt_succ_self K) (G c))
        (same_budget p g h f b c m (s K))
    exact fun r => r _ _ (contact_first p g h f b c (s K)) he

def Writes (M : H p → H p) (c : Bool) (x : H p) : Prop := D (M x) c o ≠ 𝟘

theorem finite_writer_fails (h : g.arity = o) (f : TreeN) (b c : Bool)
    (M : H p → H p)
    (calibrated : Writes p g M c (G c))
    (reads : ∀ x, Writes p g M c x → LocalAt p g (Writes p g M c) x) :
    ¬ Refuses p g (Writes p g M c) b :=
    no_local_veto p g h f b c _ (reads _ calibrated)

theorem matched_writer_fails (h : g.arity = o) (f : TreeN) (b c : Bool)
    (M : H p → H p)
    (calibrated : ∀ x, F x = channel (pulse c) → (∀ d j, D x d j = 𝟘) → Writes p g M c x)
    (reads : ∀ x, Writes p g M c x → BudgetLocalAt p g (Writes p g M c) x) :
    ¬ Refuses p g (Writes p g M c) b := by
    obtain ⟨hd,hf,_⟩ := contact_untouched p g h f b c o
    exact no_budget_veto p g h f b c o _ (reads _ (calibrated _ hf hd))

local notation "R0" => ffDRPRegisterPacket p g
local notation "L" => ffDRPRegisterLag p g

theorem staged (h : g.arity = o) (b : Bool) :
    ffDRPWriteRegisters p g (G b) = R0 b o := by
    cases b <;> simp only [ffDRPRegisterGenuine,Bool.false_eq_true,ite_true,ite_false,
        ff_drp_exact_register_write p g h,omegaHaarCompletion_scale_one,omegaHaarCompletion_scale_zero,
        omegaHaarCompletion_add_zero,omegaHaarCompletion_zero_add]

theorem staged_empty (b c : Bool) (j : TreeN) : D (R0 b o) c j = 𝟘 := by
    by_cases he : c = b
    · subst c
      have gram : ffCycleGram p (ffDRPRegisterMode p g b) :=
          ff_buffer_arm_gram p (ffDRPRegisterLane g b).node (ffDRPRegisterLane g b).arity
              (ffDRPRegisterLane g b).out
      have ortho (i : TreeN) : B p (R0 b (s (s i))) (R0 b o) = 𝟘 := by
          have h₀ (k : TreeN) : s k ≠ o := Ne.symm (TreeN.ne_of_lt (TreeN.zero_lt_succ k))
          have h₁ (k : TreeN) : s (s k) ≠ s o := fun h => h₀ k (TreeN.succ_injective h)
          simp only [ffDRPRegisterPacket,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
              gram.2 _ _ (h₀ (s i)),gram.2 _ _ (h₀ (s (s i))),gram.2 _ _ (h₁ i),gram.2 _ _ (h₁ (s i)),add_zero]
      rw [ffDRPRecordCoordinates,ortho,mul_zero]
    · exact cut_empty p g c (EventOrder.other_packet p g c b he) j

theorem outer_dark (h : g.arity = o) (f : TreeN) (b d : Bool)
    (n : TreeN) (hd : d ≠ b) : P p (C d) (marked p g f b n) = Z p := by
    change P p (C d) (cnnaMemory_iter p (W f) (s n) (G b)) = _
    rw [ff_drp_register_genuine_iterate p g h]
    have hm (j : TreeN) : P p (C d) (ffDRPRegisterMode p g b j) = Z p := by
        cases d <;> cases b
        · exact (hd rfl).elim
        · exact ff_buffer_read_cross p g.node _ (ffDRPRegisterLane g false).out
              (ffDRPRegisterLane g true).out (ffDRPRegisterSite g).outOut j
        · exact ff_buffer_read_cross p g.node _ (ffDRPRegisterLane g true).out
              (ffDRPRegisterLane g false).out (Ne.symm (ffDRPRegisterSite g).outOut) j
        · exact (hd rfl).elim
    rw [ffDRPRegisterPacket,omegaHaarCompletion_reminimize_add,hm,hm,omegaHaarCompletion_zero_add]

theorem staged_matches (h : g.arity = o) (f : TreeN) (b c : Bool) {K n : TreeN}
    (hn : TreeN.PathLT K n) :
    let x := A p (G c) (R0 b o)
    let y := A p (G c) (marked p g f b n)
    Window p g K x y ∧ Budget p g x y ∧ ∀ t d, L t d x = L t d y := by
    have e : E p (R0 b o) = E p (marked p g f b n) := by
        have hx := ff_drp_writer_isometry p g h (G b) (G b)
        rw [staged p g h,omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self] at hx
        rw [hx,marked,ff_drp_protected_rounds_energy p g h]
    dsimp only
    refine ⟨window_add p g ?_ _,⟨?_,?_⟩,?_⟩
    · constructor
      · intro d
        rw [source_zero p g h (EventOrder.fixed_packet p g b),source_zero p g h (marked_fixed p g h f b n)]
      · intro d j hj
        rw [staged_empty,marked_recent p g h f b d (TreeN.lt_of_le_of_lt hj hn)]
    · rw [passive_add p g h b c (EventOrder.fixed_packet p g b),
          passive_add p g h b c (marked_fixed p g h f b n),e]
    · intro d
      rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_add,
          ff_drp_register_genuine_dark p g h,omegaHaarCompletion_zero_add,omegaHaarCompletion_zero_add]
      by_cases he : d = b
      · subst d
        rw [EventOrder.fixed_packet,marked_fixed p g h,e]
      · rw [EventOrder.other_packet p g d b he,outer_dark p g h f b d n he]
    · intro t d
      have hh (x : H p) : L t d (A p (G c) x) = L t d x := by
          unfold ffDRPRegisterLag
          rw [omegaHaarCompletion_reminimize_add,ff_drp_register_genuine_dark p g h,
              omegaHaarCompletion_zero_add]
      rw [hh,hh]
      by_cases he : d = b
      · subst d
        change L t b (R0 b o) = L t b (cnnaMemory_iter p (W f) (s n) (G b))
        rw [ff_drp_register_genuine_iterate p g h,
            (ff_drp_register_lag_separates p g h t b o o).1,
            (ff_drp_register_lag_separates p g h t b _ o).1]
      · unfold ffDRPRegisterLag
        rw [EventOrder.other_packet p g d b he,outer_dark p g h f b d n he]

theorem lag_writer_fails (h : g.arity = o) (f : TreeN) (b c : Bool)
    (M : H p → H p)
    (calibrated : ∀ x, F x = channel (pulse c) → (∀ d j, D x d j = 𝟘) → Writes p g M c x)
    (reads : ∀ x, Writes p g M c x → ∃ K, ∀ y, Window p g K x y → Budget p g x y →
        (∀ t d, L t d x = L t d y) → Writes p g M c y) :
    ¬ Refuses p g (Writes p g M c) b := by
    have hc : Writes p g M c (A p (G c) (R0 b o)) := by
        apply calibrated
        · funext d
          rw [ffDRPSourceCoordinate,omegaHaarCompletion_pair_add_right,left_distrib]
          change F (G c) d + F (R0 b o) d = _
          rw [source_zero p g h (EventOrder.fixed_packet p g b),add_zero,fresh]
        · intro d j
          rw [add_contact p g h,staged_empty]
    obtain ⟨K,hK⟩ := reads _ hc
    obtain ⟨hw,hb,hl⟩ := staged_matches p g h f b c (TreeN.lt_succ_self K)
    exact fun r => r _ _ (contact_first p g h f b c (s K)) (hK _ hw hb hl)

end LocalStar.Rootless.LocalVeto
