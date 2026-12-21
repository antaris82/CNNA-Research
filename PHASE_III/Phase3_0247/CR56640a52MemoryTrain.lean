import Phase3_0186.GenesisDRPBankNoDrain
import Phase3_0184.GenesisDRPProtectedTrain
import Phase3_0245.CL214EventOrder

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.MemoryTrain
open Energy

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

variable (p : N) (g : FFLateralSite)

local notation "T" => ffDRPStoredTrain p g (s (s o))
local notation "C" => ffDRPRegisterCut g
local notation "D" => ffDRPRecordCoordinates p g
local notation "F" => ffDRPSourceCoordinate p g
local notation "W" => ffDRPProtectedRound p g
local notation "U" => ffDRPBank p g o

def channel (a : R × R) (b : Bool) : R := if b then a.2 else a.1

theorem incoming (a d : R) (b : Bool) :
    F (U [a+d,a + -d]) b = channel (a,d) b := by
    have hh : ofQ (eps (K := QStar) TreeN.one) * (𝟙+𝟙) = 𝟙 := by
        change ofQ (eps (K := QStar) TreeN.one) * (ofQ (𝟙 : QStar) + ofQ (𝟙 : QStar)) = ofQ (𝟙 : QStar)
        rw [← ofQ_add,← ofQ_mul]
        exact congrArg ofQ (of_decide_eq_true (inst := decEqK _ _) rfl)
    rw [← ff_drp_pair_is_actual_bank]
    unfold ffDRPSourceCoordinate ffDRPPacketPair
    cases b <;> simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        ff_drp_packet_gram,Bool.false_eq_true,Bool.true_eq_false,ite_true,ite_false,
        mul_zero,add_zero,zero_add]
    · rw [mul_comm a,← mul_assoc,hh,one_mul]
      rfl
    · rw [mul_comm d,← mul_assoc,hh,one_mul]
      rfl

theorem source_dark (h : g.arity = o) (xs : List (R × R)) (j : TreeN) (b : Bool) :
    F (ffDRPStoredTrain p g j xs) b = 𝟘 := by
    have hp (c : Bool) (k : TreeN) : B p (ffDRPPacket p g o b) (ffDRPRegisterPacket p g c k) = 𝟘 := by
        have hm (i : TreeN) :
            P p (C c) (ffDRPRegisterMode p g c i) = ffDRPRegisterMode p g c i :=
            ff_buffer_read_same p (ffDRPRegisterLane g c).node (ffDRPRegisterLane g c).arity
                (ffDRPRegisterLane g c).out i
        have hx : P p (C c) (ffDRPRegisterPacket p g c k) = ffDRPRegisterPacket p g c k := by
            rw [ffDRPRegisterPacket,omegaHaarCompletion_reminimize_add,hm,hm]
        rw [← hx,← omegaHaarCompletion_reminimize_selfAdjoint,EventOrder.packet_dark p g h,
            omegaHaarCompletion_pair_zero_left]
    have hz : B p (ffDRPPacket p g o b) (ffDRPStoredTrain p g j xs) = 𝟘 := by
        induction xs generalizing j with
        | nil => exact omegaHaarCompletion_pair_zero_right p _
        | cons a xs ih =>
            rw [ffDRPStoredTrain,ffDRPStored,omegaHaarCompletion_pair_add_right,ih,
                omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
                omegaHaarCompletion_pair_scale_right,hp,hp,mul_zero,mul_zero,add_zero,add_zero]
    rw [ffDRPSourceCoordinate,hz,mul_zero]

theorem stored_head (h : g.arity = o) (f : TreeN) (a d : R) (xs : List (R × R)) (b : Bool) :
    D (W f (A p (U [a+d,a + -d]) (T xs))) b o = channel (a,d) b := by
    rw [ff_drp_exact_regional_update p g h]
    change F (A p (U [a+d,a + -d]) (T xs)) b = _
    rw [ffDRPSourceCoordinate,omegaHaarCompletion_pair_add_right,left_distrib]
    change F (U [a+d,a + -d]) b + F (T xs) b = _
    rw [incoming,source_dark p g h,add_zero]

theorem stored_tail (h : g.arity = o) (f : TreeN) (a d : R) (xs : List (R × R)) (b : Bool) (i : TreeN) :
    D (W f (A p (U [a+d,a + -d]) (T xs))) b (s i) = D (T xs) b i := by
    rw [ff_drp_exact_regional_update p g h]
    change D (A p (U [a+d,a + -d]) (T xs)) b i = _
    rw [← ff_drp_record_coords_regional p g,omegaHaarCompletion_reminimize_add,
        EventOrder.bank_dark p g h,omegaHaarCompletion_zero_add,ff_drp_record_coords_regional]

def profile : List (R × R) → Bool → TreeN → R
    | [], _, _ => 𝟘
    | a :: _, b, [] => channel a b
    | _ :: xs, b, _ :: i => profile xs b i

theorem read_all (h : g.arity = o) (xs : List (R × R)) (b : Bool) (i : TreeN) :
    D (T xs) b i = profile xs b i := by
    induction xs generalizing i with
    | nil =>
        rw [ffDRPStoredTrain,ffDRPRecordCoordinates,omegaHaarCompletion_pair_zero_right,mul_zero]
        rfl
    | cons a xs ih =>
        rcases a with ⟨a,d⟩
        rw [← ff_drp_protected_train_write p g h o]
        cases i with
        | nil => exact stored_head p g h o a d xs b
        | cons u i =>
            cases u
            exact (stored_tail p g h o a d xs b i).trans (ih i)

def pulse : Bool → R × R
    | false => (𝟙,𝟘)
    | true => (𝟘,𝟙)

def history (xs : List Bool) : H p := T (xs.map pulse)

theorem prepend (h : g.arity = o) (f : TreeN) (b : Bool) (xs : List Bool) :
    let a := pulse b
    W f (A p (U [a.1 + a.2, a.1 + -a.2]) (history p g xs)) = history p g (b :: xs) := by
    dsimp only [history,List.map_cons]
    rw [ff_drp_protected_train_write p g h]
    rfl

theorem same_history (h : g.arity = o) (xs ys : List Bool)
    (he : ∀ b i, D (history p g xs) b i = D (history p g ys) b i) : xs = ys := by
    have hh : ∀ b i, profile (xs.map pulse) b i = profile (ys.map pulse) b i := by
        intro b i
        rw [← read_all p g h,← read_all p g h]
        exact he b i
    clear he
    induction xs generalizing ys with
    | nil =>
        cases ys with
        | nil => rfl
        | cons c ys =>
            have hc := hh c o
            cases c <;> exact (TreeR.zero_ne_one hc).elim
    | cons c xs ih =>
        cases ys with
        | nil =>
            have hc := hh c o
            cases c <;> exact (TreeR.zero_ne_one hc.symm).elim
        | cons d ys =>
            have hh₀ := hh false o
            have hd : c = d := by
                cases c <;> cases d
                · rfl
                · exact (TreeR.zero_ne_one hh₀.symm).elim
                · exact (TreeR.zero_ne_one hh₀).elim
                · rfl
            have ht : xs = ys := ih ys (fun b i => hh b (s i))
            rw [hd,ht]

theorem history_injective (h : g.arity = o) (xs ys : List Bool)
    (he : history p g xs = history p g ys) : xs = ys := by
    apply same_history p g h
    intro b i
    rw [he]

def ticks : List Bool → TreeN
    | [] => o
    | _ :: xs => s (ticks xs)

def Shows (x : H p) (n : TreeN) : Prop :=
    ∃ xs : List Bool, (∀ b i, D x b i = profile (xs.map pulse) b i) ∧ ticks xs = n

theorem shows_iff (h : g.arity = o) (xs : List Bool) (n : TreeN) :
    Shows p g (history p g xs) n ↔ n = ticks xs := by
    constructor
    · rintro ⟨ys,hy,rfl⟩
      have hh := same_history p g h xs ys (fun b i => (hy b i).trans (read_all p g h _ b i).symm)
      rw [hh]
    · intro e
      exact ⟨xs,read_all p g h _,e.symm⟩

theorem reset_ambiguity (xs : List (R × R)) (j : TreeN) :
    ffDRPStoredTrain p g j (xs ++ [(𝟘,𝟘)]) = ffDRPStoredTrain p g j xs := by
    induction xs generalizing j with
    | nil =>
        simp only [List.nil_append,ffDRPStoredTrain,ffDRPStored,omegaHaarCompletion_scale_zero,
            omegaHaarCompletion_zero_add]
    | cons a xs ih =>
        rw [List.cons_append,ffDRPStoredTrain,ffDRPStoredTrain,ih]

theorem oldest (h : g.arity = o) (xs : List Bool) (c b : Bool) :
    D (history p g (xs ++ [c])) b (ticks xs) = channel (pulse c) b := by
    unfold history
    rw [read_all p g h]
    induction xs with
    | nil => rfl
    | cons a xs ih => exact ih

theorem competitor (h : g.arity = o) (xs ys : List Bool) (b : Bool) :
    D (history p g (xs ++ (b :: ys))) b (ticks xs) = 𝟙 := by
    unfold history
    rw [read_all p g h]
    induction xs with
    | nil => cases b <;> rfl
    | cons a xs ih => exact ih

theorem never_erased (h : g.arity = o) (xs ys : List Bool) (b : Bool) (f n : TreeN) :
    let x := history p g (xs ++ b :: ys)
    let y := ffDRPProtectedRounds p g f x n
    D (P p (C b) y) b (ticks xs + n) = 𝟙 := by
    dsimp only
    rw [ff_drp_record_coords_regional,ff_drp_bank_older_coordinate_exact p g h,competitor p g h]

theorem ordered_pair_reads (h : g.arity = o) (b : Bool) (f n : TreeN) :
    let x := ffDRPProtectedRounds p g f (history p g [!b,b]) n
    E p (P p (C false) x) = 𝟙 + 𝟙 ∧ E p (P p (C true) x) = 𝟙 + 𝟙 ∧
    D x b (s n) = 𝟙 ∧ D x (!b) n = 𝟙 := by
    let j := s (s (ffDRPProtectedAge n))
    have hx : ffDRPProtectedRounds p g f (history p g [!b,b]) n =
        A p (ffDRPStored p g (pulse (!b)).1 (pulse (!b)).2 j)
            (ffDRPStored p g (pulse b).1 (pulse b).2 (s (s j))) := by
        dsimp only [j]
        induction n with
        | nil =>
            change A p _ (A p _ (Z p)) = _
            rw [omegaHaarCompletion_add_zero]
            rfl
        | cons u n ih =>
            cases u
            change W f (ffDRPProtectedRounds p g f _ n) = _
            rw [ih,ff_drp_protected_round_add,ff_drp_protected_retains p g h,ff_drp_protected_retains p g h]
            rfl
    dsimp only
    have hc := never_erased p g h [!b] [] b f n
    have hd := never_erased p g h [] [b] (!b) f n
    dsimp only [ticks,List.cons_append,List.nil_append] at hc hd
    rw [ff_drp_record_coords_regional,TreeN.succ_add,TreeN.zero_add] at hc
    rw [ff_drp_record_coords_regional,TreeN.zero_add] at hd
    refine ⟨?_,?_,hc,hd⟩
    all_goals
      rw [hx,omegaHaarCompletion_reminimize_add]
      cases b
      all_goals
        simp only [Bool.not_false,Bool.not_true,pulse,(ff_drp_fixed_register_reads p g _ _ _).1,
          (ff_drp_fixed_register_reads p g _ _ _).2,omegaHaarCompletion_scale_zero,
          omegaHaarCompletion_add_zero,omegaHaarCompletion_zero_add]
    · have he := (ff_drp_protected_fixed_energy p g 𝟙 𝟘 (s (s j))).1
      rw [(ff_drp_fixed_register_reads p g _ _ _).1,one_mul,one_mul] at he
      exact he
    · have he := (ff_drp_protected_fixed_energy p g 𝟙 𝟘 j).1
      rw [(ff_drp_fixed_register_reads p g _ _ _).1,one_mul,one_mul] at he
      exact he
    · have he := (ff_drp_protected_fixed_energy p g 𝟘 𝟙 j).2
      rw [(ff_drp_fixed_register_reads p g _ _ _).2,one_mul,one_mul] at he
      exact he
    · have he := (ff_drp_protected_fixed_energy p g 𝟘 𝟙 (s (s j))).2
      rw [(ff_drp_fixed_register_reads p g _ _ _).2,one_mul,one_mul] at he
      exact he

theorem oldest_separates (h : g.arity = o) (xs ys : List Bool) (he : ticks xs = ticks ys)
    (b : Bool) (f n : TreeN) :
    let x := ffDRPProtectedRounds p g f (history p g (xs ++ [b])) n
    let y := ffDRPProtectedRounds p g f (history p g (ys ++ [!b])) n
    let j := ticks xs + n
    D x b j = 𝟙 ∧ D y b j = 𝟘 ∧ x ≠ y := by
    dsimp only
    have hu := ff_drp_bank_older_coordinate_exact p g h f (history p g (xs ++ [b])) n (ticks xs) b
    have hv := ff_drp_bank_older_coordinate_exact p g h f (history p g (ys ++ [!b])) n (ticks ys) b
    rw [oldest p g h] at hu hv
    rw [← he] at hv
    have hc : channel (pulse b) b = 𝟙 := by cases b <;> rfl
    have hd : channel (pulse (!b)) b = 𝟘 := by cases b <;> rfl
    rw [hc] at hu
    rw [hd] at hv
    refine ⟨hu,hv,?_⟩
    intro e
    rw [e,hv] at hu
    exact TreeR.zero_ne_one hu

theorem no_lane (xs : List Bool) (b : Bool) (hn : b ∉ xs) (j : TreeN) :
    P p (C b) (ffDRPStoredTrain p g j (xs.map pulse)) = Z p := by
    induction xs generalizing j with
    | nil => exact omegaHaarCompletion_reminimize_zero p _
    | cons c xs ih =>
        have hc : b ≠ c := fun he => hn (List.mem_cons.mpr (.inl he))
        have hx : b ∉ xs := fun hmem => hn (List.mem_cons_of_mem _ hmem)
        rw [List.map_cons,ffDRPStoredTrain,omegaHaarCompletion_reminimize_add,ih hx,
            omegaHaarCompletion_add_zero]
        cases b <;> cases c
        · exact (hc rfl).elim
        · rw [(ff_drp_fixed_register_reads p g _ _ _).1]
          exact omegaHaarCompletion_scale_zero p _
        · rw [(ff_drp_fixed_register_reads p g _ _ _).2]
          exact omegaHaarCompletion_scale_zero p _
        · exact (hc rfl).elim

theorem silent (h : g.arity = o) (xs : List Bool) (f n : TreeN) :
    ffDRPProtectedRounds p g f (history p g xs) n =
        ffDRPStoredTrain p g (s (s (ffDRPProtectedAge n))) (xs.map pulse) := by
    induction n with
    | nil => rfl
    | cons u n ih =>
        cases u
        change W f (ffDRPProtectedRounds p g f _ n) = _
        rw [ih,ff_drp_protected_train_advance p g h]
        rfl

theorem lane_iff (h : g.arity = o) (xs : List Bool) (b : Bool) (f n : TreeN) :
    P p (C b) (ffDRPProtectedRounds p g f (history p g xs) n) ≠ Z p ↔ b ∈ xs := by
    constructor
    · intro he
      by_cases hb : b ∈ xs
      · exact hb
      · rw [silent p g h,no_lane p g xs b hb] at he
        exact (he rfl).elim
    · intro hb he
      obtain ⟨ys,zs,rfl⟩ := List.append_of_mem hb
      have hh := never_erased p g h ys zs b f n
      dsimp only at hh
      rw [he,ffDRPRecordCoordinates,omegaHaarCompletion_pair_zero_right,mul_zero] at hh
      exact TreeR.zero_ne_one hh

theorem exclusive_iff (h : g.arity = o) (xs : List Bool) (b : Bool) (f n : TreeN) :
    let x := ffDRPProtectedRounds p g f (history p g xs) n
    (P p (C b) x ≠ Z p ∧ P p (C (!b)) x = Z p) ↔ (b ∈ xs ∧ (!b) ∉ xs) := by
    dsimp only
    rw [lane_iff p g h]
    constructor
    · rintro ⟨hb,hz⟩
      exact ⟨hb,fun hh => (lane_iff p g h xs (!b) f n).mpr hh hz⟩
    · rintro ⟨hb,hn⟩
      refine ⟨hb,?_⟩
      rw [silent p g h,no_lane p g xs (!b) hn]

end LocalStar.Rootless.MemoryTrain
