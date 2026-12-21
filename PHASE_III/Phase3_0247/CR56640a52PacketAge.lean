import Phase3_0184.GenesisDRPProtectedBridge

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.PacketAge
open Energy

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "R" => TreeR QStar
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "S" => omegaHaarCompletion_scale
local notation "B" => omegaHaarCompletion_pair
local notation "Z" => omegaHaarCompletion_zero
local notation "E" => omegaHaarCompletion_energy
local notation "C" => ffDRPRegisterCut
local notation "M" => ffDRPRegisterMode

def slot (k : TreeN) := s (s (ffDRPProtectedAge k))

theorem slot_succ (k : TreeN) : slot (s k) = s (s (slot k)) := rfl

theorem slot_gap {j k : TreeN} (h : TreeN.PathLT j k) : TreeN.PathLT (s (slot j)) (slot k) := by
    induction h with
    | zero_lt c k =>
        cases c
        exact TreeN.PathLT.succ_lt _ _ (TreeN.PathLT.succ_lt _ _
            (TreeN.PathLT.succ_lt _ _ (TreeN.zero_lt_succ _)))
    | succ_lt c d _ ih =>
        cases c
        cases d
        exact TreeN.PathLT.succ_lt _ _ (TreeN.PathLT.succ_lt _ _ ih)

theorem slot_strict {j k : TreeN} (h : TreeN.PathLT j k) : TreeN.PathLT (slot j) (slot k) :=
    TreeN.lt_trans (TreeN.lt_succ_self _) (slot_gap h)

theorem slot_injective {j k : TreeN} (e : slot j = slot k) : j = k := by
    rcases TreeN.lt_or_eq_or_gt j k with h | h | h
    · have h' := slot_strict h
      rw [e] at h'
      exact (TreeN.lt_irrefl _ h').elim
    · exact h
    · have h' := slot_strict h
      rw [e] at h'
      exact (TreeN.lt_irrefl _ h').elim

theorem slot_not_tail (j k : TreeN) : slot j ≠ s (slot k) := by
    intro e
    rcases TreeN.lt_or_eq_or_gt j k with h | h | h
    · have h' := TreeN.lt_trans (slot_strict h) (TreeN.lt_succ_self _)
      rw [e] at h'
      exact TreeN.lt_irrefl _ h'
    · subst j
      exact TreeN.lt_irrefl _ (e ▸ TreeN.lt_succ_self (slot k) : TreeN.PathLT (s (slot k)) (s (slot k)))
    · have h' := slot_gap h
      rw [e] at h'
      exact TreeN.lt_irrefl _ h'

variable (p : N) (g : FFLateralSite)

def orbit (f : TreeN) (a d : R) (n : TreeN) : H p :=
    ffDRPProtectedRounds p g f (ffDRPBank p g o [a+d,a + -d]) (s n)

def sample (x : H p) (b : Bool) (k : TreeN) : R :=
    B p (M p g b (slot k)) (P p (C g b) x)

def AtAge (x : H p) (k : TreeN) : Prop :=
    ¬ (sample p g x false k = 𝟘 ∧ sample p g x true k = 𝟘)

def Earlier (x y : H p) : Prop :=
    ∃ j k, AtAge p g x j ∧ AtAge p g y k ∧ TreeN.PathLT j k

def Exclusive (x : H p) (b : Bool) : Prop :=
    P p (C g b) x ≠ Z p ∧ P p (C g (!b)) x = Z p

theorem lane_read (h : g.arity = o) (f : TreeN) (a d : R) (n : TreeN) (b : Bool) :
    P p (C g b) (orbit p g f a d n) =
        S p (if b then d else a) (ffDRPRegisterPacket p g b (slot n)) := by
    have e : orbit p g f a d n = ffDRPStored p g a d (slot n) :=
        ff_drp_protected_iterate p g h f a d n
    rw [e]
    cases b
    · exact (ff_drp_fixed_register_reads p g a d (slot n)).1
    · exact (ff_drp_fixed_register_reads p g a d (slot n)).2

theorem sample_eq (h : g.arity = o) (f : TreeN) (a d : R) (n : TreeN) (b : Bool) (k : TreeN) :
    sample p g (orbit p g f a d n) b k = if k = n then (if b then d else a) else 𝟘 := by
    have gram : ffCycleGram p (M p g b) :=
        ff_buffer_arm_gram p (ffDRPRegisterLane g b).node (ffDRPRegisterLane g b).arity
            (ffDRPRegisterLane g b).out
    rw [sample,lane_read p g h,omegaHaarCompletion_pair_scale_right,ffDRPRegisterPacket,
        omegaHaarCompletion_pair_add_right,gram.2 _ _ (slot_not_tail k n),add_zero]
    by_cases e : k = n
    · rw [ite_eq_left e,e,gram.1,mul_one]
    · rw [ite_eq_right e,gram.2 _ _ (fun h' => e (slot_injective h')),mul_zero]

theorem age_iff (h : g.arity = o) (f : TreeN) (a d : R) (n k : TreeN) :
    AtAge p g (orbit p g f a d n) k ↔ k = n ∧ ¬ (a = 𝟘 ∧ d = 𝟘) := by
    rw [AtAge,sample_eq p g h,sample_eq p g h]
    by_cases e : k = n
    · rw [ite_eq_left e,ite_eq_left e]
      exact ⟨fun h' => ⟨e,h'⟩,fun h' => h'.2⟩
    · rw [ite_eq_right e,ite_eq_right e]
      exact ⟨fun h' => (h' ⟨rfl,rfl⟩).elim,fun h' => (e h'.1).elim⟩

theorem age_compare (h : g.arity = o) (f : TreeN) (a d u v : R)
    (hx : ¬ (a = 𝟘 ∧ d = 𝟘)) (hy : ¬ (u = 𝟘 ∧ v = 𝟘)) (n m : TreeN) :
    Earlier p g (orbit p g f a d n) (orbit p g f u v m) ↔ TreeN.PathLT n m := by
    constructor
    · rintro ⟨j,k,hj,hk,hlt⟩
      rw [← ((age_iff p g h f a d n j).mp hj).1,← ((age_iff p g h f u v m k).mp hk).1]
      exact hlt
    · intro hlt
      exact ⟨n,m,(age_iff p g h f a d n n).mpr ⟨rfl,hx⟩,
          (age_iff p g h f u v m m).mpr ⟨rfl,hy⟩,hlt⟩

theorem age_advances (h : g.arity = o) (f : TreeN) (a d : R)
    (hx : ¬ (a = 𝟘 ∧ d = 𝟘)) (n : TreeN) :
    let x := orbit p g f a d n
    let y := ffDRPProtectedRound p g f x
    AtAge p g x n ∧ AtAge p g y (s n) ∧ Earlier p g x y ∧ E p x = E p y := by
    exact ⟨(age_iff p g h f a d n n).mpr ⟨rfl,hx⟩,
        (age_iff p g h f a d (s n) (s n)).mpr ⟨rfl,hx⟩,
        (age_compare p g h f a d a d hx hx n (s n)).mpr (TreeN.lt_succ_self _),
        (ff_drp_protected_rounds_energy p g h f _ (s n)).trans
            (ff_drp_protected_rounds_energy p g h f _ (s (s n))).symm⟩

theorem orbit_injective (h : g.arity = o) (f : TreeN) (a d : R)
    (hx : ¬ (a = 𝟘 ∧ d = 𝟘)) (n m : TreeN)
    (e : orbit p g f a d n = orbit p g f a d m) : n = m := by
    have hn := (age_iff p g h f a d n n).mpr ⟨rfl,hx⟩
    rw [e] at hn
    exact ((age_iff p g h f a d m n).mp hn).1

theorem cut_zero_iff (h : g.arity = o) (f : TreeN) (a d : R) (n : TreeN) (b : Bool) :
    P p (C g b) (orbit p g f a d n) = Z p ↔ (if b then d else a) = 𝟘 := by
    constructor
    · intro he
      have hh := sample_eq p g h f a d n b n
      rw [sample,he,omegaHaarCompletion_pair_zero_right,ite_eq_left rfl] at hh
      exact hh.symm
    · intro he
      rw [lane_read p g h,he,omegaHaarCompletion_scale_zero]

theorem cut_energy_zero_iff (h : g.arity = o) (f : TreeN) (a d : R) (n : TreeN) (b : Bool) :
    E p (P p (C g b) (orbit p g f a d n)) = 𝟘 ↔ (if b then d else a) = 𝟘 := by
    rw [← cut_zero_iff p g h f a d n b,omegaHaarCompletion_energy_zero_iff]
    constructor
    · intro he
      apply omegaHaarNamedEnergyCompletion_pinned_injective p
      rw [omegaHaarCompletion_zero_pinned]
      exact he
    · intro he
      rw [he,omegaHaarCompletion_zero_pinned]

theorem exclusive_iff (h : g.arity = o) (f : TreeN) (a d : R) (n : TreeN) (b : Bool) :
    Exclusive p g (orbit p g f a d n) b ↔
        (if b then d else a) ≠ 𝟘 ∧ (if b then a else d) = 𝟘 := by
    unfold Exclusive Ne
    rw [cut_zero_iff p g h,cut_zero_iff p g h]
    cases b <;> exact Iff.rfl

theorem no_late_selection (h : g.arity = o) (f : TreeN) (a d : R) (n m : TreeN) (b : Bool) :
    Exclusive p g (orbit p g f a d n) b ↔ Exclusive p g (orbit p g f a d m) b :=
    (exclusive_iff p g h f a d n b).trans (exclusive_iff p g h f a d m b).symm

theorem equal_age_different_records (h : g.arity = o) (f n : TreeN) :
    let l := orbit p g f 𝟙 𝟘 n
    let r := orbit p g f 𝟘 𝟙 n
    let z := orbit p g f 𝟙 𝟙 n
    (∀ k, (AtAge p g l k ↔ AtAge p g r k) ∧ (AtAge p g l k ↔ AtAge p g z k)) ∧
        Exclusive p g l false ∧ Exclusive p g r true ∧
        (∀ b, E p (P p (C g b) z) ≠ 𝟘) ∧ (∀ b, ¬ Exclusive p g z b) := by
    have h₁ : (𝟙 : R) ≠ 𝟘 := Ne.symm TreeR.zero_ne_one
    dsimp only
    refine ⟨?_,(exclusive_iff p g h f 𝟙 𝟘 n false).mpr ⟨h₁,rfl⟩,
        (exclusive_iff p g h f 𝟘 𝟙 n true).mpr ⟨h₁,rfl⟩,?_,?_⟩
    · intro k
      rw [age_iff p g h,age_iff p g h,age_iff p g h]
      exact ⟨⟨fun h' => ⟨h'.1,fun e => h₁ e.2⟩,fun h' => ⟨h'.1,fun e => h₁ e.1⟩⟩,
          ⟨fun h' => ⟨h'.1,fun e => h₁ e.1⟩,fun h' => ⟨h'.1,fun e => h₁ e.1⟩⟩⟩
    · intro b e
      have he := (cut_energy_zero_iff p g h f 𝟙 𝟙 n b).mp e
      cases b <;> exact h₁ he
    · intro b e
      have he := ((exclusive_iff p g h f 𝟙 𝟙 n b).mp e).2
      cases b <;> exact h₁ he

theorem packet_at_slot (b : Bool) (n : TreeN) :
    P p (C g b) (ffDRPRegisterPacket p g b (slot n)) = ffDRPRegisterPacket p g b (slot n) := by
    have hm (j : TreeN) : P p (C g b) (M p g b j) = M p g b j :=
        ff_buffer_read_same p (ffDRPRegisterLane g b).node (ffDRPRegisterLane g b).arity
            (ffDRPRegisterLane g b).out j
    rw [ffDRPRegisterPacket,omegaHaarCompletion_reminimize_add,hm,hm]

theorem packet_gram (b : Bool) (n m : TreeN) :
    B p (ffDRPRegisterPacket p g b (slot n)) (ffDRPRegisterPacket p g b (slot m)) =
        if n = m then 𝟙 + 𝟙 else 𝟘 := by
    have gram : ffCycleGram p (M p g b) :=
        ff_buffer_arm_gram p (ffDRPRegisterLane g b).node (ffDRPRegisterLane g b).arity
            (ffDRPRegisterLane g b).out
    simp only [ffDRPRegisterPacket,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
        gram.2 _ _ (slot_not_tail n m),gram.2 _ _ (Ne.symm (slot_not_tail m n)),add_zero,zero_add]
    by_cases h : n = m
    · rw [ite_eq_left h,h,gram.1,gram.1]
    · have h' : slot n ≠ slot m := fun e => h (slot_injective e)
      rw [ite_eq_right h,gram.2 _ _ h',gram.2 _ _ (fun e => h' (TreeN.succ_injective e)),add_zero]

theorem packet_pair (h : g.arity = o) (f : TreeN) (a d : R) (n m : TreeN) (b : Bool) :
    B p (ffDRPRegisterPacket p g b (slot n)) (orbit p g f a d m) =
        (if b then d else a) * (if n = m then 𝟙 + 𝟙 else 𝟘) := by
    rw [← packet_at_slot p g b n,omegaHaarCompletion_reminimize_selfAdjoint,
        lane_read p g h,omegaHaarCompletion_pair_scale_right,packet_gram]

theorem orbit_gram (h : g.arity = o) (f : TreeN) (a d u v : R) (n m : TreeN) :
    B p (orbit p g f a d n) (orbit p g f u v m) =
        (a*u + d*v) * (if n = m then 𝟙 + 𝟙 else 𝟘) := by
    have e : orbit p g f a d n = ffDRPStored p g a d (slot n) :=
        ff_drp_protected_iterate p g h f a d n
    rw [e,ffDRPStored,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
        omegaHaarCompletion_pair_scale_left,packet_pair p g h,packet_pair p g h,right_distrib,
        mul_assoc,mul_assoc d]
    rfl

def triple : R := ofQ ((𝟙 : QStar) + 𝟙 + 𝟙)
def quadruple : R := ofQ ((𝟙 : QStar) + 𝟙 + 𝟙 + 𝟙)
def quintuple : R := ofQ ((𝟙 : QStar) + 𝟙 + 𝟙 + 𝟙 + 𝟙)

theorem triple_data : triple ≠ 𝟘 ∧ quadruple ≠ 𝟘 ∧ quintuple ≠ 𝟘 ∧
    triple*triple + quadruple*quadruple = quintuple*quintuple := by
    unfold triple quadruple quintuple
    rw [← TreeR.ofQ_zero,← TreeR.ofQ_mul,← TreeR.ofQ_mul,← TreeR.ofQ_mul,← TreeR.ofQ_add]
    refine ⟨?_,?_,?_,?_⟩
    · intro he
      exact (of_decide_eq_false (inst := decEqK _ _) (by decide +kernel)) (TreeR.ofQ_injective he)
    · intro he
      exact (of_decide_eq_false (inst := decEqK _ _) (by decide +kernel)) (TreeR.ofQ_injective he)
    · intro he
      exact (of_decide_eq_false (inst := decEqK _ _) (by decide +kernel)) (TreeR.ofQ_injective he)
    · apply congrArg TreeR.ofQ
      exact of_decide_eq_true (inst := decEqK _ _) (by decide +kernel)

theorem same_gram_distinct_occupancy (h : g.arity = o) (f : TreeN) :
    let l := orbit p g f quintuple 𝟘
    let z := orbit p g f triple quadruple
    (∀ n m, B p (l n) (l m) = B p (z n) (z m)) ∧
    (∀ n k, AtAge p g (l n) k ↔ AtAge p g (z n) k) ∧
    (∀ n, Exclusive p g (l n) false ∧ (∀ b, E p (P p (C g b) (z n)) ≠ 𝟘) ∧
        (∀ b, ¬ Exclusive p g (z n) b)) := by
    obtain ⟨ht,hq,hf,hs⟩ := triple_data
    dsimp only
    refine ⟨?_,?_,?_⟩
    · intro n m
      rw [orbit_gram p g h,orbit_gram p g h,mul_zero,add_zero,hs]
    · intro n k
      rw [age_iff p g h,age_iff p g h]
      exact ⟨fun h' => ⟨h'.1,fun e => ht e.1⟩,fun h' => ⟨h'.1,fun e => hf e.1⟩⟩
    · intro n
      refine ⟨(exclusive_iff p g h f quintuple 𝟘 n false).mpr ⟨hf,rfl⟩,?_,?_⟩
      · intro b e
        have he := (cut_energy_zero_iff p g h f triple quadruple n b).mp e
        cases b
        · exact ht he
        · exact hq he
      · intro b e
        have he := ((exclusive_iff p g h f triple quadruple n b).mp e).2
        cases b
        · exact hq he
        · exact ht he

theorem occupancy_not_from_gram_and_age (h : g.arity = o) (f : TreeN) :
    ¬ ∃ test : (TreeN → TreeN → R) → (TreeN → TreeN → Prop) → Prop,
        ∀ a d : R, (¬ (a = 𝟘 ∧ d = 𝟘)) →
          let x := orbit p g f a d
          test (fun n m => B p (x n) (x m)) (fun n => AtAge p g (x n)) ↔
              ∃ b, ∀ n, Exclusive p g (x n) b := by
    rintro ⟨test,htest⟩
    obtain ⟨ht,_,hf,_⟩ := triple_data
    obtain ⟨hg,ha,hr⟩ := same_gram_distinct_occupancy p g h f
    have hl := (htest quintuple 𝟘 (fun e => hf e.1)).mpr ⟨false,fun n => (hr n).1⟩
    rw [funext (fun n => funext (hg n)),funext (fun n => funext (fun k => propext (ha n k)))] at hl
    obtain ⟨b,hb⟩ := (htest triple quadruple (fun e => ht e.1)).mp hl
    exact (hr o).2.2 b (hb o)

end LocalStar.Rootless.PacketAge
