import Phase3_0247.CR56640a52MemoryTrain

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.MemoryOrigin
open Energy MemoryTrain

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "R" => TreeR QStar
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "A" => omegaHaarCompletion_add
local notation "U" => ffDRPBank
local notation "D" => ffDRPRecordCoordinates
local notation "W" => ffDRPProtectedRound
local notation "T" => ffDRPStoredTrain
local notation "Rds" => ffDRPProtectedRounds

abbrev Payload := Bool → R

def Lit (v : Payload) : Prop := ¬ (v false = 𝟘 ∧ v true = 𝟘)
def Single (v : Payload) (b : Bool) : Prop := v b ≠ 𝟘 ∧ v (!b) = 𝟘

variable (p : N) (g : FFLateralSite)

def row (x : H p) (j : TreeN) : Payload := fun b => D p g x b j

def Origin (Q : Payload → Prop) (x : H p) (j : TreeN) (v : Payload) : Prop :=
    row p g x j = v ∧ Q v ∧ ∀ k, TreeN.PathLT j k → ¬ Q (row p g x k)

theorem unique {Q : Payload → Prop} {x : H p} {i j : TreeN} {u v : Payload}
    (hi : Origin p g Q x i u) (hj : Origin p g Q x j v) : i = j ∧ u = v := by
    rcases TreeN.lt_or_eq_or_gt i j with h|h|h
    · exact (hi.2.2 _ h (hj.1.symm ▸ hj.2.1)).elim
    · subst j
      exact ⟨rfl,hi.1.symm.trans hj.1⟩
    · exact (hj.2.2 _ h (hi.1.symm ▸ hi.2.1)).elim

theorem row_succ (h : g.arity = o) (f : TreeN) (x : H p) (j : TreeN) :
    row p g (W p g f x) (s j) = row p g x j := by
    unfold row
    rw [ff_drp_exact_regional_update p g h]
    rfl

theorem exact_birth (h : g.arity = o) (Q : Payload → Prop) (f : TreeN) (x : H p) (v : Payload) :
    Origin p g Q (W p g f x) o v ↔ ffDRPSourceCoordinate p g x = v ∧ Q v ∧
        ∀ j, ¬ Q (row p g x j) := by
    have e : row p g (W p g f x) o = ffDRPSourceCoordinate p g x := by
        unfold row
        rw [ff_drp_exact_regional_update p g h]
        rfl
    rw [Origin,e]
    constructor
    · rintro ⟨u,hv,hd⟩
      refine ⟨u,hv,fun j => ?_⟩
      have hh := hd _ (TreeN.zero_lt_succ j)
      rwa [row_succ p g h] at hh
    · rintro ⟨u,hv,hd⟩
      refine ⟨u,hv,fun k hk => ?_⟩
      cases k with
      | nil => exact (TreeN.lt_irrefl _ hk).elim
      | cons c j =>
          cases c
          change ¬ Q (row p g (W p g f x) (s j))
          rw [row_succ p g h]
          exact hd j

theorem advance_iff (h : g.arity = o) (Q : Payload → Prop) (f : TreeN)
    (x : H p) (j : TreeN) (v : Payload) :
    Origin p g Q (W p g f x) (s j) v ↔ Origin p g Q x j v := by
    rw [Origin,Origin,row_succ p g h]
    constructor
    · rintro ⟨e,hv,hd⟩
      refine ⟨e,hv,fun k hk => ?_⟩
      have hh := hd (s k) (TreeN.PathLT.succ_lt _ _ hk)
      rwa [row_succ p g h] at hh
    · rintro ⟨e,hv,hd⟩
      refine ⟨e,hv,fun k hk => ?_⟩
      cases hk with
      | @succ_lt _ m c d h' =>
          cases d
          change ¬ Q (row p g (W p g f x) (s m))
          rw [row_succ p g h]
          exact hd _ h'

theorem forever (h : g.arity = o) (Q : Payload → Prop) (f : TreeN)
    (x : H p) (j n : TreeN) (v : Payload) :
    Origin p g Q (Rds p g f x n) (j+n) v ↔ Origin p g Q x j v := by
    induction n with
    | nil =>
        change Origin p g Q x (j+o) v ↔ _
        rw [TreeN.add_zero]
    | cons c n ih =>
        cases c
        change Origin p g Q (W p g f (Rds p g f x n)) (j+s n) v ↔ _
        rw [TreeN.add_succ,advance_iff p g h]
        exact ih

def length : List (R × R) → TreeN
    | [] => o
    | _ :: xs => s (length xs)

theorem first_contact (h : g.arity = o) (Q : Payload → Prop) (empty : ¬ Q (fun _ => 𝟘))
    (v : R × R) (hv : Q (channel v)) (xs : List (R × R)) :
    Origin p g Q (T p g (s (s o)) (xs ++ [v])) (length xs) (channel v) := by
    have he (ys : List (R × R)) (i : TreeN) : row p g (T p g (s (s o)) ys) i =
        fun b => profile ys b i := funext (fun b => read_all p g h ys b i)
    unfold Origin
    simp only [he]
    induction xs with
    | nil =>
        refine ⟨rfl,hv,fun k hk => ?_⟩
        cases hk
        exact empty
    | cons a xs ih =>
        refine ⟨ih.1,hv,fun k hk => ?_⟩
        cases hk with
        | succ_lt _ _ h' => exact ih.2.2 _ h'

def FirstLabel (x : H p) (j : TreeN) (b : Bool) : Prop :=
    ∃ v, Origin p g Lit x j v ∧ Single v b

theorem single_unique {u : Payload} {b c : Bool} (hb : Single u b) (hc : Single u c) : b = c := by
    cases b <;> cases c
    · rfl
    · exact (hb.1 hc.2).elim
    · exact (hb.1 hc.2).elim
    · rfl

theorem joint_unique {x : H p} {j k : TreeN} {b c : Bool}
    (hb : FirstLabel p g x j b) (hc : FirstLabel p g x k c) : j = k ∧ b = c := by
    obtain ⟨u,hu,ub⟩ := hb
    obtain ⟨v,hv,vc⟩ := hc
    obtain ⟨he,rfl⟩ := unique p g hu hv
    exact ⟨he,single_unique ub vc⟩

theorem oldest_label_iff (h : g.arity = o) (v : R × R) (hv : Lit (channel v))
    (xs : List (R × R)) (f n j : TreeN) (b : Bool) :
    FirstLabel p g (Rds p g f (T p g (s (s o)) (xs ++ [v])) n) j b ↔
        j = length xs + n ∧ Single (channel v) b := by
    have hu := first_contact p g h Lit (fun e => e ⟨rfl,rfl⟩) v hv xs
    have ht := (forever p g h Lit f _ _ n _).mpr hu
    constructor
    · rintro ⟨u,he,hb⟩
      obtain ⟨ej,ev⟩ := unique p g he ht
      rw [ev] at hb
      exact ⟨ej,hb⟩
    · rintro ⟨rfl,hb⟩
      exact ⟨_,ht,hb⟩

theorem one_origin_two_records (h : g.arity = o) (b : Bool) (f n : TreeN) :
    let x := Rds p g f (history p g [!b,b]) n
    FirstLabel p g x (s n) b ∧
    (∀ i c, FirstLabel p g x i c → i = s n ∧ c = b) ∧
    (∀ c, omegaHaarCompletion_reminimize p (ffDRPRegisterCut g c) x ≠ omegaHaarCompletion_zero p) := by
    have hu : Lit (channel (pulse b)) := by
        intro he
        cases b
        · exact TreeR.zero_ne_one he.1.symm
        · exact TreeR.zero_ne_one he.2.symm
    have hs : Single (channel (pulse b)) b := by
        cases b <;> exact ⟨Ne.symm TreeR.zero_ne_one,rfl⟩
    have hn : length [pulse (!b)] + n = s n := by
        change s o + n = _
        rw [TreeN.succ_add,TreeN.zero_add]
    have hf := (oldest_label_iff p g h (pulse b) hu [pulse (!b)] f n (s n) b).mpr ⟨hn.symm,hs⟩
    refine ⟨hf,fun i c hi => joint_unique p g hi hf,fun c => ?_⟩
    apply (lane_iff p g h [!b,b] c f n).mpr
    cases c <;> cases b <;> decide

theorem tie_never_single (h : g.arity = o) (a d : R) (ha : a ≠ 𝟘) (hd : d ≠ 𝟘)
    (xs : List (R × R)) (f n j : TreeN) (b : Bool) :
    ¬ FirstLabel p g (Rds p g f (T p g (s (s o)) (xs ++ [(a,d)])) n) j b := by
    have hu : Lit (channel (a,d)) := fun e => ha e.1
    intro he
    have hv := ((oldest_label_iff p g h _ hu xs f n j b).mp he).2.2
    cases b
    · exact hd hv
    · exact ha hv

def exchange (z : Bool → TreeN → R) : Bool → TreeN → R := fun b => z (!b)

theorem no_symmetric_choice (h : g.arity = o) (xs : List R) (choose : (Bool → TreeN → R) → Bool) :
    let z := D p g (T p g (s (s o)) (xs.map (fun a => (a,a))))
    choose (exchange z) ≠ !(choose z) := by
    intro z
    have he : exchange z = z := by
        funext b i
        change D p g _ (!b) i = D p g _ b i
        rw [read_all p g h,read_all p g h]
        induction xs generalizing i with
        | nil => rfl
        | cons a xs ih =>
            cases i with
            | nil => cases b <;> rfl
            | cons c i => exact ih i
    rw [he]
    cases choose z <;> decide

end LocalStar.Rootless.MemoryOrigin
