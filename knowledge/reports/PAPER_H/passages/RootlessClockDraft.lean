import Rootless_F0_A0.PrimitiveOmegaCore

open CSR CRing
namespace LocalStar.Rootless.RootlessClock

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "S" => omegaStep o
local notation "P" => omegaParent o
local notation "Z" => TreeZ.ofN

theorem no_first_stage (T : N → TreeN) (h : ∀ u c, TreeN.PathLT (T u) (T (S u c))) :
    False := by
    have low : ∀ k : TreeN, ∀ u, TreeN.PathLE k (T u) := by
      intro k
      induction k with
      | nil => exact fun u => TreeN.zero_le (T u)
      | cons c k ih =>
        cases c
        intro u
        have hp := h (P u) (omegaIncoming o u)
        rw [omegaStep_parent] at hp
        exact TreeN.succ_le_of_lt (TreeN.lt_of_le_of_lt (ih (P u)) hp)
    let v : N := .spine TreeZ.zeroZ
    exact TreeN.lt_irrefl _ (TreeN.lt_of_succ_le (low (s (T v)) v))

def obeys (w : TreeN → TreeN) (T : N → TreeZ) : Prop :=
    ∀ u c, T (S u c) = T u + Z (w c)

def cost (w : TreeN → TreeN) : Word TreeN → TreeZ
  | [] => 𝟘
  | c :: v => cost w v + Z (w c)

def clock (w : TreeN → TreeN) : N → TreeZ
  | .spine z => z * Z (w o)
  | .side z c _ v => (z * Z (w o) + Z (w c)) + cost w v

theorem clock_step (w : TreeN → TreeN) : obeys w (clock w) := by
    intro u c
    cases u with
    | spine z =>
      by_cases h : c = o
      · subst c
        rw [omegaStep,dite_eq_left (Eq.refl o),clock,clock,right_distrib]
        exact congrArg (fun y => z * Z (w o) + y) (one_mul _)
      · rw [omegaStep,dite_eq_right h,clock,clock,cost,add_zero]
    | side z d hd v =>
      rw [omegaStep,clock,clock,cost,← add_assoc]

theorem anchored (w : TreeN → TreeN) (T V : N → TreeZ)
    (ht : obeys w T) (hv : obeys w V) (a : N) (ha : T a = V a) : T = V := by
    have same : ∀ {u v : N}, OmegaReach o u v → (T u = V u ↔ T v = V v) := by
      intro u v h
      induction h with
      | refl => exact Iff.rfl
      | forward u c =>
        rw [ht u c,hv u c]
        exact ⟨fun h0 => congrArg (fun x => x + Z (w c)) h0,fun h1 => add_right_cancel h1⟩
      | reverse _ ih => exact ih.symm
      | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    exact funext (fun u => (same (omega_primitive_connected a u)).mp ha)

theorem shift (w : TreeN → TreeN) (T V : N → TreeZ)
    (ht : obeys w T) (hv : obeys w V) (a : N) :
    T = fun u => (T a + -V a) + V u := by
    apply anchored w T _ ht _ a
    · rw [add_assoc,neg_add_cancel,add_zero]
    · intro u c
      change (T a + -V a) + V (S u c) = (T a + -V a) + V u + Z (w c)
      rw [hv u c,← add_assoc]

theorem classify (w : TreeN → TreeN) (T : N → TreeZ) (h : obeys w T) (a : N) :
    T = fun u => (T a + -clock w a) + clock w u :=
    shift w T (clock w) h (clock_step w) a

theorem uniform (T : N → TreeZ) (h : obeys (fun _ => TreeN.one) T) (a : N) :
    T = fun u => (T a + -omegaHeight o a) + omegaHeight o u :=
    shift (fun _ => TreeN.one) T (omegaHeight o) h (omegaHeight_step o) a

theorem exchange_collision (w : TreeN → TreeN) (T : N → TreeZ) (h : obeys w T)
    (u : N) (c d : TreeN) (hn : c ≠ d) :
    S (S u c) d ≠ S (S u d) c ∧ T (S (S u c) d) = T (S (S u d) c) := by
    refine ⟨fun he => hn (omega_child_edge_unique o he).2.symm,?_⟩
    rw [h _ d,h _ c,h _ c,h _ d,add_assoc,add_assoc,add_comm (Z (w c))]

def earlier (x y : TreeZ) : Prop := ∃ k : TreeN, y = x + Z (s k)

theorem asymmetry (x y : TreeZ) (h : earlier x y) : ¬ earlier y x := by
    obtain ⟨k,hk⟩ := h
    rintro ⟨l,hl⟩
    rw [hk,add_assoc,← TreeZ.ofN_add] at hl
    have hz : Z (s k + s l) = 𝟘 := add_left_cancel (a := x) (hl.symm.trans (add_zero _).symm)
    exact TreeZ.ofN_ne_zero (TreeN.lt_of_lt_of_le (TreeN.zero_lt_succ k) (TreeN.le_add _ _)) hz

def ranked (w : TreeN → TreeN) : Prop :=
    w o = TreeN.one ∧ (∀ c, TreeN.PathLT o (w c)) ∧
      ∀ c d, TreeN.PathLT c d → TreeN.PathLT (w c) (w d)

theorem preserves (w : TreeN → TreeN) (hw : ranked w) (T : N → TreeZ) (h : obeys w T) :
    (∀ u c, earlier (T u) (T (S u c))) ∧
    (∀ u c d, TreeN.PathLT c d → earlier (T (S u c)) (T (S u d))) := by
    constructor
    · intro u c
      obtain ⟨k,hk⟩ := TreeN.exists_of_lt (hw.2.1 c)
      exact ⟨k,by rw [h u c,hk,TreeN.zero_add]⟩
    · intro u c d hcd
      obtain ⟨k,hk⟩ := TreeN.exists_of_lt (hw.2.2 c d hcd)
      exact ⟨k,by rw [h u c,h u d,hk,TreeZ.ofN_add,add_assoc]⟩

def narrow (c : TreeN) : TreeN := s c
def wide (c : TreeN) : TreeN := s ((c + c) + c)

theorem narrow_ranked : ranked narrow :=
    ⟨rfl,TreeN.zero_lt_succ,fun _ _ h => TreeN.PathLT.succ_lt _ _ h⟩

theorem wide_ranked : ranked wide := by
    refine ⟨rfl,fun _ => TreeN.zero_lt_succ _,?_⟩
    intro c d h
    have h₁ := TreeN.lt_trans (TreeN.add_lt_add_right c h) (TreeN.add_lt_add_left d h)
    have h₂ := TreeN.lt_trans (TreeN.add_lt_add_right c h₁) (TreeN.add_lt_add_left (d+d) h)
    exact TreeN.PathLT.succ_lt _ _ h₂

def tip (u : N) := S (S (S u o) o) o

theorem opposite (u : N) :
    earlier (clock narrow (S u TreeN.one)) (clock narrow (tip u)) ∧
    earlier (clock wide (tip u)) (clock wide (S u TreeN.one)) := by
    unfold tip
    constructor
    · refine ⟨o,?_⟩
      rw [clock_step narrow _ o,clock_step narrow _ o,clock_step narrow _ o,
        clock_step narrow _ TreeN.one,add_assoc,add_assoc,add_assoc]
      rfl
    · refine ⟨o,?_⟩
      rw [clock_step wide _ o,clock_step wide _ o,clock_step wide _ o,
        clock_step wide _ TreeN.one,add_assoc,add_assoc,add_assoc]
      rfl

end LocalStar.Rootless.RootlessClock
