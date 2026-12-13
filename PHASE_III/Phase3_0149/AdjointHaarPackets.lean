import Phase3_0149.AdjointComplementResponse

open CSR CRing TreeR ListOps
namespace LocalStar.Rootless




local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "W" => R248Word
local notation "P" => omegaHaarCompletion_reminimize
local notation "A" => OmegaHaarAnchorIndex.mk
local notation "S" => omegaStep TreeN.zero
local notation "ip" => omegaHaarCompletion_pair
local notation "ad" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "Z" => omegaHaarCompletion_zero

structure P3hpTerm (b : TreeN) where
  word : W b
  amp : TreeN → QStar
  balanced : FinSum.sumC (r248Arity b) (fun c => amp c.idx) = 𝟘

def p3hpAt (u : N) {b : TreeN} (t : P3hpTerm b) : H u := r249Block u b t.word t.amp

def p3hpPut {b : TreeN} (c : Child (r248Arity b)) (t : P3hpTerm b) : P3hpTerm b :=
  ⟨p3awPut c t.word,t.amp,t.balanced⟩

def p3hpTake {b : TreeN} (c : Child (r248Arity b)) (t : P3hpTerm b) : Option (P3hpTerm b) :=
  (p3awTake c t.word).map (fun w => ⟨w,t.amp,t.balanced⟩)

def p3hpEval (u : N) {b : TreeN} : List (P3hpTerm b) → H u
  | [] => Z u
  | t::ts => ad u (p3hpAt u t) (p3hpEval u ts)

def p3hpPush {b : TreeN} (c : Child (r248Arity b)) (ws : List (P3hpTerm b)) : List (P3hpTerm b) :=
  ws.map (p3hpPut c)

def p3hpPull {b : TreeN} (c : Child (r248Arity b)) : List (P3hpTerm b) → List (P3hpTerm b)
  | [] => []
  | t::ts => match p3hpTake c t with
    | none => p3hpPull c ts
    | some q => q :: p3hpPull c ts

theorem p3hp_put_in_actual_child (u : N) {b : TreeN} (c : Child (r248Arity b)) (t : P3hpTerm b) :
    P u (A (S u c.idx) b) (p3hpAt u (p3hpPut c t)) = p3hpAt u (p3hpPut c t) := by
  unfold p3hpAt p3hpPut p3awPut
  change P u (r249Deep u b b [c]) (r249Block u b (t.word ++ [c]) t.amp) =
    r249Block u b (t.word ++ [c]) t.amp
  rw [← p3wl_appL_eq_append]
  exact r249_block_below_fixed _ _ _ (TreeN.le_refl _) _ _ _ t.balanced

theorem p3hp_taking_same {b : TreeN} (c : Child (r248Arity b)) (t : P3hpTerm b) :
    p3hpTake c (p3hpPut c t) = some t := by
  unfold p3hpTake p3hpPut
  dsimp only
  rw [p3aw_take_put_same]
  cases t
  rfl

theorem p3hp_taking_other {b : TreeN} (c d : Child (r248Arity b)) (t : P3hpTerm b)
    (h : d ≠ c) : p3hpTake c (p3hpPut d t) = none := by
  unfold p3hpTake p3hpPut
  dsimp only
  rw [p3aw_take_put_other _ _ _ h]
  rfl

theorem p3hp_terminal_adj (u : N) {b : TreeN} (c : Child (r248Arity b)) (t r : P3hpTerm b) :
    ip u (p3hpAt u (p3hpPut c t)) (p3hpAt u r) =
      match p3hpTake c r with
      | none => 𝟘
      | some q => ip u (p3hpAt u t) (p3hpAt u q) := by
  unfold p3hpTake p3hpAt p3hpPut
  dsimp only
  cases h : p3awTake c r.word with
  | none =>
    have hn : p3awPut c t.word ≠ r.word := by
      intro he
      have hh := (p3aw_take_exact c r.word t.word).mpr he.symm
      rw [h] at hh
      cases hh
    exact r249_block_pair_distinct u b _ _ _ _ t.balanced r.balanced hn
  | some v =>
    have he := (p3aw_take_exact c r.word v).mp h
    change ip u (r249Block u b (p3awPut c t.word) t.amp) (r249Block u b r.word r.amp) =
      ip u (r249Block u b t.word t.amp) (r249Block u b v r.amp)
    rw [he]
    by_cases htv : t.word = v
    · rw [htv,r249_block_pair_same _ _ _ _ _ t.balanced r.balanced,
        r249_block_pair_same _ _ _ _ _ t.balanced r.balanced]
    · have hne : p3awPut c t.word ≠ p3awPut c v := by
        intro h'
        have hh := congrArg (p3awTake c) h'
        rw [p3aw_take_put_same,p3aw_take_put_same] at hh
        exact htv (Option.some.inj hh)
      rw [r249_block_pair_distinct _ _ _ _ _ _ t.balanced r.balanced hne,
        r249_block_pair_distinct _ _ _ _ _ _ t.balanced r.balanced htv]

theorem p3hp_single_adj (u : N) {b : TreeN} (c : Child (r248Arity b)) (t : P3hpTerm b)
    (rs : List (P3hpTerm b)) :
    ip u (p3hpAt u (p3hpPut c t)) (p3hpEval u rs) = ip u (p3hpAt u t) (p3hpEval u (p3hpPull c rs)) := by
  induction rs with
  | nil => rw [p3hpEval,p3hpPull,p3hpEval,omegaHaarCompletion_pair_zero_right,omegaHaarCompletion_pair_zero_right]
  | cons r rs ih =>
    rw [p3hpEval,omegaHaarCompletion_pair_add_right,p3hp_terminal_adj,p3hpPull,ih]
    cases p3hpTake c r with
    | none => rw [zero_add]
    | some q => rw [p3hpEval,omegaHaarCompletion_pair_add_right]

theorem p3hp_packet_adj (u : N) {b : TreeN} (c : Child (r248Arity b)) (ts rs : List (P3hpTerm b)) :
    ip u (p3hpEval u (p3hpPush c ts)) (p3hpEval u rs) =
      ip u (p3hpEval u ts) (p3hpEval u (p3hpPull c rs)) := by
  induction ts with
  | nil =>
    change ip u (Z u) (p3hpEval u rs) = ip u (Z u) (p3hpEval u (p3hpPull c rs))
    rw [omegaHaarCompletion_pair_zero_left,omegaHaarCompletion_pair_zero_left]
  | cons t ts ih =>
    change ip u (ad u (p3hpAt u (p3hpPut c t)) (p3hpEval u (p3hpPush c ts))) (p3hpEval u rs) =
      ip u (ad u (p3hpAt u t) (p3hpEval u ts)) (p3hpEval u (p3hpPull c rs))
    rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_left,p3hp_single_adj,ih]

theorem p3hp_pull_push {b : TreeN} (c : Child (r248Arity b)) (ts : List (P3hpTerm b)) :
    p3hpPull c (p3hpPush c ts) = ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change (match p3hpTake c (p3hpPut c t) with
      | none => p3hpPull c (p3hpPush c ts)
      | some q => q::p3hpPull c (p3hpPush c ts)) = _
    rw [p3hp_taking_same]
    exact congrArg (List.cons t) ih

theorem p3hp_push_pair (u : N) {b : TreeN} (c : Child (r248Arity b)) (ts rs : List (P3hpTerm b)) :
    ip u (p3hpEval u (p3hpPush c ts)) (p3hpEval u (p3hpPush c rs)) =
      ip u (p3hpEval u ts) (p3hpEval u rs) := by
  rw [p3hp_packet_adj,p3hp_pull_push]

theorem p3hp_pushes_orthogonal (u : N) {b : TreeN} (c d : Child (r248Arity b))
    (h : d ≠ c) (ts rs : List (P3hpTerm b)) :
    ip u (p3hpEval u (p3hpPush c ts)) (p3hpEval u (p3hpPush d rs)) = 𝟘 := by
  have he : p3hpPull c (p3hpPush d rs) = [] := by
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      change (match p3hpTake c (p3hpPut d r) with
        | none => p3hpPull c (p3hpPush d rs)
        | some q => q::p3hpPull c (p3hpPush d rs)) = _
      rw [p3hp_taking_other _ _ _ h]
      exact ih
  rw [p3hp_packet_adj,he,p3hpEval,omegaHaarCompletion_pair_zero_right]

theorem p3hp_take_then_put_actual (u : N) {b : TreeN} (c : Child (r248Arity b)) (t : P3hpTerm b) :
    P u (A (S u c.idx) b) (p3hpAt u t) =
      match p3hpTake c t with
      | none => Z u
      | some q => p3hpAt u (p3hpPut c q) := by
  unfold p3hpTake
  cases h : p3awTake c t.word with
  | none =>
    change P u (A (S u c.idx) b) (r249Block u b t.word t.amp) = Z u
    rcases r228_word_empty_or_suffix t.word with he | ⟨v,d,he⟩
    · rw [he]
      exact p3net_root_detail_child_zero u b c _ t.balanced
    · have hne : c.idx ≠ d.idx := by
        intro hh
        have hdc : d = c := Child.ext hh.symm
        have hw : t.word = p3awPut c v := by
          unfold p3awPut
          rw [he,hdc,p3wl_appL_eq_append]
        have h' := (p3aw_take_exact c t.word v).mpr hw
        rw [h] at h'
        cases h'
      have hf := r249_block_below_fixed u b b (TreeN.le_refl _) [d] v t.amp t.balanced
      change P u (A (S u d.idx) b) (r249Block u b (appL v [d]) t.amp) = _ at hf
      rw [he,← hf]
      exact p3net_child_cross_zero u u b c.idx d.idx hne _
  | some v =>
    change P u (A (S u c.idx) b) (p3hpAt u t) =
      r249Block u b (p3awPut c v) t.amp
    let r : P3hpTerm b := ⟨v,t.amp,t.balanced⟩
    have hh : p3hpAt u t = p3hpAt u (p3hpPut c r) := by
      change r249Block u b t.word t.amp = r249Block u b (p3awPut c v) t.amp
      rw [(p3aw_take_exact c t.word v).mp h]
    rw [hh,p3hp_put_in_actual_child]
    rfl

theorem p3hp_project_packet (u : N) {b : TreeN} (c : Child (r248Arity b)) (ts : List (P3hpTerm b)) :
    P u (A (S u c.idx) b) (p3hpEval u ts) = p3hpEval u (p3hpPush c (p3hpPull c ts)) := by
  induction ts with
  | nil => exact omegaHaarCompletion_reminimize_zero _ _
  | cons t ts ih =>
    rw [p3hpEval,omegaHaarCompletion_reminimize_add,ih,p3hp_take_then_put_actual,p3hpPull]
    cases p3hpTake c t with
    | none => rw [omegaHaarCompletion_zero_add]
    | some q => rfl

theorem p3hp_push_eq_iff (u : N) {b : TreeN} (c : Child (r248Arity b)) (ts rs : List (P3hpTerm b)) :
    p3hpEval u (p3hpPush c ts) = p3hpEval u (p3hpPush c rs) ↔ p3hpEval u ts = p3hpEval u rs := by
  let xx := p3hpEval u (p3hpPush c ts)
  let yy := p3hpEval u (p3hpPush c rs)
  let a := p3hpEval u ts
  let b' := p3hpEval u rs
  have he : ip u (D u xx yy) (D u xx yy) = ip u (D u a b') (D u a b') := by
    simp only [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right]
    unfold xx yy a b'
    simp only [p3hp_push_pair]
  exact ((omegaHaarCompletion_difference_zero_iff _ _ _).symm.trans
    ((omegaHaarCompletion_pair_definite _ _).symm.trans
      ((Iff.of_eq (congrArg (fun t => t = 𝟘) he)).trans
        ((omegaHaarCompletion_pair_definite _ _).trans (omegaHaarCompletion_difference_zero_iff _ _ _)))))

theorem p3hp_pull_respects_eval (u : N) {b : TreeN} (c : Child (r248Arity b))
    (ts rs : List (P3hpTerm b)) (h : p3hpEval u ts = p3hpEval u rs) :
    p3hpEval u (p3hpPull c ts) = p3hpEval u (p3hpPull c rs) := by
  apply (p3hp_push_eq_iff u c _ _).mp
  rw [← p3hp_project_packet,← p3hp_project_packet,h]

theorem p3hp_packet_parent_fixed (u : N) {b : TreeN} (ts : List (P3hpTerm b)) :
    P u (A u b) (p3hpEval u ts) = p3hpEval u ts := by
  induction ts with
  | nil => exact omegaHaarCompletion_reminimize_zero _ _
  | cons t ts ih =>
    rw [p3hpEval,omegaHaarCompletion_reminimize_add,ih]
    unfold p3hpAt
    rw [r228_block_fixed]

theorem p3hp_kernel_is_child_dark (u : N) {b : TreeN} (c : Child (r248Arity b)) (ts : List (P3hpTerm b)) :
    p3hpEval u (p3hpPull c ts) = Z u ↔ P u (A (S u c.idx) b) (p3hpEval u ts) = Z u := by
  have he := p3hp_push_eq_iff u c (p3hpPull c ts) []
  change (p3hpEval u (p3hpPush c (p3hpPull c ts)) = Z u ↔ p3hpEval u (p3hpPull c ts) = Z u) at he
  rw [← p3hp_project_packet] at he
  exact he.symm

theorem p3hp_common_kernel_is_core (u : N) {b : TreeN} (ts : List (P3hpTerm b)) :
    (∀ c : Child (r248Arity b), p3hpEval u (p3hpPull c ts) = Z u) ↔
      p3netNodeCore u u b (p3hpEval u ts) = p3hpEval u ts := by
  rw [p3net_node_core_iff]
  exact ⟨fun h => ⟨p3hp_packet_parent_fixed u ts,fun c => (p3hp_kernel_is_child_dark u c ts).mp (h c)⟩,
    fun h c => (p3hp_kernel_is_child_dark u c ts).mpr (h.2 c)⟩

end LocalStar.Rootless
#print axioms LocalStar.Rootless.p3hp_put_in_actual_child
#print axioms LocalStar.Rootless.p3hp_taking_same
#print axioms LocalStar.Rootless.p3hp_taking_other
#print axioms LocalStar.Rootless.p3hp_terminal_adj
#print axioms LocalStar.Rootless.p3hp_single_adj
#print axioms LocalStar.Rootless.p3hp_packet_adj
#print axioms LocalStar.Rootless.p3hp_pull_push
#print axioms LocalStar.Rootless.p3hp_push_pair
#print axioms LocalStar.Rootless.p3hp_pushes_orthogonal
#print axioms LocalStar.Rootless.p3hp_take_then_put_actual
#print axioms LocalStar.Rootless.p3hp_project_packet
#print axioms LocalStar.Rootless.p3hp_push_eq_iff
#print axioms LocalStar.Rootless.p3hp_pull_respects_eval
#print axioms LocalStar.Rootless.p3hp_packet_parent_fixed
#print axioms LocalStar.Rootless.p3hp_kernel_is_child_dark
#print axioms LocalStar.Rootless.p3hp_common_kernel_is_core
