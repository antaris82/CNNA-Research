import Phase3_0148.GenesisResponseOrder
import Rootless_Global.G45ComputedConfluentGeodesic

open CSR CRing ListOps

namespace LocalStar.Rootless



local notation "N" => OmegaNode TreeN.zero
local notation "S" => omegaStep TreeN.zero

def p3wlLocalAddress : N → TreeZ × Word TreeN
  | .spine z => (z,[])
  | .side z c _ w => (z,w ++ [c])

theorem p3wl_decode_node (v : N) :
    omegaDescend TreeN.zero (.spine (p3wlLocalAddress v).1) (p3wlLocalAddress v).2 = v := by
  cases v with
  | spine z => rfl
  | side z c hc w =>
    change omegaDescend TreeN.zero (.spine z) (w ++ [c]) = _
    rw [omega_descend_append_one]
    have hs : S (.spine z) c = .side z c hc [] := by
      change (if h : c = TreeN.zero then OmegaNode.spine (z+TreeZ.oneZ)
        else OmegaNode.side z c h []) = _
      rw [dite_eq_right hc]
    rw [hs,p3sel_side_descend_base,List.append_nil]

def p3wlBound (q : TreeN) (w : Word TreeN) : Prop :=
  ∀ c : TreeN, c ∈ w → TreeN.PathLT c q

theorem p3wl_bound_stage (w : Word TreeN) : p3wlBound (r248Arity (p3goWordStage w)) w := by
  induction w with
  | nil => intro c hc; cases hc
  | cons c w ih =>
    let b := p3goWordStage w
    let d := b+c
    have hbd : TreeN.PathLE (r248Arity b) (r248Arity d) :=
      TreeN.PathLE.succ_le _ _ (TreeN.PathLE.succ_le _ _ (TreeN.le_add b c))
    have hcd : TreeN.PathLT c (r248Arity d) :=
      TreeN.lt_succ_of_le (TreeN.le_trans (TreeN.le_add_left c b) (TreeN.le_succ d))
    intro a ha
    rcases List.mem_cons.mp ha with h | h
    · exact h.symm ▸ hcd
    · exact TreeN.lt_of_lt_of_le (ih a h) hbd

def p3wlLift (q : TreeN) : (w : Word TreeN) → p3wlBound q w → Word (Child q)
  | [], _ => []
  | c::w, h => ⟨c,h c List.mem_cons_self⟩ :: p3wlLift q w (fun a ha => h a (List.mem_cons_of_mem _ ha))

theorem p3wl_lift_erases (q : TreeN) (w : Word TreeN) (h : p3wlBound q w) :
    ArityEmbedding.wordOmega (p3wlLift q w h) = w := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    change c :: ArityEmbedding.wordOmega (p3wlLift q w _) = c::w
    exact congrArg (List.cons c) (ih _)

def p3wlCompile (w : Word TreeN) : Word (Child (r248Arity (p3goWordStage w))) :=
  p3wlLift _ w (p3wl_bound_stage w)

theorem p3wl_compile_node (u : N) (w : Word TreeN) :
    omegaSelectedWordNode TreeN.zero u (p3wlCompile w) = omegaDescend TreeN.zero u w := by
  unfold omegaSelectedWordNode p3wlCompile
  rw [p3wl_lift_erases]

structure P3wlFork (α : Type) where
  stem : List α
  left : List α
  right : List α

def p3wlPeel {α : Type} [DecidableEq α] : List α → List α → P3wlFork α
  | [], t => ⟨[],[],t⟩
  | a::s, [] => ⟨[],a::s,[]⟩
  | a::s, b::t =>
      if a=b then
        let z := p3wlPeel s t
        ⟨a::z.stem,z.left,z.right⟩
      else ⟨[],a::s,b::t⟩

def p3wlSeparated {α : Type} : List α → List α → Prop
  | [], _ => True
  | _::_, [] => True
  | a::_, b::_ => a ≠ b

theorem p3wl_peel_spec {α : Type} [DecidableEq α] (s t : List α) :
    let z := p3wlPeel s t
    s = z.stem ++ z.left ∧ t = z.stem ++ z.right ∧ p3wlSeparated z.left z.right := by
  induction s generalizing t with
  | nil => exact ⟨rfl,rfl,True.intro⟩
  | cons a s ih =>
    cases t with
    | nil => exact ⟨rfl,rfl,True.intro⟩
    | cons b t =>
      by_cases h : a=b
      · subst b
        rw [p3wlPeel,ite_eq_left rfl]
        obtain ⟨h₁,h₂,h₃⟩ := ih t
        exact ⟨congrArg (List.cons a) h₁,congrArg (List.cons a) h₂,h₃⟩
      · simp only [p3wlPeel,ite_eq_right h,List.nil_append]
        exact ⟨True.intro,True.intro,h⟩

theorem p3wl_shared_prefix_max {α : Type} [DecidableEq α] (s t q l r : List α)
    (hs : s = q++l) (ht : t = q++r) :
    ∃ tail, (p3wlPeel s t).stem = q++tail := by
  induction q generalizing s t with
  | nil => exact ⟨_,rfl⟩
  | cons a q ih =>
    subst s
    subst t
    have ⟨d,hd⟩ := ih (q++l) (q++r) rfl rfl
    refine ⟨d,?_⟩
    change (p3wlPeel (a::(q++l)) (a::(q++r))).stem = a::(q++d)
    rw [p3wlPeel,ite_eq_left rfl]
    exact congrArg (List.cons a) hd

def p3wlForkWords {α : Type} [DecidableEq α] (s t : Word α) : P3wlFork α :=
  let z := p3wlPeel s.reverse t.reverse
  ⟨z.stem.reverse,z.left.reverse,z.right.reverse⟩

theorem p3wl_fork_words_spec {α : Type} [DecidableEq α] (s t : Word α) :
    let z := p3wlForkWords s t
    s = z.left ++ z.stem ∧ t = z.right ++ z.stem ∧
      p3wlSeparated z.left.reverse z.right.reverse := by
  have ⟨hl,hr,hf⟩ := p3wl_peel_spec s.reverse t.reverse
  unfold p3wlForkWords
  constructor
  · have hh := congrArg List.reverse hl
    rw [List.reverse_reverse,List.reverse_append] at hh
    exact hh
  · constructor
    · have hh := congrArg List.reverse hr
      rw [List.reverse_reverse,List.reverse_append] at hh
      exact hh
    · rw [List.reverse_reverse,List.reverse_reverse]
      exact hf

theorem p3wl_fork_words_max {α : Type} [DecidableEq α] (s t q l r : Word α)
    (hs : s=l++q) (ht : t=r++q) :
    ∃ tail, (p3wlForkWords s t).stem = tail++q := by
  have he := congrArg List.reverse hs
  have hf := congrArg List.reverse ht
  rw [List.reverse_append] at he hf
  obtain ⟨d,hd⟩ := p3wl_shared_prefix_max s.reverse t.reverse q.reverse l.reverse r.reverse he hf
  refine ⟨d.reverse,?_⟩
  have hg := congrArg List.reverse hd
  rw [List.reverse_append,List.reverse_reverse] at hg
  exact hg

def p3wlUpLabels (v : N) : TreeN → Word TreeN
  | [] => []
  | _::n => omegaIncoming TreeN.zero v :: p3wlUpLabels (omegaParent TreeN.zero v) n

theorem p3wl_up_labels_decode (v : N) (n : TreeN) :
    omegaDescend TreeN.zero (omegaParentIter TreeN.zero v n) (p3wlUpLabels v n) = v := by
  induction n generalizing v with
  | nil => rfl
  | cons c n ih =>
    cases c
    change S (omegaDescend TreeN.zero (omegaParentIter TreeN.zero v (TreeN.succ n))
      (p3wlUpLabels (omegaParent TreeN.zero v) n)) (omegaIncoming TreeN.zero v) = v
    rw [← omegaParentIter_start_parent,ih,omegaStep_parent]

structure P3wlLocalArms (u v : N) where
  meet : N
  left : Word TreeN
  right : Word TreeN
  leftCorrect : omegaDescend TreeN.zero meet left = u
  rightCorrect : omegaDescend TreeN.zero meet right = v
  meetLowest : ∀ a : N, OmegaInCone TreeN.zero a u → OmegaInCone TreeN.zero a v →
    OmegaInCone TreeN.zero a meet

def p3wlLocalArms (u v : N) : P3wlLocalArms u v := by
  let c := omegaComputedConfluentPath u v
  exact ⟨c.meet,p3wlUpLabels u c.leftLength,p3wlUpLabels v c.rightLength,
    c.leftAt ▸ p3wl_up_labels_decode u c.leftLength,
    c.rightAt ▸ p3wl_up_labels_decode v c.rightLength,c.minimal⟩

def p3wlJointStage (s t : Word TreeN) : TreeN := p3goWordStage (s++t)

def p3wlJointLeft (s t : Word TreeN) : Word (Child (r248Arity (p3wlJointStage s t))) := by
  exact p3wlLift (r248Arity (p3wlJointStage s t)) s
    (fun c h => p3wl_bound_stage (s++t) c (List.mem_append.mpr (Or.inl h)))

def p3wlJointRight (s t : Word TreeN) : Word (Child (r248Arity (p3wlJointStage s t))) :=
  p3wlLift _ t (fun c h => p3wl_bound_stage (s++t) c (List.mem_append.mpr (Or.inr h)))

theorem p3wl_joint_left_erases (s t : Word TreeN) :
    ArityEmbedding.wordOmega (p3wlJointLeft s t) = s := p3wl_lift_erases _ _ _

theorem p3wl_joint_right_erases (s t : Word TreeN) :
    ArityEmbedding.wordOmega (p3wlJointRight s t) = t := p3wl_lift_erases _ _ _

end LocalStar.Rootless
#print axioms LocalStar.Rootless.p3wl_decode_node
#print axioms LocalStar.Rootless.p3wl_bound_stage
#print axioms LocalStar.Rootless.p3wl_lift_erases
#print axioms LocalStar.Rootless.p3wl_compile_node
#print axioms LocalStar.Rootless.p3wl_peel_spec
#print axioms LocalStar.Rootless.p3wl_shared_prefix_max
#print axioms LocalStar.Rootless.p3wl_fork_words_spec
#print axioms LocalStar.Rootless.p3wl_fork_words_max
#print axioms LocalStar.Rootless.p3wl_up_labels_decode
#print axioms LocalStar.Rootless.p3wl_joint_left_erases
#print axioms LocalStar.Rootless.p3wl_joint_right_erases
