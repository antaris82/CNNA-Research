import Phase3_0053.FiniteProjection

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

def p3bdBackWord : TreeN → OmegaNode TreeN.zero → Word TreeN
  | [], _ => []
  | _::n, v => omegaIncoming TreeN.zero v :: p3bdBackWord n (omegaParent TreeN.zero v)

theorem p3bd_backword_descend (r : OmegaNode TreeN.zero) (w : Word TreeN) :
    p3bdBackWord (Word.depth w) (omegaDescend TreeN.zero r w) = w := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    change omegaIncoming TreeN.zero (omegaStep TreeN.zero (omegaDescend TreeN.zero r w) c) ::
      p3bdBackWord (Word.depth w) (omegaParent TreeN.zero (omegaStep TreeN.zero (omegaDescend TreeN.zero r w) c)) = c::w
    rw [omegaIncoming_step,omegaParent_step,ih]

def p3bdRelativeWord (r v : OmegaNode TreeN.zero) : Word TreeN :=
  p3bdBackWord (TreeZ.absN (omegaHeight TreeN.zero v + -omegaHeight TreeN.zero r)) v

theorem p3bd_relative_word_descend (r : OmegaNode TreeN.zero) (w : Word TreeN) :
    p3bdRelativeWord r (omegaDescend TreeN.zero r w) = w := by
  unfold p3bdRelativeWord
  rw [omegaHeight_descend,add_right_comm,add_neg_cancel,zero_add,TreeZ.absN_ofN]
  exact p3bd_backword_descend r w

theorem p3bd_relative_word_spec (r v : OmegaNode TreeN.zero) :
    OmegaInCone TreeN.zero r v ↔ omegaDescend TreeN.zero r (p3bdRelativeWord r v) = v := by
  constructor
  · rintro ⟨w,hw⟩
    rw [← hw,p3bd_relative_word_descend]
  · intro h
    exact ⟨p3bdRelativeWord r v,h⟩

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "t" => omegaSelectedWordNode TreeN.zero o (x::ρ)
local notation "C" => p3bbProfileC b (x::ρ)
local notation "U" => p3fUnitIncrement o b (x::ρ)
local notation "d" => (fun i => TreeR.ofQ (p3fIncrementQ b (x::ρ) i))

def p3bdEdgeBudget (e : OmegaOrientedEdge TreeN.zero) : QStar × TreeN :=
  let w := p3bdRelativeWord t e.1
  let a : QStar := natCast (TreeN.succ (Word.depth w))*inv C
  (a*a,ArityEmbedding.bound (e.2::w))

theorem p3bd_edge_budget (e : OmegaOrientedEdge TreeN.zero) :
    𝟘 ≤ (p3bdEdgeBudget o b x ρ e).1 ∧ ∀ n, TreeN.PathLE (p3bdEdgeBudget o b x ρ e).2 n →
      r164EdgeCoord o (U n) e*r164EdgeCoord o (U n) e ≤ TreeR.ofQ (p3bdEdgeBudget o b x ρ e).1*d n := by
  let w := p3bdRelativeWord t e.1
  let a : QStar := natCast (TreeN.succ (Word.depth w))*inv C
  have ha : (𝟘 : QStar) ≤ a*a := LocalStar.mul_self_nonneg a
  constructor
  · exact ha
  · intro n hn
    letI : Decidable (OmegaInCone TreeN.zero t e.1) := omegaConeDecidable t e.1
    by_cases he : OmegaInCone TreeN.zero t e.1
    · have h := p3bc_inner_edge_weight o b x ρ w e.2 n hn
      have heq : (omegaDescend TreeN.zero t w,e.2) = e := Prod.ext ((p3bd_relative_word_spec t e.1).mp he) rfl
      rw [heq] at h
      exact h
    · rw [p3bc_outer_edge_zero o b x ρ e he n,zero_mul]
      change (𝟘 : TreeR QStar) ≤ TreeR.ofQ (a*a)*TreeR.ofQ (p3fIncrementQ b (x::ρ) n)
      rw [← TreeR.ofQ_mul,← TreeR.ofQ_zero]
      exact TreeR.ofQ_le_ofQ (TOField.mul_nonneg ha (TOField.le_of_lt (p3f_incrementQ_pos b x ρ n)))

def p3bdListBudget : List (OmegaOrientedEdge TreeN.zero) → QStar × TreeN
  | [] => (𝟘,TreeN.zero)
  | e::F => ((p3bdEdgeBudget o b x ρ e).1+(p3bdListBudget F).1,
      TreeN.maxN (p3bdEdgeBudget o b x ρ e).2 (p3bdListBudget F).2)

theorem p3bd_list_budget (F : List (OmegaOrientedEdge TreeN.zero)) :
    𝟘 ≤ (p3bdListBudget o b x ρ F).1 ∧ ∀ n, TreeN.PathLE (p3bdListBudget o b x ρ F).2 n →
      SComplex.sumRL F (fun e => r164EdgeCoord o (U n) e*r164EdgeCoord o (U n) e) ≤
      TreeR.ofQ (p3bdListBudget o b x ρ F).1*d n := by
  induction F with
  | nil =>
    constructor
    · exact TOField.le_refl _
    · intro n _
      change (𝟘 : TreeR QStar) ≤ TreeR.ofQ 𝟘*d n
      rw [TreeR.ofQ_zero,zero_mul]
      exact TreeR.le_refl _
  | cons e F ih =>
    have h := p3bd_edge_budget o b x ρ e
    constructor
    · change 𝟘 ≤ (p3bdEdgeBudget o b x ρ e).1+(p3bdListBudget o b x ρ F).1
      have hp := TOField.add_le_add h.1 ih.1
      rw [zero_add] at hp
      exact hp
    · intro n hn
      change TreeN.PathLE (TreeN.maxN (p3bdEdgeBudget o b x ρ e).2 (p3bdListBudget o b x ρ F).2) n at hn
      change r164EdgeCoord o (U n) e*r164EdgeCoord o (U n) e +
        SComplex.sumRL F (fun f => r164EdgeCoord o (U n) f*r164EdgeCoord o (U n) f) ≤
        TreeR.ofQ ((p3bdEdgeBudget o b x ρ e).1+(p3bdListBudget o b x ρ F).1)*d n
      rw [TreeR.ofQ_add,right_distrib]
      exact TreeR.add_le_add (h.2 n (TreeN.le_of_maxN_le_left hn)) (ih.2 n (TreeN.le_of_maxN_le_right hn))

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3bdBackWord
#print axioms LocalStar.Rootless.p3bd_backword_descend
#print axioms LocalStar.Rootless.p3bdRelativeWord
#print axioms LocalStar.Rootless.p3bd_relative_word_descend
#print axioms LocalStar.Rootless.p3bd_relative_word_spec
#print axioms LocalStar.Rootless.p3bdEdgeBudget
#print axioms LocalStar.Rootless.p3bd_edge_budget
#print axioms LocalStar.Rootless.p3bdListBudget
#print axioms LocalStar.Rootless.p3bd_list_budget
