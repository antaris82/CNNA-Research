import Phase3_0116.ResidualEscape

set_option maxRecDepth 3000
set_option maxHeartbeats 1500000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

def cnnaBankWord {b : TreeN} (i j : Child (r248Arity b)) : TreeN → R248Word b
  | [] => [j]
  | _ :: n => appL (cnnaBankWord i j n) [i]

private theorem bank_disjoint_aux (b d : TreeN) (i j : Child (r248Arity b))
    (hne : i.idx ≠ j.idx) (r : OmegaNode TreeN.zero) (n m : TreeN) (hnm : TreeN.PathLT n m) :
    r185AnchorDisjoint ⟨omegaSelectedWordNode TreeN.zero r (cnnaBankWord i j n),d⟩
      ⟨omegaSelectedWordNode TreeN.zero r (cnnaBankWord i j m),d⟩ := by
  induction n generalizing m r with
  | nil =>
    cases m with
    | nil => exact (TreeN.lt_irrefl _ hnm).elim
    | cons t m =>
      cases t
      have hpath := omegaSelectedWordNode_appL TreeN.zero r (cnnaBankWord i j m) [i]
      have hRebase : omegaSelectedWordNode TreeN.zero r (cnnaBankWord i j (UnitChild.only :: m)) =
          omegaSelectedWordNode TreeN.zero (omegaStep TreeN.zero r i.idx) (cnnaBankWord i j m) := hpath
      rw [hRebase]
      apply cnna111_disjoint_descendant_anchors _ _ r j.idx i.idx (fun h => hne h.symm)
      · exact ⟨[],rfl⟩
      · exact ⟨ArityEmbedding.wordOmega (cnnaBankWord i j m),rfl⟩
  | cons t n ih =>
    cases t
    cases m with
    | nil => exact (TreeN.not_lt_zero _ hnm).elim
    | cons z m =>
      cases z
      have h1 : omegaSelectedWordNode TreeN.zero r (cnnaBankWord i j (UnitChild.only :: n)) =
          omegaSelectedWordNode TreeN.zero (omegaStep TreeN.zero r i.idx) (cnnaBankWord i j n) :=
        omegaSelectedWordNode_appL _ _ _ _
      have h2 : omegaSelectedWordNode TreeN.zero r (cnnaBankWord i j (UnitChild.only :: m)) =
          omegaSelectedWordNode TreeN.zero (omegaStep TreeN.zero r i.idx) (cnnaBankWord i j m) :=
        omegaSelectedWordNode_appL _ _ _ _
      rw [h1,h2]
      have hh : TreeN.PathLT n m := by
        cases hnm with
        | succ_lt _ _ h => exact h
      exact ih (omegaStep TreeN.zero r i.idx) m hh

theorem cnna_bank_disjoint (o : OmegaNode TreeN.zero) (b d : TreeN) (c i j : Child (r248Arity b))
    (hne : i.idx ≠ j.idx) (n m : TreeN) (hnm : TreeN.PathLT n m) :
    r185AnchorDisjoint ⟨cnnaEscapeRoot o b c (cnnaBankWord i j n),d⟩
      ⟨cnnaEscapeRoot o b c (cnnaBankWord i j m),d⟩ := by
  unfold cnnaEscapeRoot
  rw [omegaSelectedWordNode_appL,omegaSelectedWordNode_appL]
  exact bank_disjoint_aux b d i j hne _ n m hnm

def cnnaBankMode (o : OmegaNode TreeN.zero) (b d : TreeN) (h : TreeN.PathLE b d)
    (c e i j : Child (r248Arity b)) (n : TreeN) : OmegaHaarNamedEnergyCompletion o :=
  cnna113ResidualAt o (cnnaEscapeRoot o b c (cnnaBankWord i j n)) b d h e

theorem cnna_bank_mode_pair_zero (o : OmegaNode TreeN.zero) (b d : TreeN) (h : TreeN.PathLE b d)
    (c e i j : Child (r248Arity b)) (hne : i.idx ≠ j.idx) (n m : TreeN) (hnm : TreeN.PathLT n m) :
    omegaHaarCompletion_pair o (cnnaBankMode o b d h c e i j n) (cnnaBankMode o b d h c e i j m) = 𝟘 := by
  unfold cnnaBankMode
  exact cnna111_disjoint_fixed_pair o _ _ (cnna_bank_disjoint o b d c i j hne n m hnm) _ _
    (cnna113_residual_at_fixed o _ b d h e) (cnna113_residual_at_fixed o _ b d h e)

def cnnaEscapeHistory (o : OmegaNode TreeN.zero) (b d : TreeN) (c e i j : Child (r248Arity b)) :
    TreeN → R181ResponseExpr
  | [] => .unit
  | _ :: n => .product (cnnaEscapeStep o b d c e (cnnaBankWord i j (TreeN.succ n)) (cnnaBankWord i j (TreeN.succ (TreeN.succ n))))
      (cnnaEscapeHistory o b d c e i j n)

theorem cnna_escape_history_actual (o : OmegaNode TreeN.zero) (b d : TreeN)
    (h : TreeN.PathLT b d) (c e i j : Child (r248Arity b)) (hne : i.idx ≠ j.idx) (n : TreeN) :
    let a := cnnaBankMode o b d (TreeN.le_of_lt h) c e i j TreeN.zero
    let m := cnnaBankMode o b d (TreeN.le_of_lt h) c e i j
    let T := r181ResponseEval o (cnnaEscapeHistory o b d c e i j n)
    T a = a ∧ T (m TreeN.one) = m (TreeN.succ n) ∧
      (∀ x y, omegaHaarCompletion_pair o (T x) (T y) = omegaHaarCompletion_pair o x y) := by
  dsimp only
  let m := cnnaBankMode o b d (TreeN.le_of_lt h) c e i j
  let B := omegaHaarCompletion_pair o
  induction n with
  | nil =>
    exact ⟨rfl,rfl,fun _ _ => rfl⟩
  | cons t n ih =>
    cases t
    let F := r181ResponseEval o (cnnaEscapeHistory o b d c e i j n)
    let T := r181ResponseEval o (cnnaEscapeStep o b d c e (cnnaBankWord i j (TreeN.succ n)) (cnnaBankWord i j (TreeN.succ (TreeN.succ n))))
    have hh := cnna_escape_step_actual o b d h c e (cnnaBankWord i j (TreeN.succ n)) (cnnaBankWord i j (TreeN.succ (TreeN.succ n)))
      (cnna_bank_disjoint o b d c i j hne _ _ (TreeN.lt_succ_self _))
    change (∀ x y, B (T x) (T y) = B x y) ∧ T (m (TreeN.succ n)) = m (TreeN.succ (TreeN.succ n)) ∧
      T (m (TreeN.succ (TreeN.succ n))) = m (TreeN.succ n) ∧ (∀ x, B (m (TreeN.succ n)) x = 𝟘 → B (m (TreeN.succ (TreeN.succ n))) x = 𝟘 → T x = x) at hh
    change F (m TreeN.zero) = m TreeN.zero ∧ F (m TreeN.one) = m (TreeN.succ n) ∧ (∀ x y, B (F x) (F y) = B x y) at ih
    change T (F (m TreeN.zero)) = m TreeN.zero ∧ T (F (m TreeN.one)) = m (TreeN.succ (TreeN.succ n)) ∧ (∀ x y, B (T (F x)) (T (F y)) = B x y)
    refine ⟨?_,?_,?_⟩
    · rw [ih.1]
      apply hh.2.2.2
      · change omegaHaarCompletion_pair o (m (TreeN.succ n)) (m TreeN.zero) = 𝟘
        rw [omegaHaarCompletion_pair_comm]
        exact cnna_bank_mode_pair_zero o b d (TreeN.le_of_lt h) c e i j hne _ _ (TreeN.zero_lt_succ _)
      · change omegaHaarCompletion_pair o (m (TreeN.succ (TreeN.succ n))) (m TreeN.zero) = 𝟘
        rw [omegaHaarCompletion_pair_comm]
        exact cnna_bank_mode_pair_zero o b d (TreeN.le_of_lt h) c e i j hne _ _ (TreeN.zero_lt_succ _)
    · rw [ih.2.1,hh.2.1]
    · intro x y
      rw [hh.1,ih.2.2]

theorem cnna_bank_mode_norm (o : OmegaNode TreeN.zero) (b d : TreeN) (h : TreeN.PathLE b d)
    (c e i j : Child (r248Arity b)) (n : TreeN) :
    let a := cnnaBankMode o b d h c e i j n
    omegaHaarCompletion_pair o a a = TreeR.ofQ (cnnaEscapeNorm b d) :=
  cnna113_residual_at_norm o _ b d h e

theorem cnna_escape_fixed_cone_readout (o : OmegaNode TreeN.zero) (b d : TreeN) (h : TreeN.PathLE b d)
    (c e i j : Child (r248Arity b)) (hne : i.idx ≠ j.idx) (n : TreeN)
    (X : R181ResponseAlgebra o)
    (hx : r185RegionAlgebra o (r185ConeRegion ⟨cnnaEscapeRoot o b c (cnnaBankWord i j TreeN.zero),d⟩) X)
    (k : TreeR QStar) :
    let a := cnnaBankMode o b d h c e i j TreeN.zero
    let v := cnnaBankMode o b d h c e i j (TreeN.succ n)
    cnna113CoherentRead o a v k X = cnna113MixtureRead o a v k X := by
  dsimp only
  exact cnna113_split_readout o _ _ (cnna_bank_disjoint o b d c i j hne _ _ (TreeN.zero_lt_succ n))
    _ _ (cnna113_residual_at_fixed o _ b d h e) (cnna113_residual_at_fixed o _ b d h e)
    X (r185RegionAlgebra_mono o _ _ (fun _ hz => Or.inl hz) X hx) k

theorem cnna_escape_recovery_readout (o : OmegaNode TreeN.zero) (b d : TreeN) (h : TreeN.PathLT b d)
    (c e i j : Child (r248Arity b)) (hne : i.idx ≠ j.idx) (n : TreeN)
    (k : TreeR QStar) (hk : k * (TreeR.ofQ (cnnaEscapeNorm b d) + TreeR.ofQ (cnnaEscapeNorm b d)) = 𝟙) :
    let a := cnnaBankMode o b d (TreeN.le_of_lt h) c e i j TreeN.zero
    let v := cnnaBankMode o b d (TreeN.le_of_lt h) c e i j (TreeN.succ n)
    let X := r181AlgebraClass o (cnnaEscapeStep o b d c e (cnnaBankWord i j TreeN.zero) (cnnaBankWord i j (TreeN.succ n)))
    cnna113CoherentRead o a v k X = 𝟙 ∧ cnna113MixtureRead o a v k X = 𝟘 := by
  dsimp only
  let l := TreeN.le_of_lt h
  let a := cnnaBankMode o b d l c e i j TreeN.zero
  let v := cnnaBankMode o b d l c e i j (TreeN.succ n)
  have he := cnna_escape_step_actual o b d h c e (cnnaBankWord i j TreeN.zero) (cnnaBankWord i j (TreeN.succ n))
    (cnna_bank_disjoint o b d c i j hne _ _ (TreeN.zero_lt_succ n))
  have hk' : k * (omegaHaarCompletion_pair o a a + omegaHaarCompletion_pair o v v) = 𝟙 := by
    change k * (omegaHaarCompletion_pair o (cnnaBankMode o b d l c e i j TreeN.zero) (cnnaBankMode o b d l c e i j TreeN.zero) +
      omegaHaarCompletion_pair o (cnnaBankMode o b d l c e i j (TreeN.succ n)) (cnnaBankMode o b d l c e i j (TreeN.succ n))) = 𝟙
    rw [cnna_bank_mode_norm,cnna_bank_mode_norm,hk]
  exact cnna113_swap_reads o a v k _ hk'
    (cnna_bank_mode_pair_zero o b d l c e i j hne _ _ (TreeN.zero_lt_succ n)) he.2.1 he.2.2.1

theorem cnna_escape_tail_fixes_earlier (o : OmegaNode TreeN.zero) (b d : TreeN) (h : TreeN.PathLT b d)
    (c e i j : Child (r248Arity b)) (hne : i.idx ≠ j.idx) (k n : TreeN) (hkn : TreeN.PathLT k (TreeN.succ n)) :
    let m := cnnaBankMode o b d (TreeN.le_of_lt h) c e i j
    r181ResponseEval o (cnnaEscapeStep o b d c e (cnnaBankWord i j (TreeN.succ n)) (cnnaBankWord i j (TreeN.succ (TreeN.succ n))))
      (m k) = m k := by
  dsimp only
  let l := TreeN.le_of_lt h
  let m := cnnaBankMode o b d l c e i j
  have he := cnna_escape_step_actual o b d h c e (cnnaBankWord i j (TreeN.succ n)) (cnnaBankWord i j (TreeN.succ (TreeN.succ n)))
    (cnna_bank_disjoint o b d c i j hne _ _ (TreeN.lt_succ_self _))
  apply he.2.2.2 (m k)
  · change omegaHaarCompletion_pair o (m (TreeN.succ n)) (m k) = 𝟘
    rw [omegaHaarCompletion_pair_comm]
    exact cnna_bank_mode_pair_zero o b d l c e i j hne k (TreeN.succ n) hkn
  · change omegaHaarCompletion_pair o (m (TreeN.succ (TreeN.succ n))) (m k) = 𝟘
    rw [omegaHaarCompletion_pair_comm]
    exact cnna_bank_mode_pair_zero o b d l c e i j hne k (TreeN.succ (TreeN.succ n)) (TreeN.lt_trans hkn (TreeN.lt_succ_self _))

theorem cnna_escape_tail_no_return_coordinate (o : OmegaNode TreeN.zero) (b d : TreeN) (h : TreeN.PathLT b d)
    (c e i j : Child (r248Arity b)) (hne : i.idx ≠ j.idx) (k n : TreeN) (hkn : TreeN.PathLT k (TreeN.succ n))
    (u : OmegaHaarNamedEnergyCompletion o) :
    let a := cnnaBankMode o b d (TreeN.le_of_lt h) c e i j k
    let T := r181ResponseEval o (cnnaEscapeStep o b d c e (cnnaBankWord i j (TreeN.succ n)) (cnnaBankWord i j (TreeN.succ (TreeN.succ n))))
    omegaHaarCompletion_pair o a (T u) = omegaHaarCompletion_pair o a u := by
  dsimp only
  let a := cnnaBankMode o b d (TreeN.le_of_lt h) c e i j k
  let T := r181ResponseEval o (cnnaEscapeStep o b d c e (cnnaBankWord i j (TreeN.succ n)) (cnnaBankWord i j (TreeN.succ (TreeN.succ n))))
  have ht : T a = a := cnna_escape_tail_fixes_earlier o b d h c e i j hne k n hkn
  have he := cnna_escape_step_actual o b d h c e (cnnaBankWord i j (TreeN.succ n)) (cnnaBankWord i j (TreeN.succ (TreeN.succ n)))
    (cnna_bank_disjoint o b d c i j hne _ _ (TreeN.lt_succ_self _))
  have hh : omegaHaarCompletion_pair o (T a) (T u) = omegaHaarCompletion_pair o a u := he.1 a u
  rw [ht] at hh
  exact hh

end LocalStar.Rootless

#print axioms LocalStar.Rootless.cnnaBankWord
#print axioms LocalStar.Rootless.cnna_bank_disjoint
#print axioms LocalStar.Rootless.cnnaBankMode
#print axioms LocalStar.Rootless.cnna_bank_mode_pair_zero
#print axioms LocalStar.Rootless.cnnaEscapeHistory
#print axioms LocalStar.Rootless.cnna_escape_history_actual

#print axioms LocalStar.Rootless.cnna_bank_mode_norm
#print axioms LocalStar.Rootless.cnna_escape_fixed_cone_readout
#print axioms LocalStar.Rootless.cnna_escape_recovery_readout

#print axioms LocalStar.Rootless.cnna_escape_tail_fixes_earlier


#print axioms LocalStar.Rootless.cnna_escape_tail_no_return_coordinate
