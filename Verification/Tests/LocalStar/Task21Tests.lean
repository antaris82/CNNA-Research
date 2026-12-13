module

public import LocalStar.TwoStarFreeResp

@[expose] public section

/-!
# Task 21 — kernel-checked controls T1–T12 for `K3_eq_freeResp`

Concrete instances (arities one, two and four; root and nonroot parent addresses) of the universal
identification `K3_eq_freeResp`.  They are regression evidence and do not replace the universal
theorem.
-/

open CSR CRing TField TOField FinSum ListOps
open LocalStar.Ground (Terminals)

namespace LocalStar.Task21Tests

open FTree

/-! ## Alphabets -/

abbrev three : TreeN := TreeN.succ TreeN.two
abbrev four : TreeN := TreeN.succ three

def h0 : Child four := ⟨TreeN.zero, by decide⟩
def h1 : Child four := ⟨TreeN.one, by decide⟩
def h2 : Child four := ⟨TreeN.two, by decide⟩
def h3 : Child four := ⟨three, by decide⟩

def u1 : Child TreeN.one := ⟨TreeN.zero, by decide⟩
def d0 : Child TreeN.two := ⟨TreeN.zero, by decide⟩
def d1 : Child TreeN.two := ⟨TreeN.one, by decide⟩

theorem natCast_four_ne_one : natCast (K := QStar) four ≠ 𝟙 := by
  intro h
  have e : 𝟙 + natCast (K := QStar) three = 𝟙 + 𝟘 := by rw [add_zero]; exact h
  exact natCast_succ_ne_zero TreeN.two (add_left_cancel e)

/-- General child–child diagonal of the free response: `1 − 1/(b+1)`. -/
theorem freeResp_child_diag {b : TreeN} (v : Word (Child b)) (c d : Child b) :
    freeResp (nbrTerminals v c) (d :: c :: v) (d :: c :: v) =
      𝟙 + -inv (natCast (K := QStar) (TreeN.succ b)) := by
  have h := K3_eq_freeResp v c (x := UV.right d) (y := UV.right d) trivial trivial
  rw [K3_right_row, K2_right_right, delta_self, pivot_eq] at h
  exact h.symm

/-! ## T1. Arity one (root parent `v = []`) -/

/-- T1/T4/T10: at `b = 1`, `v = []`, the parent–parent entry of `K3` equals the free response. -/
theorem t1_eq : K3 u1 UV.left UV.left = freeResp (nbrTerminals [] u1) [] [] :=
  K3_eq_freeResp [] u1 trivial trivial

/-- T1/T6: parent diagonal `1 − 1/2`. -/
theorem t1_parent_diag :
    freeResp (nbrTerminals ([] : Word (Child TreeN.one)) u1) [] [] =
      𝟙 + -inv (natCast (K := QStar) TreeN.two) :=
  freeResp_nbr_parent_diag [] u1

/-- T1/T7: parent–child entry `−1/2`. -/
theorem t1_parent_child :
    freeResp (nbrTerminals ([] : Word (Child TreeN.one)) u1) [] [u1, u1] =
      -inv (natCast (K := QStar) TreeN.two) :=
  freeResp_nbr_offdiag [] u1 (x := UV.left) (y := UV.right u1) trivial trivial (fun e => nomatch e)

/-- T1/T11: at `b = 1` the `K₂` principal block already equals `K3` (no pendant leaf). -/
theorem t1_block_free : K2 u1 UV.left UV.left = K3 u1 UV.left UV.left := by
  rw [K3_left_left_eq, natCast_one, add_neg_cancel, neg_zero, add_zero]

/-! ## T2. Arity two (nonroot parent `v = [d1]`) -/

/-- T2/T5/T10: child–child off-diagonal entry at a nonroot parent. -/
theorem t2_eq : K3 d0 (UV.right d0) (UV.right d1) =
    freeResp (nbrTerminals [d1] d0) [d0, d0, d1] [d1, d0, d1] :=
  K3_eq_freeResp [d1] d0 trivial trivial

/-- T2/T9: distinct children coupled by `−1/3`. -/
theorem t2_offdiag :
    freeResp (nbrTerminals [d1] d0) [d0, d0, d1] [d1, d0, d1] =
      -inv (natCast (K := QStar) three) :=
  freeResp_nbr_offdiag [d1] d0 (x := UV.right d0) (y := UV.right d1) trivial trivial
    (fun e => nomatch e)

/-- T2/T8: child diagonal `1 − 1/3`. -/
theorem t2_child_diag :
    freeResp (nbrTerminals [d1] d0) [d1, d0, d1] [d1, d0, d1] =
      𝟙 + -inv (natCast (K := QStar) three) :=
  freeResp_child_diag [d1] d0 d1

/-! ## T3. Arity four (root and nonroot parents) -/

/-- T3/T4/T10: root parent, child–child entry. -/
theorem t3_root_eq : K3 h1 (UV.right h0) (UV.right h3) =
    freeResp (nbrTerminals [] h1) [h0, h1] [h3, h1] :=
  K3_eq_freeResp [] h1 trivial trivial

/-- T3/T9: the induced `K₅` coupling `−1/5` on the five-neighbour family. -/
theorem t3_offdiag :
    freeResp (nbrTerminals [] h1) [h0, h1] [h3, h1] = -inv (natCast (K := QStar) (TreeN.succ four)) :=
  freeResp_nbr_offdiag [] h1 (x := UV.right h0) (y := UV.right h3) trivial trivial
    (fun e => nomatch e)

/-- T3/T5/T7/T10: nonroot parent `v = [h2, h0]`, parent–child entry. -/
theorem t3_nonroot_eq : K3 h1 UV.left (UV.right h2) =
    freeResp (nbrTerminals [h2, h0] h1) [h2, h0] [h2, h1, h2, h0] :=
  K3_eq_freeResp [h2, h0] h1 trivial trivial

theorem t3_parent_child :
    freeResp (nbrTerminals [h2, h0] h1) [h2, h0] [h2, h1, h2, h0] =
      -inv (natCast (K := QStar) (TreeN.succ four)) :=
  freeResp_nbr_offdiag [h2, h0] h1 (x := UV.left) (y := UV.right h2) trivial trivial
    (fun e => nomatch e)

/-- T3/T6: parent diagonal `1 − 1/5`. -/
theorem t3_parent_diag :
    freeResp (nbrTerminals [h2, h0] h1) [h2, h0] [h2, h0] =
      𝟙 + -inv (natCast (K := QStar) (TreeN.succ four)) :=
  freeResp_nbr_parent_diag [h2, h0] h1

/-- T3/T8: child diagonal `1 − 1/5`. -/
theorem t3_child_diag :
    freeResp (nbrTerminals [] h1) [h3, h1] [h3, h1] =
      𝟙 + -inv (natCast (K := QStar) (TreeN.succ four)) :=
  freeResp_child_diag [] h1 h3

/-- C1 control: the same label entry at the root and at a nonroot parent. -/
theorem t3_address_indep :
    freeResp (nbrTerminals [] h1) [] [h2, h1] =
      freeResp (nbrTerminals [h2, h0] h1) [h2, h0] [h2, h1, h2, h0] :=
  freeResp_nbr_address_indep [] [h2, h0] h1 (x := UV.left) (y := UV.right h2) trivial trivial

/-- T11: at `b = 4` the original `K₂` principal parent entry differs from the fully reduced
`K3`, i.e. from the free response (`K₂` still retains the three pendant leaves of `v`). -/
theorem t11_K2_ne_freeResp :
    K2 h1 UV.left UV.left ≠ freeResp (nbrTerminals [h2, h0] h1) [h2, h0] [h2, h0] := by
  have e := K3_eq_freeResp [h2, h0] h1 (x := UV.left) (y := UV.left) trivial trivial
  intro h
  exact K2_block_ne_K3 h1 natCast_four_ne_one (h.trans e.symm)

/-- C5 control at `b = 4`: the five neighbour terminals are affinely independent (dimension 4). -/
theorem t3_affine_dim (v : Word (Child four)) (mu : Child four → QStar)
    (h : ∀ e, sumC four (fun d => mu d * dcoord v (d :: h1 :: v) e) = 𝟘) : ∀ d, mu d = 𝟘 :=
  freeResp_nbr_affine_indep v h1 mu h

/-! ## T12. No intermediate vertex is a terminal -/

/-- T12: the shared vertex `w = [h1]` is not a neighbour terminal. -/
theorem t12_shared : ¬ InL [h1] (nbrTerminals ([] : Word (Child four)) h1).list :=
  mid_not_terminal [] h1 h1

/-- T12: a pendant leaf `[h0]` of `v = []` is not a neighbour terminal. -/
theorem t12_pendant : ¬ InL [h0] (nbrTerminals ([] : Word (Child four)) h1).list :=
  mid_not_terminal [] h1 h0

/-- T12: the parent and the grandchildren are terminals. -/
theorem t12_members : InL ([] : Word (Child four)) (nbrTerminals [] h1).list ∧
    InL [h3, h1] (nbrTerminals [] h1).list :=
  ⟨(mem_nbrTerminals [] h1 []).mpr (Or.inl rfl), (mem_nbrTerminals [] h1 _).mpr (Or.inr ⟨h3, rfl⟩)⟩

/-- T12: the shared-vertex row of the free response vanishes, matching the zero row of `K3`
(strengthened identification on the whole union carrier). -/
theorem t12_shared_row_zero : freeResp (nbrTerminals ([] : Word (Child four)) h1) [h1] [h3, h1] = 𝟘 := by
  have e := K3_eq_freeResp_all ([] : Word (Child four)) h1 (UV.mid h1) (UV.right h3)
  rw [K3_mid_row] at e
  exact e.symm

/-- T12: a pendant-leaf column of the free response vanishes. -/
theorem t12_pendant_col_zero : freeResp (nbrTerminals ([] : Word (Child four)) h1) [] [h0] = 𝟘 := by
  have e := K3_eq_freeResp_all ([] : Word (Child four)) h1 UV.left (UV.mid h0)
  rw [K3_mid_col] at e
  exact e.symm

/-! ## Dimension obstruction control -/

/-- The chain words up to `c^4` (`b = 1`) form a duplicate-free family of five distinct words
containing the root and `c^4`. -/
theorem chain_four :
    NodupL (chainL u1 four) ∧ InL (chainW u1 four) (chainL u1 four) ∧
      InL ([] : Word (Child TreeN.one)) (chainL u1 four) :=
  ⟨chainL_nodup u1 four, chainL_head_mem u1 four, chainL_root_mem u1 four⟩

end LocalStar.Task21Tests
end
