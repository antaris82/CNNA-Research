import Phase3_0212.C105Budget
import Phase3_0212.C103Ledger
import Phase3_0099.RankFamilyBridge
import Phase3_0104.BinaryAtoms
-- CL-105 (claim e857e0ff1e844777a4b49880232c1709): accepted candidate file candidates/CL-105/e857e0ff1e844777a4b49880232c1709/C105Deficit.lean, body verbatim; integrated as native module Phase3_0212.C105Deficit; intra-candidate import lines renamed to integrated module names.

open CSR CRing TField TOField TreeR ListOps

namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "R" => TreeR QStar

def c105Half : QStar := eps (TreeN.succ TreeN.zero)

def c105DeficitMargin (k : TreeN) : QStar := c105Half + -inv (r249P k)

theorem c105_half_twice : c105Half + c105Half = 𝟙 := by
    unfold c105Half
    rw [eps_succ_add,eps_zero]

theorem c105_half_inverse_binary : c105Half = inv (r249P TreeN.zero) := rfl

theorem c105_P_pos (k : TreeN) : (𝟘 : QStar) < r249P k :=
    natCast_pos (TreeN.zero_lt_succ _)

theorem c105_M_pos (k : TreeN) : (𝟘 : QStar) < r249M k :=
    natCast_pos (TreeN.zero_lt_succ _)

theorem c105_P_succ_M (k : TreeN) : r249P k = r249M k + 𝟙 := by
    change (natCast (UnitChild.only :: TreeN.succ k) : QStar) = natCast (TreeN.succ k) + 𝟙
    rw [natCast_cons,add_comm]

theorem c105_M_atLeast_one (k : TreeN) : (𝟙 : QStar) ≤ r249M k := by
    change (𝟙 : QStar) ≤ natCast (UnitChild.only :: k)
    rw [natCast_cons]
    exact le_add_of_nonneg_right (natCast_le (TreeN.zero_le k))

theorem c105_margin_positive (k : TreeN) (hk : TreeN.PathLT TreeN.zero k) :
    𝟘 < c105DeficitMargin k := by
    have hp : r249P TreeN.zero < r249P k :=
        natCast_lt (TreeN.PathLT.succ_lt UnitChild.only UnitChild.only (TreeN.PathLT.succ_lt UnitChild.only UnitChild.only hk))
    have hh := inv_lt_inv (c105_P_pos TreeN.zero) hp
    rw [← c105_half_inverse_binary] at hh
    unfold c105DeficitMargin
    have h := TOField.add_lt_add_right (-inv (r249P k)) hh
    rw [add_neg_cancel] at h
    exact h

theorem c105_margin_binary_zero : c105DeficitMargin TreeN.zero = 𝟘 := by
    rw [c105DeficitMargin,c105_half_inverse_binary,add_neg_cancel]

theorem c105_self_ratio (k : TreeN) :
    r249M k * inv (r249P k) = c105Half + c105DeficitMargin k := by
    have hm : r249M k * inv (r249P k) + inv (r249P k) = 𝟙 := by
        calc
            _ = r249M k * inv (r249P k) + 𝟙 * inv (r249P k) := by rw [one_mul]
            _ = _ := by
                rw [← right_distrib,← c105_P_succ_M,mul_inv_cancel' (LocalStar.ne_zero_of_pos (c105_P_pos k))]
    have h := congrArg (fun z : QStar => z + -inv (r249P k)) hm
    rw [add_assoc,add_neg_cancel,add_zero] at h
    rw [h,c105DeficitMargin,← add_assoc,c105_half_twice]

theorem c105_other_ratio_le (k : TreeN) :
    inv (r249M k) * inv (r249P k) ≤ inv (r249P k) := by
    have hm := inv_le_inv (zero_lt_one (K := QStar)) (c105_M_atLeast_one k)
    rw [inv_one] at hm
    have h := mul_le_mul_of_nonneg_right (le_of_lt (inv_pos (c105_P_pos k))) hm
    rwa [one_mul] at h

theorem c105_other_ratio_margin (k : TreeN) :
    inv (r249M k) * inv (r249P k) + c105DeficitMargin k ≤ c105Half := by
    calc
        _ ≤ inv (r249P k) + c105DeficitMargin k :=
            TOField.add_le_add_right (c105DeficitMargin k) (c105_other_ratio_le k)
        _ = _ := by
            unfold c105DeficitMargin
            rw [add_comm c105Half,← add_assoc,add_neg_cancel,zero_add]

def c105ColumnWeight (o : N) (k : TreeN) (j i : Child (r248Arity k)) : R :=
    c103Weight o k (ffMCSibV o k j) i

theorem c105_column_pair (o : N) (k : TreeN) (j i : Child (r248Arity k)) :
    omegaHaarCompletion_pair o (ffMCSibV o k j) (ffMCSibV o k i) =
        ofQ (r249Amplitude k j i.idx) := by
    change omegaHaarCompletion_pair o (r249Eval o k [] j) (r249Eval o k [] i) = _
    rw [← p3cw_eta_root o k i,← p3cw_eta_root o k j,p3cw_eta_root_pair]

theorem c105_column_selected (o : N) (k : TreeN) (j : Child (r248Arity k)) :
    c105ColumnWeight o k j j = ofQ (r249M k * inv (r249P k)) := by
    unfold c105ColumnWeight c103Weight
    rw [c105_column_pair,r249_amp_selected,ofQ_one,one_mul,mul_one]

theorem c105_column_other (o : N) (k : TreeN) (j i : Child (r248Arity k)) (h : i ≠ j) :
    c105ColumnWeight o k j i = ofQ (inv (r249M k) * inv (r249P k)) := by
    unfold c105ColumnWeight c103Weight
    rw [c105_column_pair,r249_amp_other k j i h,← ofQ_mul,← ofQ_mul,neg_mul_neg]
    apply congrArg ofQ
    let m := r249M k
    let p := inv (r249P k)
    change (m*p)*(inv m*inv m) = _
    calc
        _ = ((m*p)*inv m)*inv m := (mul_assoc (m*p) (inv m) (inv m)).symm
        _ = ((m*inv m)*p)*inv m := by rw [mul_assoc m p (inv m),mul_comm p (inv m),← mul_assoc m (inv m) p]
        _ = _ := by
            rw [mul_inv_cancel' (LocalStar.ne_zero_of_pos (c105_M_pos k)),one_mul,mul_comm]

theorem c105_selected_above (o : N) (k : TreeN) (j : Child (r248Arity k))
    {a e : QStar} (he : e < c105DeficitMargin k)
    (h : RClose (c105ColumnWeight o k j j) (ofQ a) e) :
    c105Half < a := by
    have hh := h.1
    rw [c105_column_selected,c105_self_ratio,← ofQ_add] at hh
    have hq := le_of_ofQ_le hh
    have ha := TOField.add_lt_add_left c105Half he
    have ht := TOField.lt_of_lt_of_le ha hq
    have hz := TOField.add_lt_add_right (-e) ht
    rw [add_assoc,add_neg_cancel,add_zero,add_assoc,add_neg_cancel,add_zero] at hz
    exact hz

theorem c105_other_below (o : N) (k : TreeN) (j i : Child (r248Arity k)) (hi : i ≠ j)
    {a e : QStar} (he : e < c105DeficitMargin k)
    (h : RClose (c105ColumnWeight o k j i) (ofQ a) e) :
    a < c105Half := by
    have hh := h.2
    rw [c105_column_other o k j i hi,← ofQ_add] at hh
    have hq := le_of_ofQ_le hh
    have hlt := TOField.add_lt_add_left (inv (r249M k) * inv (r249P k)) he
    exact TOField.lt_of_le_of_lt hq (TOField.lt_of_lt_of_le hlt (c105_other_ratio_margin k))

def c105DeficitScan (k : TreeN) (a : Child (r248Arity k) → QStar) : Option (Child (r248Arity k)) :=
    ffEWFirstAbove a c105Half (Child.enum (r248Arity k))

theorem c105_deficit_scan_eq (o : N) (k : TreeN) (j : Child (r248Arity k))
    (a : Child (r248Arity k) → QStar) {e : QStar} (he : e < c105DeficitMargin k)
    (h : ∀ i, RClose (c105ColumnWeight o k j i) (ofQ (a i)) e) :
    c105DeficitScan k a = some j := by
    cases hs : c105DeficitScan k a with
    | none =>
        have hn := ff_ew_first_above_none a c105Half (Child.enum (r248Arity k)) hs j
          (Child.mem_enum (r248Arity k) j)
        exact (hn (c105_selected_above o k j he (h j))).elim
    | some i =>
        have hw := (ff_ew_first_above_some a c105Half (Child.enum (r248Arity k)) i hs).2
        by_cases hi : i = j
        · rw [hi]
        · exact ((TOField.not_lt_of_le (TOField.le_of_lt (c105_other_below o k j i hi he (h i)))) hw).elim

theorem c105_binary_column_tie (o : N) (j i : Child (r248Arity TreeN.zero)) :
    c105ColumnWeight o TreeN.zero j i = ofQ c105Half := by
    by_cases h : i = j
    · subst i
      rw [c105_column_selected]
      change ofQ ((𝟙 : QStar)*inv (r249P TreeN.zero)) = _
      rw [one_mul,c105_half_inverse_binary]
    · rw [c105_column_other o TreeN.zero j i h]
      change ofQ (inv (𝟙 : QStar)*inv (r249P TreeN.zero)) = _
      rw [inv_one,one_mul,c105_half_inverse_binary]

theorem c105_binary_columns_indistinguishable (o : N) :
    p3daBinaryChild ≠ cnnaBinaryOne ∧
      c105ColumnWeight o TreeN.zero p3daBinaryChild = c105ColumnWeight o TreeN.zero cnnaBinaryOne := by
    constructor
    · intro h
      have he := congrArg Child.idx h
      change TreeN.zero = TreeN.one at he
      contradiction
    · funext i
      rw [c105_binary_column_tie,c105_binary_column_tie]


theorem c105_margin_scaled (k : TreeN) :
    (r249P k + r249P k) * c105DeficitMargin k =
      r249P k + -(𝟙 + 𝟙) := by
    let p := r249P k
    have hp : p * inv p = 𝟙 := mul_inv_cancel' (LocalStar.ne_zero_of_pos (c105_P_pos k))
    have h₁ : (p+p)*c105Half = p := by
        rw [right_distrib,← left_distrib,c105_half_twice,mul_one]
    have h₂ : (p+p)*inv p = 𝟙+𝟙 := by
        rw [right_distrib,hp]
    change (p+p)*(c105Half + -inv p) = p + -(𝟙+𝟙)
    rw [left_distrib,mul_neg,h₁,h₂]

theorem c105_margin_fraction (k : TreeN) :
    c105DeficitMargin k = (r249P k + -(𝟙+𝟙)) * inv (r249P k + r249P k) := by
    let p := r249P k
    have hp : (𝟘 : QStar) < p+p := by
        have h := TOField.add_lt_add_of_lt_of_le (c105_P_pos k) (TOField.le_of_lt (c105_P_pos k))
        rwa [add_zero] at h
    apply TField.mul_left_cancel' (LocalStar.ne_zero_of_pos hp)
    rw [c105_margin_scaled]
    rw [mul_comm (r249P k + -(𝟙+𝟙)) (inv (p+p)),← mul_assoc,
        mul_inv_cancel' (LocalStar.ne_zero_of_pos hp),one_mul]

theorem c105_binary_scan_none :
    c105DeficitScan TreeN.zero (fun _ => c105Half) = none :=
    ff_ew_first_above_none_of_forall _ _ _ (fun _ _ => TOField.lt_irrefl _)

def c105ExactBoundaryTable (k : TreeN) (j : Child (r248Arity k)) (i : Child (r248Arity k)) : QStar :=
    if i = j then c105Half else inv (r249M k) * inv (r249P k)

theorem c105_boundary_table_admissible (o : N) (k : TreeN) (hk : TreeN.PathLT TreeN.zero k)
    (j i : Child (r248Arity k)) :
    RClose (c105ColumnWeight o k j i) (ofQ (c105ExactBoundaryTable k j i)) (c105DeficitMargin k) := by
    have hp := ofQ_le_ofQ (le_of_lt (c105_margin_positive k hk))
    rw [ofQ_zero] at hp
    by_cases h : i = j
    · subst i
      rw [c105ExactBoundaryTable,ite_eq_left rfl,c105_column_selected,c105_self_ratio,ofQ_add]
      refine ⟨TreeR.le_refl _,?_⟩
      have hh := TreeR.add_le_add (TreeR.le_refl (ofQ c105Half)) hp
      rw [add_zero] at hh
      exact TreeR.le_trans hh (by
        have h' := TreeR.add_le_add (TreeR.le_refl (ofQ c105Half + ofQ (c105DeficitMargin k))) hp
        rwa [add_zero] at h')
    · rw [c105ExactBoundaryTable,ite_eq_right h,c105_column_other o k j i h]
      have h' := TreeR.add_le_add (TreeR.le_refl (ofQ (inv (r249M k) * inv (r249P k)))) hp
      rw [add_zero] at h'
      exact ⟨h',h'⟩

theorem c105_boundary_table_fails (k : TreeN) (hk : TreeN.PathLT TreeN.zero k)
    (j : Child (r248Arity k)) : c105DeficitScan k (c105ExactBoundaryTable k j) = none := by
    apply ff_ew_first_above_none_of_forall
    intro i _
    by_cases h : i = j
    · rw [c105ExactBoundaryTable,ite_eq_left h]
      exact TOField.lt_irrefl _
    · rw [c105ExactBoundaryTable,ite_eq_right h]
      have he := TOField.le_add_of_nonneg_right (x := inv (r249M k) * inv (r249P k))
        (le_of_lt (c105_margin_positive k hk))
      exact TOField.not_lt_of_le (TOField.le_trans he (c105_other_ratio_margin k))

end LocalStar.Rootless
