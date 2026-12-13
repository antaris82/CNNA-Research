module

public import LocalStar.ComplexStructure
public import LocalStar.Duality
public import LocalStar.LocalHistory

@[expose] public section

/-!
# Task 11 — historical duality, longitudinal/transverse data and complex structures (D8)

For distinct children `i ≠ j` of a fixed center, the two mandatory histories
`H_{ij} : ∅ → {i} → {i,j}` and `H_{ji} : ∅ → {j} → {i,j}` have the same endpoint and the same
final symmetric response (and hence the same final response pairing), but:

* their **historical alternating forms** `ω_C(u,v) = ⟨u, C v⟩` (with `C = C_last`) are opposite
  and nonzero on the full labelled carrier (`hist_skewForm_opposite`, `hist_skewForm_ne`); the
  forms are **degenerate** on the full carrier (constants lie in the kernel,
  `hist_skewForm_degenerate`), so no symplectic structure on the full carrier is claimed;
* their **longitudinal–transverse couplings** `a = ltA(comp C)` are opposite and nonzero
  (`hist_ltA_opposite`, `hist_ltA_nonzero`), and so are their **transverse components**
  `S = ttS(comp C)` (`hist_ttS_opposite`);
* the compressed commutators `J_{ij} = comp C_last(H_{ij})` and `J_{ji}` are both **complex
  structures** on the coordinate plane `span{e_i, e_j}` (`histJ_sq_ij`, `histJ_sq_ji`), are
  opposite (`histJ_opposite`), are **distinct** (`histJ_ne`), carry opposite orientation values
  `J(e_i)_j = ±1` (`histJ_orient`, `histJ_orient_rev`), and are **conjugate** under the transposition
  of `i` and `j` (`histJ_conj`).  The orientation is therefore not canonical: it is a fixed-address
  datum that is exchanged by relabelling.
* In the center-eliminated family every historical commutator vanishes (`cseqP_zero`), so no
  historical complex structure exists there (existing `no_complex_PP`).
-/

open CSR CRing TField TOField FinSum

namespace LocalStar

variable {b : TreeN}

/-- The compressed last commutator `J_{ij} = comp [R_{i,j}, R_i]` of the history `H_{ij}`. -/
def histJ (i j : Child b) : COp b := comp (comm (respR (pairSel i j)) (respR (single i)))

/-- `J_{ij}` is the compression of the last commutator of `H_{ij}` (at any center). -/
theorem histJ_eq_last (v : Word (Child b)) (i j l m : Child b) :
    histJ i j l m = (twoHist v i j).lastComm (LV.leaf l) (LV.leaf m) := rfl

/-- `J_{ij}² = −I` on the coordinate plane `span{e_i, e_j}`. -/
theorem histJ_sq_ij {i j : Child b} (hij : i ≠ j) (x : CV b)
    (hx : ∀ l, l ≠ i → l ≠ j → x l = 𝟘) (l : Child b) :
    cact (histJ i j) (cact (histJ i j) x) l = -x l :=
  mandatory_complex_plane hij x hx l

/-- `J_{ji}² = −I` on the same coordinate plane. -/
theorem histJ_sq_ji {i j : Child b} (hij : i ≠ j) (x : CV b)
    (hx : ∀ l, l ≠ i → l ≠ j → x l = 𝟘) (l : Child b) :
    cact (histJ j i) (cact (histJ j i) x) l = -x l :=
  mandatory_complex_plane (fun e => hij e.symm) x (fun l h1 h2 => hx l h2 h1) l

/-- **Opposite complex structures**: `J_{ji} = −J_{ij}`. -/
theorem histJ_opposite {i j : Child b} (hij : i ≠ j) (l m : Child b) :
    histJ j i l m = -histJ i j l m :=
  two_child_last_opposite [] (fun e => hij e.symm) (LV.leaf l) (LV.leaf m)

theorem pairSel_right (i j : Child b) : pairSel i j j = true := by
  show (single i j || single j j) = true
  rw [single_self]
  cases single i j <;> rfl

/-- **Orientation value**: `⟨e_j, J_{ij} e_i⟩ = 1`. -/
theorem histJ_orient {i j : Child b} (hij : i ≠ j) : histJ i j j i = 𝟙 := by
  show comp (comm (respR (pairSel i j)) (respR (single i))) j i = 𝟙
  rw [comp_RR_eq]
  show ind (pairSel i j j) * ind (single i i) + -(ind (single i j) * ind (pairSel i j i)) = 𝟙
  rw [pairSel_right, single_self, single_ne (fun e => hij e.symm),
    single_sub_pairSel i j i (single_self i)]
  show (𝟙 : QStar) * 𝟙 + -(𝟘 * 𝟙) = 𝟙
  rw [mul_one, zero_mul, sub_zero']

/-- The reversed history carries the opposite orientation value: `⟨e_j, J_{ji} e_i⟩ = −1`. -/
theorem histJ_orient_rev {i j : Child b} (hij : i ≠ j) : histJ j i j i = -𝟙 := by
  rw [histJ_opposite hij, histJ_orient hij]

/-- **Distinct complex structures**: `J_{ji} ≠ J_{ij}`. -/
theorem histJ_ne {i j : Child b} (hij : i ≠ j) : histJ j i ≠ histJ i j := fun e => by
  have h1 : histJ j i j i = histJ i j j i := by rw [e]
  rw [histJ_orient_rev hij, histJ_orient hij] at h1
  exact one_ne_zero' (eq_zero_of_eq_neg h1.symm)

/-- **Conjugacy under relabelling**: `J_{ji}(σl, σm) = J_{ij}(l, m)` for the transposition `σ`. -/
theorem histJ_conj {i j : Child b} (hij : i ≠ j) (l m : Child b) :
    histJ j i (swapC i j l) (swapC i j m) = histJ i j l m :=
  two_child_last_conj [] hij (LV.leaf l) (LV.leaf m)

/-! ## Alternating forms -/

theorem skewForm_neg_op {C C' : Op b} (h : ∀ u w, C' u w = -C u w) (u v : LV b → QStar) :
    skewForm C' u v = -skewForm C u v := by
  show sumV b (fun x => u x * sumV b (fun y => C' x y * v y)) =
    -sumV b (fun x => u x * sumV b (fun y => C x y * v y))
  rw [← sumV_neg]
  refine sumV_congr fun x => ?_
  rw [← mul_neg, ← sumV_neg]
  refine congrArg (fun t => u x * t) (sumV_congr fun y => ?_)
  rw [h, neg_mul]

/-- **Opposite historical alternating forms** of the two mandatory histories. -/
theorem hist_skewForm_opposite (v : Word (Child b)) {i j : Child b} (hij : i ≠ j) (x y : LV b → QStar) :
    skewForm (twoHist v j i).lastComm x y = -skewForm (twoHist v i j).lastComm x y :=
  skewForm_neg_op (fun u w => two_child_last_opposite v (fun e => hij e.symm) u w) x y

theorem skewForm_dV (C : Op b) (u w : LV b) : skewForm C (dV u) (dV w) = C u w := by
  show pair (dV u) (act C (dV w)) = C u w
  rw [pair_dV, act_dV]

/-- The two alternating forms are nonzero and different (same final response pairing). -/
theorem hist_skewForm_ne (v : Word (Child b)) {i j : Child b} (hij : i ≠ j) :
    ∃ x y : LV b → QStar,
      skewForm (twoHist v i j).lastComm x y ≠ skewForm (twoHist v j i).lastComm x y ∧
      skewForm (twoHist v i j).lastComm x y ≠ 𝟘 := by
  refine ⟨dV (LV.leaf j), dV (LV.leaf i), ?_, ?_⟩
  · rw [skewForm_dV, skewForm_dV]
    show histJ i j j i ≠ histJ j i j i
    rw [histJ_orient hij, histJ_orient_rev hij]
    intro e
    exact one_ne_zero' (eq_zero_of_eq_neg e)
  · rw [skewForm_dV]
    show histJ i j j i ≠ 𝟘
    rw [histJ_orient hij]
    exact one_ne_zero'

/-- **Degeneracy on the full carrier**: constants lie in the kernel of every historical
alternating form `ω_C`, `C = C_last(H_{ij})` (no symplectic structure on `LV b`). -/
theorem hist_skewForm_degenerate (v : Word (Child b)) (i j : Child b) (y : LV b → QStar) :
    skewForm (twoHist v i j).lastComm y (fun _ => 𝟙) = 𝟘 := by
  show sumV b (fun x => y x * sumV b (fun z => comm (respR (pairSel i j)) (respR (single i)) x z * 𝟙)) = 𝟘
  refine sumV_eq_zero fun x => ?_
  rw [sumV_congr (fun z => mul_one _), comm_rowZero (respR_rowZero _) (respR_rowZero _) x, mul_zero]

/-! ## Longitudinal and transverse components -/

theorem cact_neg_op {M M' : COp b} (h : ∀ l m, M' l m = -M l m) (x : CV b) (l : Child b) :
    cact M' x l = -cact M x l := by
  show sumC b (fun m => M' l m * x m) = -sumC b (fun m => M l m * x m)
  rw [← sumC_neg]
  exact sumC_congr fun m => by rw [h, neg_mul]

/-- **Opposite longitudinal–transverse couplings** `a(J_{ji}) = −a(J_{ij})`. -/
theorem hist_ltA_opposite {i j : Child b} (hij : i ≠ j) (l : Child b) :
    ltA (histJ j i) l = -ltA (histJ i j) l :=
  cact_neg_op (histJ_opposite hij) _ l

/-- The coupling of the mandatory history is nonzero. -/
theorem hist_ltA_nonzero {i j : Child b} (hij : i ≠ j) : ∃ l, ltA (histJ i j) l ≠ 𝟘 := by
  refine ⟨j, ?_⟩
  unfold histJ
  rw [ltA_RR, pairSel_right, single_ne (fun e => hij e.symm)]
  show 𝟙 * card b (single i) + -(𝟘 * card b (pairSel i j)) ≠ (𝟘 : QStar)
  rw [one_mul, zero_mul, sub_zero']
  exact card_ne_zero (single_self i)

/-- **Opposite transverse skew components** `S(J_{ji}) = −S(J_{ij})`. -/
theorem hist_ttS_opposite {i j : Child b} (hij : i ≠ j) (x : CV b) :
    ttS (histJ j i) x = ChildModule.smul (-𝟙) (ttS (histJ i j) x) := by
  show ChildModule.projS (cact (histJ j i) (ChildModule.projS x)) = _
  rw [show cact (histJ j i) (ChildModule.projS x) =
      ChildModule.smul (-𝟙) (cact (histJ i j) (ChildModule.projS x)) from
    funext fun l => by
      rw [cact_neg_op (histJ_opposite hij)]
      show _ = -𝟙 * _
      rw [neg_mul, one_mul]]
  exact ChildModule.projS_smul _ _

end LocalStar
end
