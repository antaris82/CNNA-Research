import RESEARCH_R247_GLOBAL_ORDER.R247_ResponseOrder
import RESEARCH_R248_GENERAL_ARITY.R248_ProfileTruncation
import RESEARCH_R249_GENERAL_BLOCKS.R249_BlockPairing
import RESEARCH_R249_GENERAL_BLOCKS.R249_AncestorMatrix
import RESEARCH_R250_PERIOD_CLASSIFICATION.R250_ExceptionArithmetic
import RESEARCH_R251_GEOMETRIC_CLASSIFICATION.R251_SectorGeometry
import RESEARCH_R251_GEOMETRIC_CLASSIFICATION.R251_SectorPeriods
import RESEARCH_R251_GEOMETRIC_CLASSIFICATION.R253_TwoInvolutions

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar.Rootless

open Energy FTree Ground

/-! ## Teil B: die Sektorreflexionen auf dem globalen benannten Haar-Träger

`L = Refl_a`, `R = Refl_d` auf `R174Vector p`; dann ist `T = L∘R` der Response-Schritt von G564
und `T^n` die Iteration von G565. -/

abbrev r251CFive : TreeN := TreeN.succ (TreeN.succ r247Three)

theorem r251C_six_eq : r247Six = TreeN.succ r251CFive := rfl

abbrev r251CL (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex) : R174Vector p → R174Vector p :=
  omegaHaarCompletion_reflection p a

theorem r251C_haar_invol (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex) (X : R174Vector p) :
    r251CL p a (r251CL p a X) = X :=
  omegaHaarCompletion_reflection_involution p a X

theorem r251C_haar_T (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (X : R174Vector p) :
    r251CT (r251CL p a) (r251CL p d) X = omegaHaarCompletion_responseStep p a d X := rfl

theorem r251C_haar_S (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (X : R174Vector p) :
    r251CS (r251CL p a) (r251CL p d) X = omegaHaarCompletion_responseStep p d a X := rfl

theorem r251C_haar_iter (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (n : TreeN) (X : R174Vector p) :
    UnaryPath.iterate (r251CT (r251CL p a) (r251CL p d)) n X = omegaHaarCompletion_responseIterate p a d n X := rfl

/-- Reflexionsrelationen `L² = I`, `T = L_a L_d`, `L_a T L_a = T⁻¹`, `T⁻¹ T = I`. -/
theorem r251C_haar_relations (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) :
    (∀ X, r251CL p a (r251CL p a X) = X) ∧ (∀ X, r251CL p d (r251CL p d X) = X) ∧
    (∀ X, r251CL p a (omegaHaarCompletion_responseStep p a d (r251CL p a X)) =
      omegaHaarCompletion_responseStep p d a X) ∧
    (∀ X, omegaHaarCompletion_responseStep p d a (omegaHaarCompletion_responseStep p a d X) = X) := by
  refine ⟨r251C_haar_invol p a,r251C_haar_invol p d,fun X => ?_,omegaHaarCompletion_responseStep_inverse p a d⟩
  show r251CL p a (r251CL p a (r251CL p d (r251CL p a X))) = r251CL p d (r251CL p a X)
  rw [r251C_haar_invol]

theorem r251C_haar_aperiodic (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (hc : R251Cross a d ∨ R251Cross d a) (hne : ¬ R251Exceptional a d) (n : TreeN) :
    ¬ ∀ X, UnaryPath.iterate (r251CT (r251CL p a) (r251CL p d)) (TreeN.succ n) X = X := by
  intro h
  cases r251_cross_cases p a d hc with
  | inl he => exact hne he.1
  | inr hn => exact hn n h

/-- Gekreuzt, nicht Ausnahmefall: die erzeugte Operatorgruppe ist die unendliche Diedergruppe.
Normalformabbildung multiplikativ, injektiv, Bild = Menge aller Wörter. -/
theorem r251C_haar_infinite_dihedral (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (hc : R251Cross a d ∨ R251Cross d a) (hne : ¬ R251Exceptional a d) :
    (∀ (x y : TreeZ × Bool) (X : R174Vector p), r251CNF (r251CL p a) (r251CL p d) (r251CDMul x y) X =
      r251CNF (r251CL p a) (r251CL p d) x (r251CNF (r251CL p a) (r251CL p d) y X)) ∧
    (∀ x y : TreeZ × Bool, (∀ X : R174Vector p, r251CNF (r251CL p a) (r251CL p d) x X =
      r251CNF (r251CL p a) (r251CL p d) y X) → x = y) ∧
    (∀ (w : List Bool) (X : R174Vector p), r251CEval (r251CL p a) (r251CL p d) w X =
      r251CNF (r251CL p a) (r251CL p d) (r251CNFOf w) X) ∧
    (∀ (x : TreeZ × Bool) (X : R174Vector p), r251CEval (r251CL p a) (r251CL p d) (r251CWordOf x) X =
      r251CNF (r251CL p a) (r251CL p d) x X) :=
  ⟨r251C_nf_mul _ _ (r251C_haar_invol p a) (r251C_haar_invol p d),
   r251C_nf_injective _ _ (r251C_haar_invol p a) (r251C_haar_invol p d) (r251C_haar_aperiodic p a d hc hne),
   r251C_eval_nf _ _ (r251C_haar_invol p a) (r251C_haar_invol p d),
   r251C_eval_wordOf _ _⟩

/-- Gekreuzt, nicht Ausnahmefall: Rotationen und Reflexionskoset sind je eine treue Kopie von `TreeZ`. -/
theorem r251C_haar_rotations_faithful (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (hc : R251Cross a d ∨ R251Cross d a) (hne : ¬ R251Exceptional a d) (j k : TreeZ) :
    ((∀ X : R174Vector p, r251CRot (r251CL p a) (r251CL p d) j X = r251CRot (r251CL p a) (r251CL p d) k X) → j = k) ∧
    ((∀ X : R174Vector p, r251CRot (r251CL p a) (r251CL p d) j (r251CL p a X) =
      r251CRot (r251CL p a) (r251CL p d) k (r251CL p a X)) → j = k) ∧
    ¬ (∀ X : R174Vector p, r251CRot (r251CL p a) (r251CL p d) j (r251CL p a X) =
      r251CRot (r251CL p a) (r251CL p d) k X) := by
  have hi := r251C_nf_injective _ _ (r251C_haar_invol p a) (r251C_haar_invol p d)
    (r251C_haar_aperiodic p a d hc hne)
  refine ⟨fun h => congrArg Prod.fst (hi (j,false) (k,false) h),
    fun h => congrArg Prod.fst (hi (j,true) (k,true) h),fun h => ?_⟩
  have := hi (j,true) (k,false) h
  cases this

theorem r251C_lt_five_cases (n : TreeN) (h : TreeN.PathLT n r251CFive) :
    n = TreeN.zero ∨ n = TreeN.one ∨ n = TreeN.succ TreeN.one ∨ n = r247Three ∨ n = TreeN.succ r247Three := by
  match n, h with
  | [], _ => exact Or.inl rfl
  | [.only], _ => exact Or.inr (Or.inl rfl)
  | [.only,.only], _ => exact Or.inr (Or.inr (Or.inl rfl))
  | [.only,.only,.only], _ => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | [.only,.only,.only,.only], _ => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  | _ :: _ :: _ :: _ :: _ :: m, h =>
    exfalso
    cases h with | succ_lt _ _ h =>
    cases h with | succ_lt _ _ h =>
    cases h with | succ_lt _ _ h =>
    cases h with | succ_lt _ _ h =>
    cases h with | succ_lt _ _ h =>
    exact TreeN.not_lt_zero m h

/-- `R251ExactSix` in der Form der Periodenhypothesen der Normalformtheorie. -/
theorem r251C_haar_exact_six_hyps (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (h : R251ExactSix p a d) :
    (∀ X, UnaryPath.iterate (r251CT (r251CL p a) (r251CL p d)) (TreeN.succ r251CFive) X = X) ∧
    (∀ n, TreeN.PathLT n r251CFive → ¬ ∀ X, UnaryPath.iterate (r251CT (r251CL p a) (r251CL p d)) (TreeN.succ n) X = X) := by
  refine ⟨h.1,fun n hn => ?_⟩
  rcases r251C_lt_five_cases n hn with h0|h0|h0|h0|h0 <;> subst h0
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1
  · exact h.2.2.2.2.1
  · exact h.2.2.2.2.2

theorem r251C_one_lt_five : TreeN.PathLT TreeN.one r251CFive :=
  TreeN.PathLT.succ_lt _ _ (TreeN.PathLT.zero_lt _ _)

/-- Ausnahmefall: die erzeugte Operatorgruppe ist die Diedergruppe mit zwölf Elementen.
Normalformen `T^i L^ε`, `i ∈ [0,5]`, `ε ∈ Bool`: Produkttafel, Eindeutigkeit, Vollständigkeit,
Wortdarstellung und Kern der Abbildung `TreeZ × Bool → Operatoren` (Restklassen mod 6). -/
theorem r251C_haar_dihedral_twelve (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (he : R251Exceptional a d) :
    (∀ (x y : Child (TreeN.succ r251CFive) × Bool) (X : R174Vector p),
      r251CFinNF (r251CL p a) (r251CL p d) r251CFive (r251CFinMul r251CFive x y) X =
        r251CFinNF (r251CL p a) (r251CL p d) r251CFive x (r251CFinNF (r251CL p a) (r251CL p d) r251CFive y X)) ∧
    (∀ x y : Child (TreeN.succ r251CFive) × Bool,
      (∀ X : R174Vector p, r251CFinNF (r251CL p a) (r251CL p d) r251CFive x X =
        r251CFinNF (r251CL p a) (r251CL p d) r251CFive y X) → x = y) ∧
    (∀ w : List Bool, ∃ x : Child (TreeN.succ r251CFive) × Bool, ∀ X : R174Vector p,
      r251CEval (r251CL p a) (r251CL p d) w X = r251CFinNF (r251CL p a) (r251CL p d) r251CFive x X) ∧
    (∀ (x : Child (TreeN.succ r251CFive) × Bool) (X : R174Vector p),
      r251CEval (r251CL p a) (r251CL p d) (r251CWordOf (TreeZ.ofN x.1.idx, x.2)) X =
        r251CFinNF (r251CL p a) (r251CL p d) r251CFive x X) ∧
    (∀ x y : TreeZ × Bool, (∀ X : R174Vector p, r251CNF (r251CL p a) (r251CL p d) x X =
      r251CNF (r251CL p a) (r251CL p d) y X) ↔ x.2 = y.2 ∧ r251CRed r251CFive x.1 = r251CRed r251CFive y.1) := by
  obtain ⟨hP,hN⟩ := r251C_haar_exact_six_hyps p a d (r251_exceptional_exact_six p a d he)
  have hLa := r251C_haar_invol p a
  have hLd := r251C_haar_invol p d
  exact ⟨r251C_fin_mul _ _ hLa hLd r251CFive hP,
    r251C_fin_injective _ _ hLa hLd r251CFive hN r251C_one_lt_five,
    r251C_fin_generated _ _ hLa hLd r251CFive hP,
    r251C_fin_word _ _ r251CFive,
    r251C_periodic_kernel _ _ hLa hLd r251CFive hP hN r251C_one_lt_five⟩

/-! ### Die abstrakte Tafel `D₆` ist eine Gruppe (Transport über einen treuen Zeugen) -/

abbrev r251CWitO : OmegaNode TreeN.zero := OmegaNode.spine 𝟘

abbrev r251CWitC : Child (r248Arity TreeN.zero) := Child.first (TreeN.zero_lt_succ _)

abbrev r251CWitA : OmegaHaarAnchorIndex := r249Base r251CWitO TreeN.zero

abbrev r251CWitD : OmegaHaarAnchorIndex := r249Deep r251CWitO TreeN.zero r250FourN (r251CWitC :: [r251CWitC])

theorem r251C_witness_exceptional : R251Exceptional r251CWitA r251CWitD :=
  Or.inl ⟨r251CWitO,r251CWitC,[r251CWitC],rfl,rfl,rfl⟩

theorem r251C_witness_faithful (x y : Child (TreeN.succ r251CFive) × Bool)
    (h : ∀ X : R174Vector r251CWitO, r251CFinNF (r251CL r251CWitO r251CWitA) (r251CL r251CWitO r251CWitD) r251CFive x X =
      r251CFinNF (r251CL r251CWitO r251CWitA) (r251CL r251CWitO r251CWitD) r251CFive y X) : x = y :=
  (r251C_haar_dihedral_twelve r251CWitO r251CWitA r251CWitD r251C_witness_exceptional).2.1 x y h

theorem r251C_d6_assoc (x y z : Child (TreeN.succ r251CFive) × Bool) :
    r251CFinMul r251CFive (r251CFinMul r251CFive x y) z = r251CFinMul r251CFive x (r251CFinMul r251CFive y z) := by
  have hm := (r251C_haar_dihedral_twelve r251CWitO r251CWitA r251CWitD r251C_witness_exceptional).1
  apply r251C_witness_faithful
  intro X
  rw [hm, hm, hm, hm]

theorem r251C_d6_one_left (x : Child (TreeN.succ r251CFive) × Bool) :
    r251CFinMul r251CFive (r251CFinOne r251CFive) x = x := by
  have hm := (r251C_haar_dihedral_twelve r251CWitO r251CWitA r251CWitD r251C_witness_exceptional).1
  apply r251C_witness_faithful
  intro X
  rw [hm]
  rfl

theorem r251C_d6_one_right (x : Child (TreeN.succ r251CFive) × Bool) :
    r251CFinMul r251CFive x (r251CFinOne r251CFive) = x := by
  have hm := (r251C_haar_dihedral_twelve r251CWitO r251CWitA r251CWitD r251C_witness_exceptional).1
  apply r251C_witness_faithful
  intro X
  rw [hm]
  rfl

theorem r251C_d6_inv_left (x : Child (TreeN.succ r251CFive) × Bool) :
    r251CFinMul r251CFive (r251CFinInv r251CFive x) x = r251CFinOne r251CFive := by
  obtain ⟨hP,_⟩ := r251C_haar_exact_six_hyps r251CWitO r251CWitA r251CWitD
    (r251_exceptional_exact_six r251CWitO r251CWitA r251CWitD r251C_witness_exceptional)
  have hm := (r251C_haar_dihedral_twelve r251CWitO r251CWitA r251CWitD r251C_witness_exceptional).1
  apply r251C_witness_faithful
  intro X
  rw [hm, r251C_fin_inv _ _ (r251C_haar_invol _ _) (r251C_haar_invol _ _) r251CFive hP]
  rfl

/-- Die Tafel ist nicht kommutativ: `L·T ≠ T·L` in `D₆`. -/
theorem r251C_d6_noncomm :
    r251CFinMul r251CFive (⟨TreeN.zero,TreeN.zero_lt_succ _⟩,true) (⟨TreeN.one,TreeN.PathLT.succ_lt _ _ (TreeN.zero_lt_succ _)⟩,false) ≠
      r251CFinMul r251CFive (⟨TreeN.one,TreeN.PathLT.succ_lt _ _ (TreeN.zero_lt_succ _)⟩,false) (⟨TreeN.zero,TreeN.zero_lt_succ _⟩,true) := by
  intro h
  have := congrArg (fun x => x.1.idx) h
  exact absurd this (by decide)

/-! ### Nichtleerer Fall der unendlichen Diedergruppe: `(p,q,k) = (2,3,1)` -/

abbrev r251CWitE : OmegaHaarAnchorIndex := r249Deep r251CWitO TreeN.zero TreeN.one [r251CWitC]

theorem r251C_witness_cross : R251Cross r251CWitA r251CWitE :=
  ⟨r251CWitO,TreeN.zero,TreeN.one,r251CWitC,[],TreeN.zero_lt_succ _,rfl,rfl⟩

theorem r251C_witness_not_exceptional : ¬ R251Exceptional r251CWitA r251CWitE := by
  rintro (⟨o,x,ρ,_,_,h2⟩|⟨o,x,ρ,_,h1,_⟩)
  · have h : TreeN.one = r250FourN := congrArg OmegaHaarAnchorIndex.b h2
    cases h
  · have h : TreeN.one = TreeN.zero := congrArg OmegaHaarAnchorIndex.b h1
    cases h

theorem r251C_witness_infinite_dihedral (x y : TreeZ × Bool)
    (h : ∀ X : R174Vector r251CWitO, r251CNF (r251CL r251CWitO r251CWitA) (r251CL r251CWitO r251CWitE) x X =
      r251CNF (r251CL r251CWitO r251CWitA) (r251CL r251CWitO r251CWitE) y X) : x = y :=
  (r251C_haar_infinite_dihedral r251CWitO r251CWitA r251CWitE (Or.inl r251C_witness_cross)
    r251C_witness_not_exceptional).2.1 x y h

/-! ### Kommutierende Paare: höchstens vier Normalformen -/

/-- Nicht gekreuzt: `T² = I`, und jedes Wort ist eine der vier Normalformen `I, T, L, TL`.
Über die Anzahl verschiedener Elemente wird nichts behauptet. -/
theorem r251C_haar_commuting_cover (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (hnc : ¬ (R251Cross a d ∨ R251Cross d a)) :
    (∀ X, UnaryPath.iterate (r251CT (r251CL p a) (r251CL p d)) (TreeN.succ TreeN.one) X = X) ∧
    ∀ w : List Bool, ∃ x : Child (TreeN.succ TreeN.one) × Bool, ∀ X : R174Vector p,
      r251CEval (r251CL p a) (r251CL p d) w X = r251CFinNF (r251CL p a) (r251CL p d) TreeN.one x X := by
  have hP : ∀ X, UnaryPath.iterate (r251CT (r251CL p a) (r251CL p d)) (TreeN.succ TreeN.one) X = X :=
    (r251_square_iff_not_cross p a d).mpr hnc
  exact ⟨hP,r251C_fin_generated _ _ (r251C_haar_invol p a) (r251C_haar_invol p d) TreeN.one hP⟩

/-- Gleicher Index: die erzeugte Gruppe liegt in `{I, L_a}`. -/
theorem r251C_haar_self_cover (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex) (w : List Bool) :
    ∃ e : Bool, ∀ X : R174Vector p, r251CEval (r251CL p a) (r251CL p a) w X = r251CRefl (r251CL p a) e X := by
  have hP : ∀ X, UnaryPath.iterate (r251CT (r251CL p a) (r251CL p a)) (TreeN.succ TreeN.zero) X = X :=
    r251_self_period p a
  obtain ⟨⟨⟨i,hi⟩,e⟩,hx⟩ := r251C_fin_generated _ _ (r251C_haar_invol p a) (r251C_haar_invol p a) TreeN.zero hP w
  refine ⟨e,fun X => ?_⟩
  rw [hx]
  cases i with
  | nil => rfl
  | cons c i => exact absurd hi (fun h => by cases h with | succ_lt _ _ h => exact TreeN.not_lt_zero i h)

/-! ### Gesamtklassifikation der Zweier-Sektorgruppen -/

theorem r251C_haar_group_cases (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) :
    (∀ w : List Bool, ∃ x : Child (TreeN.succ TreeN.one) × Bool, ∀ X : R174Vector p,
      r251CEval (r251CL p a) (r251CL p d) w X = r251CFinNF (r251CL p a) (r251CL p d) TreeN.one x X) ∨
    (R251Exceptional a d ∧
      (∀ x y : Child (TreeN.succ r251CFive) × Bool,
        (∀ X : R174Vector p, r251CFinNF (r251CL p a) (r251CL p d) r251CFive x X =
          r251CFinNF (r251CL p a) (r251CL p d) r251CFive y X) → x = y) ∧
      (∀ w : List Bool, ∃ x : Child (TreeN.succ r251CFive) × Bool, ∀ X : R174Vector p,
        r251CEval (r251CL p a) (r251CL p d) w X = r251CFinNF (r251CL p a) (r251CL p d) r251CFive x X)) ∨
    ((∀ n : TreeN, ¬ R251Period p a d (TreeN.succ n)) ∧
      (∀ x y : TreeZ × Bool, (∀ X : R174Vector p, r251CNF (r251CL p a) (r251CL p d) x X =
        r251CNF (r251CL p a) (r251CL p d) y X) → x = y) ∧
      (∀ (w : List Bool) (X : R174Vector p), r251CEval (r251CL p a) (r251CL p d) w X =
        r251CNF (r251CL p a) (r251CL p d) (r251CNFOf w) X)) := by
  have hLa := r251C_haar_invol p a
  have hLd := r251C_haar_invol p d
  rcases r251_all_pair_period_cases p a d with h2|⟨he,_⟩|hn
  · exact Or.inl (r251C_fin_generated _ _ hLa hLd TreeN.one h2)
  · have h12 := r251C_haar_dihedral_twelve p a d he
    exact Or.inr (Or.inl ⟨he,h12.2.1,h12.2.2.1⟩)
  · exact Or.inr (Or.inr ⟨hn,r251C_nf_injective _ _ hLa hLd hn,r251C_eval_nf _ _ hLa hLd⟩)

end LocalStar.Rootless
