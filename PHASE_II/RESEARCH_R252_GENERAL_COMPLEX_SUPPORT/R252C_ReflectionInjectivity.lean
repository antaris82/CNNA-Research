import RESEARCH_R247_GLOBAL_ORDER.R247_ResponseOrder
import RESEARCH_R248_GENERAL_ARITY.R248_ProfileTruncation
import RESEARCH_R249_GENERAL_BLOCKS.R249_AncestorInvariance
import RESEARCH_R249_GENERAL_BLOCKS.R249_AncestorSpectrum
import RESEARCH_R251_GEOMETRIC_CLASSIFICATION.R251_SectorGeometry
import RESEARCH_R251_GEOMETRIC_CLASSIFICATION.R251_SectorPeriods
import RESEARCH_R251_GEOMETRIC_CLASSIFICATION.R253_TwoInvolutions
import RESEARCH_R251_GEOMETRIC_CLASSIFICATION.R251C_DihedralNormalForms
import RESEARCH_R252_GENERAL_COMPLEX_SUPPORT.R252_RebaseSupport

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar.Rootless

open Energy FTree Ground

/-! # R252C – Injektivität und Nichttrivialität der Sektorreflexionen, exakte Gruppenordnungen

* Reflexion bestimmt Projektor: `L_a A = A ⇒ P_a A = A`, `L_a A = L_d A ⇒ P_a A = P_d A`.
* Bildvektor (`r249Eta`, rebasiert) und Kernvektor (Bildvektor eines kantendisjunkten
  Kindankers `⟨o·(p), 0⟩` mit unzulässigem Buchstaben `p = b+2`) für jeden Anker.
* Injektivität `a ↦ P_a` (und `a ↦ L_a`) auf ganz `OmegaHaarAnchorIndex`, mit getrennten Fällen:
  kantendisjunkte Wurzeln, gleiche Wurzel verschiedener Arität, echt tieferer Wurzel.
* Exakte Gruppen: gleicher Index – zwei Elemente; verschiedene kommutierende Indizes –
  Klein-Vierergruppe.
* Teilbarkeitskern: `Red₅ j = Red₅ k ⟺ ∃ q, j − k = 6q ⟺ DvdN 6 |j − k|`.
-/

/-! ## Reflexion und Projektor -/

theorem r252C_refl_fixed (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex) (A : R174Vector p)
    (h : omegaHaarCompletion_reflection p a A = A) : omegaHaarCompletion_reminimize p a A = A := by
  apply omegaHaarCompletion_pair_ext p
  intro C
  have he := congrArg (omegaHaarCompletion_pair p C) h
  rw [omegaHaarCompletion_pair_reflection_right] at he
  have h2 : omegaRealTwo * omegaHaarCompletion_pair p C (omegaHaarCompletion_reminimize p a A) =
      omegaRealTwo * omegaHaarCompletion_pair p C A :=
    calc _ = (omegaRealTwo * omegaHaarCompletion_pair p C (omegaHaarCompletion_reminimize p a A) +
            -omegaHaarCompletion_pair p C A) + omegaHaarCompletion_pair p C A := by
          rw [add_assoc, neg_add_cancel, add_zero]
      _ = omegaHaarCompletion_pair p C A + omegaHaarCompletion_pair p C A := by rw [he]
      _ = _ := (omegaRealTwo_mul_eq_add _).symm
  rw [← omegaRealHalf_two_mul (omegaHaarCompletion_pair p C (omegaHaarCompletion_reminimize p a A)), h2,
    omegaRealHalf_two_mul]

theorem r252C_refl_cancel (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (A : R174Vector p)
    (h : omegaHaarCompletion_reflection p a A = omegaHaarCompletion_reflection p d A) :
    omegaHaarCompletion_reminimize p a A = omegaHaarCompletion_reminimize p d A := by
  apply omegaHaarCompletion_pair_ext p
  intro C
  have he := congrArg (omegaHaarCompletion_pair p C) h
  rw [omegaHaarCompletion_pair_reflection_right, omegaHaarCompletion_pair_reflection_right] at he
  have h2 := CRing.add_right_cancel he
  rw [← omegaRealHalf_two_mul (omegaHaarCompletion_pair p C (omegaHaarCompletion_reminimize p a A)), h2,
    omegaRealHalf_two_mul]

theorem r252C_rebase_nonzero (p t : OmegaNode TreeN.zero) (A : R174Vector p) (h : A ≠ omegaHaarCompletion_zero p) :
    omegaHaarCompletion_rebase p t A ≠ omegaHaarCompletion_zero t := by
  intro hz
  have e := congrArg (omegaHaarCompletion_rebase t p) hz
  rw [omegaHaarCompletion_rebase_comp, omegaHaarCompletion_rebase_id, r252_rebase_zero] at e
  exact h e

/-! ## Bildvektor und Kernvektor -/

abbrev r252CFirst (b : TreeN) : Child (r248Arity b) := Child.first (TreeN.zero_lt_succ _)

/-- Jeder Sektorprojektor besitzt einen nichtverschwindenden Fixvektor (auf beliebigem Pinning). -/
theorem r252C_image_vector (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex) :
    ∃ X : R174Vector p, omegaHaarCompletion_reminimize p a X = X ∧ X ≠ omegaHaarCompletion_zero p := by
  obtain ⟨o,b⟩ := a
  refine ⟨omegaHaarCompletion_rebase o p (r249Eta o b [r252CFirst b]),?_,?_⟩
  · rw [← omegaHaarCompletion_reminimize_rebase]
    exact congrArg (omegaHaarCompletion_rebase o p) (r249_eta_fixed o b [r252CFirst b])
  · exact r252C_rebase_nonzero o p _ (r249_eta_nonzero o b (r252CFirst b) [])

/-- Ein Kindanker über einem unzulässigen Buchstaben ist kantendisjunkt. -/
theorem r252C_disjoint_child (a : OmegaHaarAnchorIndex) (c b' : TreeN) (hc : ¬ TreeN.PathLT c (r248Arity a.b)) :
    R251EdgeDisjoint a ⟨omegaStep TreeN.zero a.root c,b'⟩ := by
  apply r251_disjoint_of_no_reach
  · intro h
    exact hc ((omegaSelectedWordReach_step_iff TreeN.zero a.root (r248Arity a.b) a.root
      OmegaSelectedWordReach.origin c).mp h)
  · intro h
    obtain ⟨w,hw⟩ := (omegaSelectedWordReach_iff_image TreeN.zero _ _ _).mp h
    exact omega_not_inCone_child_parent TreeN.zero a.root c ⟨_,hw⟩

abbrev r252CAux (a : OmegaHaarAnchorIndex) : OmegaHaarAnchorIndex :=
  ⟨omegaStep TreeN.zero a.root (r248Arity a.b),TreeN.zero⟩

theorem r252C_aux_disjoint (a : OmegaHaarAnchorIndex) : R251EdgeDisjoint a (r252CAux a) :=
  r252C_disjoint_child a _ _ (TreeN.lt_irrefl _)

/-- Jeder Sektorprojektor besitzt einen nichtverschwindenden Kernvektor. -/
theorem r252C_kernel_vector (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex) :
    ∃ X : R174Vector p, omegaHaarCompletion_reminimize p a X = omegaHaarCompletion_zero p ∧
      X ≠ omegaHaarCompletion_zero p := by
  obtain ⟨X,hX,hn⟩ := r252C_image_vector p (r252CAux a)
  refine ⟨X,?_,hn⟩
  rw [← hX]
  exact omegaHaarCompletion_reminimize_disjoint_zero p a (r252CAux a) X (r252C_aux_disjoint a)

/-- Nichttrivialität: `P_a ≠ 0`, `P_a ≠ I`, `L_a ≠ I`. -/
theorem r252C_nontrivial (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex) :
    (¬ ∀ X : R174Vector p, omegaHaarCompletion_reminimize p a X = omegaHaarCompletion_zero p) ∧
    (¬ ∀ X : R174Vector p, omegaHaarCompletion_reminimize p a X = X) ∧
    (¬ ∀ X : R174Vector p, omegaHaarCompletion_reflection p a X = X) := by
  obtain ⟨Y,hY,hYn⟩ := r252C_image_vector p a
  obtain ⟨X,hX,hXn⟩ := r252C_kernel_vector p a
  refine ⟨fun h => hYn (hY.symm.trans (h Y)),fun h => hXn ((h X).symm.trans hX),fun h => ?_⟩
  exact hXn ((r252C_refl_fixed p a X (h X)).symm.trans hX)

/-! ## Kombinatorik der Kegel -/

theorem r252C_descend_append (v : OmegaNode TreeN.zero) (s t : Word TreeN) :
    omegaDescend TreeN.zero v (s ++ t) = omegaDescend TreeN.zero (omegaDescend TreeN.zero v t) s := by
  induction s with
  | nil => rfl
  | cons c s ih =>
    show omegaStep TreeN.zero (omegaDescend TreeN.zero v (s ++ t)) c =
      omegaStep TreeN.zero (omegaDescend TreeN.zero (omegaDescend TreeN.zero v t) s) c
    rw [ih]

theorem r252C_cons_concat (c : TreeN) (W : Word TreeN) : ∃ (W' : Word TreeN) (y : TreeN), c :: W = W' ++ [y] := by
  induction W generalizing c with
  | nil => exact ⟨[],c,rfl⟩
  | cons d W ih =>
    obtain ⟨W',y,h⟩ := ih d
    exact ⟨c :: W',y,by rw [h]; rfl⟩

/-- Verschiedene Kinderkegel sind disjunkt. -/
theorem r252C_sibling (o : OmegaNode TreeN.zero) (x y : TreeN) (u v : Word TreeN)
    (h : omegaDescend TreeN.zero (omegaStep TreeN.zero o x) u = omegaDescend TreeN.zero (omegaStep TreeN.zero o y) v) :
    x = y := by
  rw [← omega_descend_append_one, ← omega_descend_append_one] at h
  have hw := omegaDescend_word_injective TreeN.zero o _ _ h
  have hr := congrArg List.reverse hw
  rw [List.reverse_append, List.reverse_append] at hr
  exact (List.cons.inj hr).1

/-! ## Unterscheidende Vektoren -/

/-- Gleiche Wurzel, `b < f`: ein Vektor im Bild von `P_⟨o,f⟩` und im Kern von `P_⟨o,b⟩`. -/
theorem r252C_same_root_sep (p o : OmegaNode TreeN.zero) (b f : TreeN) (hlt : TreeN.PathLT b f) :
    ∃ X : R174Vector p, omegaHaarCompletion_reminimize p ⟨o,b⟩ X = omegaHaarCompletion_zero p ∧
      omegaHaarCompletion_reminimize p ⟨o,f⟩ X = X ∧ X ≠ omegaHaarCompletion_zero p := by
  let e : OmegaHaarAnchorIndex := r252CAux ⟨o,b⟩
  have hdis : R251EdgeDisjoint ⟨o,b⟩ e := r252C_aux_disjoint ⟨o,b⟩
  have hle : OmegaHaarAnchorLE e ⟨o,f⟩ := by
    refine ⟨TreeN.zero_le _,?_⟩
    exact (omegaSelectedWordReach_step_iff TreeN.zero o (r248Arity f) o OmegaSelectedWordReach.origin _).mpr
      (TreeN.PathLT.succ_lt _ _ (TreeN.PathLT.succ_lt _ _ hlt))
  obtain ⟨X,hX,hn⟩ := r252C_image_vector p e
  refine ⟨X,?_,?_,hn⟩
  · rw [← hX]
    exact omegaHaarCompletion_reminimize_disjoint_zero p ⟨o,b⟩ e X hdis
  · rw [← hX]
    exact omegaHaarCompletion_reminimize_nested_up p e ⟨o,f⟩ hle X

/-- Ein vom gegebenen Buchstaben verschiedener Buchstabe in `{0,1}`. -/
def r252COther : TreeN → TreeN
  | [] => TreeN.one
  | _ :: _ => TreeN.zero

theorem r252C_other (b y : TreeN) : r252COther y ≠ y ∧ TreeN.PathLT (r252COther y) (r248Arity b) := by
  cases y with
  | nil => exact ⟨(fun h => nomatch h),TreeN.PathLT.succ_lt _ _ (TreeN.zero_lt_succ _)⟩
  | cons c y => exact ⟨(fun h => nomatch h),TreeN.zero_lt_succ _⟩

/-- Echt tiefere Wurzel im Kegel von `a`: ein Vektor im Bild von `P_a` und im Kern von `P_d`. -/
theorem r252C_deep_sep (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (c : TreeN) (W : Word TreeN)
    (hd : omegaDescend TreeN.zero a.root (c :: W) = d.root) :
    ∃ X : R174Vector p, omegaHaarCompletion_reminimize p a X = X ∧
      omegaHaarCompletion_reminimize p d X = omegaHaarCompletion_zero p ∧ X ≠ omegaHaarCompletion_zero p := by
  obtain ⟨W',y0,hW⟩ := r252C_cons_concat c W
  rw [hW, omega_descend_append_one] at hd
  let y1 : TreeN := r252COther y0
  have hy1 : y1 ≠ y0 ∧ TreeN.PathLT y1 (r248Arity a.b) := r252C_other a.b y0
  let e : OmegaHaarAnchorIndex := ⟨omegaStep TreeN.zero a.root y1,TreeN.zero⟩
  have hle : OmegaHaarAnchorLE e a :=
    ⟨TreeN.zero_le _,(omegaSelectedWordReach_step_iff TreeN.zero a.root (r248Arity a.b) a.root
      OmegaSelectedWordReach.origin y1).mpr hy1.2⟩
  have hdis : R251EdgeDisjoint d e := by
    apply r251_disjoint_of_no_reach
    · intro h
      obtain ⟨u,hu⟩ := (omegaSelectedWordReach_iff_image TreeN.zero _ _ _).mp h
      have hu' : omegaDescend TreeN.zero d.root (ArityEmbedding.wordOmega u) = omegaStep TreeN.zero a.root y1 := hu
      rw [← hd, ← r252C_descend_append] at hu'
      exact hy1.1 (r252C_sibling a.root y0 y1 _ [] hu').symm
    · intro h
      obtain ⟨u,hu⟩ := (omegaSelectedWordReach_iff_image TreeN.zero _ _ _).mp h
      have hu' : omegaDescend TreeN.zero (omegaStep TreeN.zero a.root y1) (ArityEmbedding.wordOmega u) = d.root := hu
      rw [← hd] at hu'
      exact hy1.1 (r252C_sibling a.root y1 y0 _ _ hu')
  obtain ⟨X,hX,hn⟩ := r252C_image_vector p e
  refine ⟨X,?_,?_,hn⟩
  · rw [← hX]
    exact omegaHaarCompletion_reminimize_nested_up p e a hle X
  · rw [← hX]
    exact omegaHaarCompletion_reminimize_disjoint_zero p d e X hdis

theorem r252C_inj_of_reach (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (hr : OmegaSelectedWordReach TreeN.zero a.root (r248Arity a.b) d.root)
    (h : ∀ X : R174Vector p, omegaHaarCompletion_reminimize p a X = omegaHaarCompletion_reminimize p d X) : a = d := by
  obtain ⟨w,hw⟩ := (omegaSelectedWordReach_iff_image TreeN.zero _ _ _).mp hr
  cases w with
  | nil =>
    obtain ⟨o,b⟩ := a
    obtain ⟨o',f⟩ := d
    have ho : o = o' := hw
    subst ho
    rcases TreeN.lt_or_eq_or_gt b f with hl|he|hg
    · obtain ⟨X,h0,h1,hn⟩ := r252C_same_root_sep p o b f hl
      exact (hn (h1.symm.trans ((h X).symm.trans h0))).elim
    · rw [he]
    · obtain ⟨X,h0,h1,hn⟩ := r252C_same_root_sep p o f b hg
      exact (hn (h1.symm.trans ((h X).trans h0))).elim
  | cons x w =>
    obtain ⟨X,h1,h0,hn⟩ := r252C_deep_sep p a d x.idx (ArityEmbedding.wordOmega w) hw
    exact (hn (h1.symm.trans ((h X).trans h0))).elim

/-- **Injektivität** `Ankerindex ↦ Sektorprojektor` auf beliebigem Pinning. -/
theorem r252C_projector_injective (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (h : ∀ X : R174Vector p, omegaHaarCompletion_reminimize p a X = omegaHaarCompletion_reminimize p d X) : a = d := by
  cases r251_reach_or_not a.root d.root (r248Arity a.b) with
  | inl ha => exact r252C_inj_of_reach p a d ha h
  | inr ha =>
    cases r251_reach_or_not d.root a.root (r248Arity d.b) with
    | inl hd => exact (r252C_inj_of_reach p d a hd (fun X => (h X).symm)).symm
    | inr hd =>
      obtain ⟨X,hX,hn⟩ := r252C_image_vector p a
      have h0 : omegaHaarCompletion_reminimize p d X = omegaHaarCompletion_zero p := by
        rw [← hX]
        exact omegaHaarCompletion_reminimize_disjoint_zero p d a X (r251_disjoint_of_no_reach d a hd ha)
      exact (hn (hX.symm.trans ((h X).trans h0))).elim

/-- **Injektivität** `Ankerindex ↦ Sektorreflexion`. -/
theorem r252C_reflection_injective (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (h : ∀ X : R174Vector p, omegaHaarCompletion_reflection p a X = omegaHaarCompletion_reflection p d X) : a = d :=
  r252C_projector_injective p a d (fun X => r252C_refl_cancel p a d X (h X))

/-! ## Exakte Gruppen der kommutierenden Fälle -/

section R252CKlein

variable {V : Type} (L R : V → V) (hL : ∀ X, L (L X) = X) (hR : ∀ X, R (R X) = X)

theorem r252C_lt_two_cases (i : TreeN) (h : TreeN.PathLT i (TreeN.succ TreeN.one)) : i = TreeN.zero ∨ i = TreeN.one := by
  match i, h with
  | [], _ => exact Or.inl rfl
  | [.only], _ => exact Or.inr rfl
  | _ :: _ :: m, h =>
    exfalso
    cases h with | succ_lt _ _ h =>
    cases h with | succ_lt _ _ h =>
    exact TreeN.not_lt_zero m h

include hL hR in
/-- Klein-Vierergruppe: bei `T² = I`, `L ≠ I`, `R ≠ I`, `L ≠ R` sind die vier Normalformen verschieden. -/
theorem r252C_klein_injective (hT : ∀ X, r251CT L R (r251CT L R X) = X)
    (hL1 : ¬ ∀ X, L X = X) (hR1 : ¬ ∀ X, R X = X) (hLR : ¬ ∀ X, L X = R X)
    (x y : Child (TreeN.succ TreeN.one) × Bool)
    (h : ∀ X, r251CFinNF L R TreeN.one x X = r251CFinNF L R TreeN.one y X) : x = y := by
  have hLRL : ∀ X, L (R (L X)) = R X := by
    intro X
    have := hT (R X)
    unfold r251CT at this
    rw [hR] at this
    exact this
  -- Werte der vier Normalformen
  have v00 : ∀ X, r251CFinNF L R TreeN.one (⟨TreeN.zero,TreeN.zero_lt_succ _⟩,false) X = X := fun _ => rfl
  have v01 : ∀ X, r251CFinNF L R TreeN.one (⟨TreeN.zero,TreeN.zero_lt_succ _⟩,true) X = L X := fun _ => rfl
  have v10 : ∀ X, r251CFinNF L R TreeN.one (⟨TreeN.one,TreeN.lt_succ_self _⟩,false) X = L (R X) := fun _ => rfl
  have v11 : ∀ X, r251CFinNF L R TreeN.one (⟨TreeN.one,TreeN.lt_succ_self _⟩,true) X = R X := fun X => hLRL X
  -- Trennungen
  have s1 : ¬ ∀ X, X = L X := fun h => hL1 (fun X => (h X).symm)
  have s2 : ¬ ∀ X, X = L (R X) := fun h => hLR (fun X => by
    have h2 := congrArg L (h X)
    rw [hL] at h2
    exact h2)
  have s3 : ¬ ∀ X, X = R X := fun h => hR1 (fun X => (h X).symm)
  have s4 : ¬ ∀ X, L X = L (R X) := fun h => hR1 (fun X => by
    have := congrArg L (h X); rw [hL, hL] at this; exact this.symm)
  have s5 : ¬ ∀ X, L X = R X := hLR
  have s6 : ¬ ∀ X, L (R X) = R X := fun h => hL1 (fun X => by
    have := h (R X); rw [hR] at this; exact this)
  obtain ⟨⟨i,hi⟩,e⟩ := x
  obtain ⟨⟨k,hk⟩,f⟩ := y
  rcases r252C_lt_two_cases i hi with hi0|hi0 <;> rcases r252C_lt_two_cases k hk with hk0|hk0 <;>
    subst hi0 <;> subst hk0 <;> cases e <;> cases f
  all_goals first
    | rfl
    | (exfalso; first
        | exact s1 (fun X => ((v00 X).symm.trans (h X)).trans (v01 X))
        | exact s1 (fun X => (((v00 X).symm.trans (h X).symm).trans (v01 X)))
        | exact s2 (fun X => ((v00 X).symm.trans (h X)).trans (v10 X))
        | exact s2 (fun X => ((v00 X).symm.trans (h X).symm).trans (v10 X))
        | exact s3 (fun X => ((v00 X).symm.trans (h X)).trans (v11 X))
        | exact s3 (fun X => ((v00 X).symm.trans (h X).symm).trans (v11 X))
        | exact s4 (fun X => ((v01 X).symm.trans (h X)).trans (v10 X))
        | exact s4 (fun X => ((v01 X).symm.trans (h X).symm).trans (v10 X))
        | exact s5 (fun X => ((v01 X).symm.trans (h X)).trans (v11 X))
        | exact s5 (fun X => ((v01 X).symm.trans (h X).symm).trans (v11 X))
        | exact s6 (fun X => ((v10 X).symm.trans (h X)).trans (v11 X))
        | exact s6 (fun X => ((v10 X).symm.trans (h X).symm).trans (v11 X)))

end R252CKlein

/-- Gleicher Index: die erzeugte Gruppe hat genau zwei Elemente `I ≠ L_a`. -/
theorem r252C_haar_self_two (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex) :
    (∀ w : List Bool, ∃ e : Bool, ∀ X : R174Vector p,
      r251CEval (r251CL p a) (r251CL p a) w X = r251CRefl (r251CL p a) e X) ∧
    (∀ e f : Bool, (∀ X : R174Vector p, r251CRefl (r251CL p a) e X = r251CRefl (r251CL p a) f X) → e = f) := by
  refine ⟨r251C_haar_self_cover p a,fun e f h => ?_⟩
  cases e <;> cases f
  · rfl
  · exact ((r252C_nontrivial p a).2.2 (fun X => (h X).symm)).elim
  · exact ((r252C_nontrivial p a).2.2 (fun X => h X)).elim
  · rfl

/-- Verschiedene kommutierende Indizes: die erzeugte Gruppe ist die Klein-Vierergruppe
(vier verschiedene Normalformen `I, L_a, T, L_d`, jedes Wort ist eine davon). -/
theorem r252C_haar_klein (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (hne : a ≠ d)
    (hnc : ¬ (R251Cross a d ∨ R251Cross d a)) :
    (∀ X, r251CT (r251CL p a) (r251CL p d) (r251CT (r251CL p a) (r251CL p d) X) = X) ∧
    (∀ x y : Child (TreeN.succ TreeN.one) × Bool,
      (∀ X : R174Vector p, r251CFinNF (r251CL p a) (r251CL p d) TreeN.one x X =
        r251CFinNF (r251CL p a) (r251CL p d) TreeN.one y X) → x = y) ∧
    (∀ w : List Bool, ∃ x : Child (TreeN.succ TreeN.one) × Bool, ∀ X : R174Vector p,
      r251CEval (r251CL p a) (r251CL p d) w X = r251CFinNF (r251CL p a) (r251CL p d) TreeN.one x X) ∧
    (∀ (x y : Child (TreeN.succ TreeN.one) × Bool) (X : R174Vector p),
      r251CFinNF (r251CL p a) (r251CL p d) TreeN.one (r251CFinMul TreeN.one x y) X =
        r251CFinNF (r251CL p a) (r251CL p d) TreeN.one x (r251CFinNF (r251CL p a) (r251CL p d) TreeN.one y X)) := by
  obtain ⟨hP,hcov⟩ := r251C_haar_commuting_cover p a d hnc
  have hLa := r251C_haar_invol p a
  have hLd := r251C_haar_invol p d
  refine ⟨hP,fun x y h => ?_,hcov,r251C_fin_mul _ _ hLa hLd TreeN.one hP⟩
  exact r252C_klein_injective _ _ hLa hLd hP (r252C_nontrivial p a).2.2 (r252C_nontrivial p d).2.2
    (fun he => hne (r252C_reflection_injective p a d he)) x y h

/-! ### Die Tafel `ℤ₂ × ℤ₂` ist eine abelsche Gruppe (Transport über einen treuen Zeugen) -/

abbrev r252CKleinA : OmegaHaarAnchorIndex := ⟨r251CWitO,TreeN.zero⟩

abbrev r252CKleinD : OmegaHaarAnchorIndex := r252CAux r252CKleinA

theorem r252C_klein_witness_ne : r252CKleinA ≠ r252CKleinD := by
  intro h
  have ho : r251CWitO = omegaStep TreeN.zero r251CWitO (r248Arity TreeN.zero) := congrArg OmegaHaarAnchorIndex.root h
  exact omega_not_inCone_child_parent TreeN.zero r251CWitO _ ⟨[],ho.symm⟩

theorem r252C_disjoint_not_cross (a d : OmegaHaarAnchorIndex) (h : R251EdgeDisjoint a d) :
    ¬ (R251Cross a d ∨ R251Cross d a) := by
  intro hc
  obtain ⟨e,m,n,hm,hn⟩ := ((r251_cross_iff_overlap_incomparable a d).mp hc).1
  cases h e with
  | inl ha => exact ha m hm
  | inr hd => exact hd n hn

theorem r252C_klein_witness_faithful (x y : Child (TreeN.succ TreeN.one) × Bool)
    (h : ∀ X : R174Vector r251CWitO, r251CFinNF (r251CL r251CWitO r252CKleinA) (r251CL r251CWitO r252CKleinD) TreeN.one x X =
      r251CFinNF (r251CL r251CWitO r252CKleinA) (r251CL r251CWitO r252CKleinD) TreeN.one y X) : x = y :=
  (r252C_haar_klein r251CWitO r252CKleinA r252CKleinD r252C_klein_witness_ne
    (r252C_disjoint_not_cross _ _ (r252C_aux_disjoint r252CKleinA))).2.1 x y h

theorem r252C_klein_assoc (x y z : Child (TreeN.succ TreeN.one) × Bool) :
    r251CFinMul TreeN.one (r251CFinMul TreeN.one x y) z = r251CFinMul TreeN.one x (r251CFinMul TreeN.one y z) := by
  have hm := (r252C_haar_klein r251CWitO r252CKleinA r252CKleinD r252C_klein_witness_ne
    (r252C_disjoint_not_cross _ _ (r252C_aux_disjoint r252CKleinA))).2.2.2
  apply r252C_klein_witness_faithful
  intro X
  rw [hm, hm, hm, hm]

theorem r252C_klein_comm (x y : Child (TreeN.succ TreeN.one) × Bool) :
    r251CFinMul TreeN.one x y = r251CFinMul TreeN.one y x := by
  obtain ⟨⟨i,hi⟩,e⟩ := x
  obtain ⟨⟨k,hk⟩,f⟩ := y
  rcases r252C_lt_two_cases i hi with h1|h1 <;> rcases r252C_lt_two_cases k hk with h2|h2 <;>
    subst h1 <;> subst h2 <;> cases e <;> cases f <;> rfl

theorem r252C_klein_square (x : Child (TreeN.succ TreeN.one) × Bool) :
    r251CFinMul TreeN.one x x = r251CFinOne TreeN.one := by
  obtain ⟨⟨i,hi⟩,e⟩ := x
  rcases r252C_lt_two_cases i hi with h1|h1 <;> subst h1 <;> cases e <;> rfl

/-! ## Teilbarkeitskern der Restklassenreduktion -/

theorem r252C_iter_mul_period {V : Type} (f : V → V) (Q : TreeN)
    (hP : ∀ X, UnaryPath.iterate f (TreeN.succ Q) X = X) (m : TreeN) (X : V) :
    UnaryPath.iterate f (m * TreeN.succ Q) X = X := by
  induction m with
  | nil => rfl
  | cons c m ih =>
    show UnaryPath.iterate f (TreeN.succ Q + m * TreeN.succ Q) X = X
    rw [r251C_iterate_add, ih, hP]

section R252CDiv

variable {V : Type} (L R : V → V) (hL : ∀ X, L (L X) = X) (hR : ∀ X, R (R X) = X)

include hL hR in
/-- Vielfache der Periode wirken trivial. -/
theorem r252C_rot_mul_period (Q : TreeN) (hP : ∀ X, UnaryPath.iterate (r251CT L R) (TreeN.succ Q) X = X)
    (q : TreeZ) (X : V) : r251CRot L R (q * TreeZ.ofN (TreeN.succ Q)) X = X := by
  have hS : ∀ X, UnaryPath.iterate (r251CS L R) (TreeN.succ Q) X = X := by
    intro X
    calc _ = UnaryPath.iterate (r251CS L R) (TreeN.succ Q) (UnaryPath.iterate (r251CT L R) (TreeN.succ Q) X) := by
          rw [hP]
      _ = X := r251C_iter_S_T L R hL hR _ X
  induction q using TreeZ.ind_mk with | h m n => ?_
  show r251CRot L R (TreeZ.mkZ m n * TreeZ.mkZ (TreeN.succ Q) TreeN.zero) X = X
  rw [TreeZ.mul_mk, r251C_rot_mk L R hL hR, TreeN.mul_zero, TreeN.mul_zero, TreeN.add_zero]
  show UnaryPath.iterate (r251CT L R) (m * TreeN.succ Q) (UnaryPath.iterate (r251CS L R) (n * TreeN.succ Q) X) = X
  rw [r252C_iter_mul_period _ Q hS, r252C_iter_mul_period _ Q hP]

end R252CDiv

theorem r252C_negN_eq (Q m : TreeN) : r251CNegN Q m = m * Q := by
  induction m with
  | nil => rfl
  | cons c m ih =>
    show Q + r251CNegN Q m = Q + m * Q
    rw [ih]

/-- Division mit Rest in `TreeN`: `n = Red n + k·(Q+1)`. -/
theorem r252C_redN_decomp (Q n : TreeN) : ∃ k : TreeN, n = r251CRedN Q n + k * TreeN.succ Q := by
  induction n with
  | nil => exact ⟨TreeN.zero,rfl⟩
  | cons c n ih =>
    cases c
    obtain ⟨k,hk⟩ := ih
    show ∃ k', TreeN.succ n = r251CStep Q (r251CRedN Q n) + k' * TreeN.succ Q
    unfold r251CStep
    cases TreeN.decEq (r251CRedN Q n) Q with
    | isTrue he =>
      rw [ite_eq_left he]
      refine ⟨TreeN.succ k,?_⟩
      show TreeN.succ n = TreeN.succ (Q + k * TreeN.succ Q)
      rw [he] at hk
      exact congrArg TreeN.succ hk
    | isFalse he =>
      rw [ite_eq_right he]
      refine ⟨k,?_⟩
      show TreeN.succ n = TreeN.succ (r251CRedN Q n + k * TreeN.succ Q)
      exact congrArg TreeN.succ hk

/-- Division mit Rest in `TreeZ`: `z = Red z + q·(Q+1)`. -/
theorem r252C_red_decomp (Q : TreeN) (z : TreeZ) :
    ∃ q : TreeZ, z = TreeZ.ofN (r251CRed Q z) + q * TreeZ.ofN (TreeN.succ Q) := by
  obtain ⟨k,hk⟩ := r252C_redN_decomp Q (z.pos + r251CNegN Q z.neg)
  have hk' : TreeZ.ofN z.pos + TreeZ.ofN z.neg * TreeZ.ofN Q =
      TreeZ.ofN (r251CRed Q z) + TreeZ.ofN k * TreeZ.ofN (TreeN.succ Q) := by
    rw [← TreeZ.ofN_mul, ← TreeZ.ofN_mul, ← TreeZ.ofN_add, ← TreeZ.ofN_add, ← r252C_negN_eq Q z.neg]
    exact congrArg TreeZ.ofN hk
  have hz : z = TreeZ.ofN z.pos + -TreeZ.ofN z.neg := (TreeZ.mkZ_self z).symm.trans (TreeZ.mkZ_eq_sub _ _)
  have hs : TreeZ.ofN (TreeN.succ Q) = TreeZ.ofN Q + 𝟙 := by
    rw [← TreeZ.ofN_one, ← TreeZ.ofN_add]
    apply congrArg TreeZ.ofN
    show TreeN.succ Q = Q + TreeN.succ TreeN.zero
    rw [TreeN.add_succ, TreeN.add_zero]
  have hN : TreeZ.ofN z.neg * TreeZ.ofN (TreeN.succ Q) = TreeZ.ofN z.neg * TreeZ.ofN Q + TreeZ.ofN z.neg := by
    rw [hs, left_distrib, mul_one]
  refine ⟨TreeZ.ofN k + -TreeZ.ofN z.neg,?_⟩
  calc z = TreeZ.ofN z.pos + -TreeZ.ofN z.neg := hz
    _ = (TreeZ.ofN z.pos + TreeZ.ofN z.neg * TreeZ.ofN Q) +
          -(TreeZ.ofN z.neg * TreeZ.ofN Q + TreeZ.ofN z.neg) := by
        rw [neg_add, add_assoc, ← add_assoc (TreeZ.ofN z.neg * TreeZ.ofN Q), add_neg_cancel, zero_add]
    _ = (TreeZ.ofN (r251CRed Q z) + TreeZ.ofN k * TreeZ.ofN (TreeN.succ Q)) +
          -(TreeZ.ofN z.neg * TreeZ.ofN (TreeN.succ Q)) := by rw [hk', hN]
    _ = _ := by rw [right_distrib, neg_mul, add_assoc]

theorem r252C_red_eq_dvd (Q : TreeN) (j k : TreeZ) (h : r251CRed Q j = r251CRed Q k) :
    ∃ q : TreeZ, j + -k = q * TreeZ.ofN (TreeN.succ Q) := by
  obtain ⟨qj,hj⟩ := r252C_red_decomp Q j
  obtain ⟨qk,hk⟩ := r252C_red_decomp Q k
  refine ⟨qj + -qk,?_⟩
  rw [hj, hk, h, neg_add, right_distrib, neg_mul, add_assoc,
    add_left_comm (qj * TreeZ.ofN (TreeN.succ Q)), ← add_assoc (TreeZ.ofN (r251CRed Q k)), add_neg_cancel, zero_add]

/-- Rückrichtung über den treuen Ausnahmezeugen (Ordnung genau sechs). -/
theorem r252C_dvd_red_eq (j k q : TreeZ) (h : j + -k = q * TreeZ.ofN (TreeN.succ r251CFive)) :
    r251CRed r251CFive j = r251CRed r251CFive k := by
  obtain ⟨hP,hN⟩ := r251C_haar_exact_six_hyps r251CWitO r251CWitA r251CWitD
    (r251_exceptional_exact_six _ _ _ r251C_witness_exceptional)
  have hLa := r251C_haar_invol r251CWitO r251CWitA
  have hLd := r251C_haar_invol r251CWitO r251CWitD
  have hj : j = q * TreeZ.ofN (TreeN.succ r251CFive) + k := by
    rw [← h, add_assoc, neg_add_cancel, add_zero]
  apply r251C_pow_injective _ _ hLa hLd r251CFive hN _ _ (r251C_red_lt _ j) (r251C_red_lt _ k)
  intro X
  rw [← r251C_rot_red _ _ hLa hLd r251CFive hP, ← r251C_rot_red _ _ hLa hLd r251CFive hP, hj,
    r251C_rot_add _ _ hLa hLd, r252C_rot_mul_period _ _ hLa hLd r251CFive hP]

/-- **Teilbarkeitskern:** `Red₅ j = Red₅ k ⟺ j − k ∈ 6·TreeZ`. -/
theorem r252C_red_iff_dvd (j k : TreeZ) :
    r251CRed r251CFive j = r251CRed r251CFive k ↔ ∃ q : TreeZ, j + -k = q * TreeZ.ofN r247Six :=
  ⟨r252C_red_eq_dvd r251CFive j k,fun ⟨q,h⟩ => r252C_dvd_red_eq j k q h⟩

theorem r252C_normPair_nil_right (x : TreeN) : TreeN.normPair x TreeN.zero = (x,TreeN.zero) := by
  cases x <;> rfl

/-- Verbindung zur vorhandenen Teilbarkeit `RatNF.DvdN` und exakten Division `RatNF.quotZ`. -/
theorem r252C_mul_six_iff_dvdN (x : TreeZ) :
    (∃ q : TreeZ, x = q * TreeZ.ofN r247Six) ↔ RatNF.DvdN r247Six (TreeZ.absN x) := by
  constructor
  · rintro ⟨⟨a,b,hn⟩,rfl⟩
    have hq : (⟨a,b,hn⟩ : TreeZ) = TreeZ.mkZ a b := (TreeZ.mkZ_self _).symm
    rw [hq]
    show RatNF.DvdN r247Six (TreeZ.absN (TreeZ.mkZ a b * TreeZ.mkZ r247Six TreeN.zero))
    rw [TreeZ.mul_mk, TreeN.mul_zero, TreeN.mul_zero, TreeN.add_zero]
    cases hn with
    | inl ha =>
      subst ha
      exact ⟨b,rfl⟩
    | inr hb =>
      subst hb
      refine ⟨a,?_⟩
      show (TreeN.normPair (a * r247Six) (TreeN.zero * r247Six)).1 +
        (TreeN.normPair (a * r247Six) (TreeN.zero * r247Six)).2 = a * r247Six
      rw [show TreeN.zero * r247Six = TreeN.zero from rfl, r252C_normPair_nil_right]
      exact TreeN.add_zero _
  · intro h
    exact ⟨RatNF.quotZ x r247Six,(RatNF.quotZ_mul_of_dvd (TreeN.zero_lt_succ _) h).symm⟩

/-- Ausnahmefall: Kern der Normalformdarstellung `TreeZ × Bool → Operatoren` in Teilbarkeitsform. -/
theorem r252C_haar_d6_kernel_dvd (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (he : R251Exceptional a d)
    (x y : TreeZ × Bool) :
    (∀ X : R174Vector p, r251CNF (r251CL p a) (r251CL p d) x X = r251CNF (r251CL p a) (r251CL p d) y X) ↔
      x.2 = y.2 ∧ ∃ q : TreeZ, x.1 + -y.1 = q * TreeZ.ofN r247Six := by
  rw [(r251C_haar_dihedral_twelve p a d he).2.2.2.2 x y, r252C_red_iff_dvd]

end LocalStar.Rootless
