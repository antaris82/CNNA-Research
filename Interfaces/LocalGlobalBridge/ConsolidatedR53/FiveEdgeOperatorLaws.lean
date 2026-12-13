/-
R53 · Claude host review: kernel candidate for the laws of the marked ambient signed five-cycle.
Contents: verbatim copies of PHASE_II/RESEARCH_R53/STAGED/R53FiveEdgeAmbientOperator.lean (definitions)
and R53SignedShellEmbedding.lean (finite embedding)
plus the operator laws. Status: kandidat.
-/
import Rootless_Global.G593HaarFiniteEdgeProjection
import ConsolidatedR51.SignedFiveCycle

open CSR CRing TField TOField TreeR ListOps FinSum

namespace LocalStar.Rootless.R53


abbrev FiveReal := TreeR QStar × TreeR QStar × TreeR QStar × TreeR QStar × TreeR QStar

/-- An orthogonal signed five-cycle on five REAL coefficients. Its
underlying matrix is the same rational one as R51.signedCycle. -/
def signedCycleReal (x : FiveReal) : FiveReal :=
  (-x.2.2.2.2, -x.1, x.2.1, x.2.2.1, x.2.2.2.1)

/-- A marking by five ordered primitive edges; the nonduplication proof is
separate and explicitly required by all claimed orthogonality results. -/
structure FiveEdgeMark where
  e0 : OmegaOrientedEdge TreeN.zero
  e1 : OmegaOrientedEdge TreeN.zero
  e2 : OmegaOrientedEdge TreeN.zero
  e3 : OmegaOrientedEdge TreeN.zero
  e4 : OmegaOrientedEdge TreeN.zero
  nodup : NodupL [e0,e1,e2,e3,e4]

def selectedEdges (M : FiveEdgeMark) : List (OmegaOrientedEdge TreeN.zero) :=
  [M.e0,M.e1,M.e2,M.e3,M.e4]

def readFive (p : OmegaNode TreeN.zero) (M : FiveEdgeMark)
    (U : OmegaHaarNamedEnergyCompletion p) : FiveReal :=
  (r164EdgeCoord p U M.e0, r164EdgeCoord p U M.e1,
   r164EdgeCoord p U M.e2, r164EdgeCoord p U M.e3, r164EdgeCoord p U M.e4)

def writeFive (p : OmegaNode TreeN.zero) (M : FiveEdgeMark)
    (x : FiveReal) : OmegaHaarNamedEnergyCompletion p :=
  omegaHaarCompletion_add p
    (omegaHaarCompletion_scale p x.1 (r163EdgeUnit p M.e0))
    (omegaHaarCompletion_add p
      (omegaHaarCompletion_scale p x.2.1 (r163EdgeUnit p M.e1))
      (omegaHaarCompletion_add p
        (omegaHaarCompletion_scale p x.2.2.1 (r163EdgeUnit p M.e2))
        (omegaHaarCompletion_add p
          (omegaHaarCompletion_scale p x.2.2.2.1 (r163EdgeUnit p M.e3))
          (omegaHaarCompletion_scale p x.2.2.2.2 (r163EdgeUnit p M.e4)))))

/-- An ACTUAL endomorphism on H_p. No extra existence or completion assumption
is used to define it. Dependence on the five-edge marking is explicit. -/
def ambientSignedCycle (p : OmegaNode TreeN.zero) (M : FiveEdgeMark)
    (U : OmegaHaarNamedEnergyCompletion p) : OmegaHaarNamedEnergyCompletion p :=
  omegaHaarCompletion_add p
    (omegaHaarCompletion_difference p U (r164EdgeProjection p (selectedEdges M) U))
    (writeFive p M (signedCycleReal (readFive p M U)))

/-- A marked isometric chart is the exact four-to-five Gram embedding,
now interpreted on five primitive orthonormal edge units of H_p. -/
def markedShellChart (p : OmegaNode TreeN.zero) (M : FiveEdgeMark)
    (a : Child four → QStar) : OmegaHaarNamedEnergyCompletion p :=
  writeFive p M
    (TreeR.ofQ (sumC four a), TreeR.ofQ (a q1),
     TreeR.ofQ (a q2), TreeR.ofQ (a q3), TreeR.ofQ (a q4))


/-! ## Operator laws (Claude, R53 host review) -/

section Laws
variable (p : OmegaNode TreeN.zero) (M : FiveEdgeMark)

local notation "cd" => r164EdgeCoord p

theorem cd_add (A B : OmegaHaarNamedEnergyCompletion p) (f : OmegaOrientedEdge TreeN.zero) :
    cd (omegaHaarCompletion_add p A B) f = cd A f + cd B f :=
  omegaHaarCompletion_pair_add_left p A B _

theorem cd_scale (r : TreeR QStar) (A : OmegaHaarNamedEnergyCompletion p)
    (f : OmegaOrientedEdge TreeN.zero) :
    cd (omegaHaarCompletion_scale p r A) f = r * cd A f :=
  omegaHaarCompletion_pair_scale_left p A _ r

theorem cd_diff (A B : OmegaHaarNamedEnergyCompletion p) (f : OmegaOrientedEdge TreeN.zero) :
    cd (omegaHaarCompletion_difference p A B) f = cd A f + -cd B f :=
  omegaHaarCompletion_pair_difference_left p A B _

theorem cd_unit_self (e : OmegaOrientedEdge TreeN.zero) : cd (r163EdgeUnit p e) e = 𝟙 :=
  r163EdgeUnit_pair_self p e

theorem cd_unit_other (e f : OmegaOrientedEdge TreeN.zero) (h : f ≠ e) :
    cd (r163EdgeUnit p e) f = 𝟘 :=
  r163EdgeUnit_pair_distinct p e f h

theorem cd_writeFive (x : FiveReal) (f : OmegaOrientedEdge TreeN.zero) :
    cd (writeFive p M x) f =
      x.1 * cd (r163EdgeUnit p M.e0) f + (x.2.1 * cd (r163EdgeUnit p M.e1) f +
      (x.2.2.1 * cd (r163EdgeUnit p M.e2) f + (x.2.2.2.1 * cd (r163EdgeUnit p M.e3) f +
       x.2.2.2.2 * cd (r163EdgeUnit p M.e4) f))) := by
  unfold writeFive
  simp only [cd_add, cd_scale]

/-- Pairwise distinctness of the marked edges, read off from `nodup`. -/
theorem mark_ne (M : FiveEdgeMark) :
    M.e1 ≠ M.e0 ∧ M.e2 ≠ M.e0 ∧ M.e3 ≠ M.e0 ∧ M.e4 ≠ M.e0 ∧
    M.e2 ≠ M.e1 ∧ M.e3 ≠ M.e1 ∧ M.e4 ≠ M.e1 ∧
    M.e3 ≠ M.e2 ∧ M.e4 ≠ M.e2 ∧ M.e4 ≠ M.e3 := by
  obtain ⟨h0, h1, h2, h3, _⟩ := M.nodup
  simp only [InL] at h0 h1 h2 h3
  exact ⟨fun h => h0 (Or.inl h.symm), fun h => h0 (Or.inr (Or.inl h.symm)),
    fun h => h0 (Or.inr (Or.inr (Or.inl h.symm))), fun h => h0 (Or.inr (Or.inr (Or.inr (Or.inl h.symm)))),
    fun h => h1 (Or.inl h.symm), fun h => h1 (Or.inr (Or.inl h.symm)),
    fun h => h1 (Or.inr (Or.inr (Or.inl h.symm))),
    fun h => h2 (Or.inl h.symm), fun h => h2 (Or.inr (Or.inl h.symm)),
    fun h => h3 (Or.inl h.symm)⟩

theorem writeFive_coord_out (x : FiveReal) (f : OmegaOrientedEdge TreeN.zero)
    (hf : ¬ InL f (selectedEdges M)) : cd (writeFive p M x) f = 𝟘 := by
  simp only [selectedEdges, InL, not_or] at hf
  obtain ⟨h0, h1, h2, h3, h4, _⟩ := hf
  rw [cd_writeFive, cd_unit_other p _ _ h0, cd_unit_other p _ _ h1, cd_unit_other p _ _ h2,
    cd_unit_other p _ _ h3, cd_unit_other p _ _ h4]
  simp only [mul_zero, add_zero]

theorem readFive_writeFive (x : FiveReal) : readFive p M (writeFive p M x) = x := by
  obtain ⟨n10, n20, n30, n40, n21, n31, n41, n32, n42, n43⟩ := mark_ne M
  rcases x with ⟨a, b, c, d, e⟩
  unfold readFive
  simp only [cd_writeFive, cd_unit_self, cd_unit_other p _ _ n10, cd_unit_other p _ _ n20,
    cd_unit_other p _ _ n30, cd_unit_other p _ _ n40, cd_unit_other p _ _ n21,
    cd_unit_other p _ _ n31, cd_unit_other p _ _ n41, cd_unit_other p _ _ n32,
    cd_unit_other p _ _ n42, cd_unit_other p _ _ n43,
    cd_unit_other p _ _ (Ne.symm n10), cd_unit_other p _ _ (Ne.symm n20),
    cd_unit_other p _ _ (Ne.symm n30), cd_unit_other p _ _ (Ne.symm n40),
    cd_unit_other p _ _ (Ne.symm n21), cd_unit_other p _ _ (Ne.symm n31),
    cd_unit_other p _ _ (Ne.symm n41), cd_unit_other p _ _ (Ne.symm n32),
    cd_unit_other p _ _ (Ne.symm n42), cd_unit_other p _ _ (Ne.symm n43),
    mul_one, mul_zero, add_zero, zero_add]

theorem projection_coord_in (U : OmegaHaarNamedEnergyCompletion p)
    (f : OmegaOrientedEdge TreeN.zero) (hf : InL f (selectedEdges M)) :
    cd (r164EdgeProjection p (selectedEdges M) U) f = cd U f :=
  r164EdgeSum_coord_in p _ M.nodup _ f hf

theorem projection_coord_out (U : OmegaHaarNamedEnergyCompletion p)
    (f : OmegaOrientedEdge TreeN.zero) (hf : ¬ InL f (selectedEdges M)) :
    cd (r164EdgeProjection p (selectedEdges M) U) f = 𝟘 :=
  r164EdgeSum_coord_out p _ M.nodup _ f hf

/-- Off the marking, the operator does not change any edge coordinate. -/
theorem ambient_coord_out (U : OmegaHaarNamedEnergyCompletion p)
    (f : OmegaOrientedEdge TreeN.zero) (hf : ¬ InL f (selectedEdges M)) :
    cd (ambientSignedCycle p M U) f = cd U f := by
  unfold ambientSignedCycle
  rw [cd_add, cd_diff, projection_coord_out p M U f hf, writeFive_coord_out p M _ f hf,
    neg_zero, add_zero, add_zero]

/-- On the marking, the operator acts by the signed five-cycle. -/
theorem readFive_ambient (U : OmegaHaarNamedEnergyCompletion p) :
    readFive p M (ambientSignedCycle p M U) = signedCycleReal (readFive p M U) := by
  have key : ∀ f, InL f (selectedEdges M) →
      cd (ambientSignedCycle p M U) f =
        cd (writeFive p M (signedCycleReal (readFive p M U))) f := by
    intro f hf
    unfold ambientSignedCycle
    rw [cd_add, cd_diff, projection_coord_in p M U f hf, add_neg_cancel, zero_add]
  have hw := readFive_writeFive p M (signedCycleReal (readFive p M U))
  rw [← hw]
  unfold readFive
  rw [key M.e0 (Or.inl rfl), key M.e1 (Or.inr (Or.inl rfl)),
    key M.e2 (Or.inr (Or.inr (Or.inl rfl))), key M.e3 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
    key M.e4 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))]
  rfl

theorem signedCycleReal_fifth (x : FiveReal) :
    signedCycleReal (signedCycleReal (signedCycleReal (signedCycleReal (signedCycleReal x)))) = x := by
  rcases x with ⟨a, b, c, d, e⟩
  simp only [signedCycleReal, neg_neg]

/-- **Periodicity:** the marked ambient operator has fifth power the identity on all of `H_p`. -/
theorem ambientSignedCycle_fifth (U : OmegaHaarNamedEnergyCompletion p) :
    ambientSignedCycle p M (ambientSignedCycle p M (ambientSignedCycle p M
      (ambientSignedCycle p M (ambientSignedCycle p M U)))) = U := by
  apply r164EdgeCoord_ext p
  intro f
  cases hm : memB f (selectedEdges M) with
  | false =>
      have hf := (memB_false_iff f _).mp hm
      rw [ambient_coord_out p M _ f hf, ambient_coord_out p M _ f hf, ambient_coord_out p M _ f hf,
        ambient_coord_out p M _ f hf, ambient_coord_out p M _ f hf]
  | true =>
      have hr : readFive p M (ambientSignedCycle p M (ambientSignedCycle p M (ambientSignedCycle p M
          (ambientSignedCycle p M (ambientSignedCycle p M U))))) = readFive p M U := by
        rw [readFive_ambient, readFive_ambient, readFive_ambient, readFive_ambient,
          readFive_ambient, signedCycleReal_fifth]
      have hf := (memB_iff f _).mp hm
      simp only [selectedEdges, InL] at hf
      unfold readFive at hr
      rcases hf with h | h | h | h | h | h
      · subst h; exact congrArg (fun t => t.1) hr
      · subst h; exact congrArg (fun t => t.2.1) hr
      · subst h; exact congrArg (fun t => t.2.2.1) hr
      · subst h; exact congrArg (fun t => t.2.2.2.1) hr
      · subst h; exact congrArg (fun t => t.2.2.2.2) hr
      · exact h.elim

/-- On vectors supported on the marking, the operator is exactly the signed cycle. -/
theorem ambient_writeFive (x : FiveReal) :
    ambientSignedCycle p M (writeFive p M x) = writeFive p M (signedCycleReal x) := by
  apply r164EdgeCoord_ext p
  intro f
  cases hm : memB f (selectedEdges M) with
  | false =>
      have hf := (memB_false_iff f _).mp hm
      rw [ambient_coord_out p M _ f hf, writeFive_coord_out p M _ f hf,
        writeFive_coord_out p M _ f hf]
  | true =>
      have hr : readFive p M (ambientSignedCycle p M (writeFive p M x)) =
          readFive p M (writeFive p M (signedCycleReal x)) := by
        rw [readFive_ambient, readFive_writeFive, readFive_writeFive]
      have hf := (memB_iff f _).mp hm
      simp only [selectedEdges, InL] at hf
      unfold readFive at hr
      rcases hf with h | h | h | h | h | h
      · subst h; exact congrArg (fun t => t.1) hr
      · subst h; exact congrArg (fun t => t.2.1) hr
      · subst h; exact congrArg (fun t => t.2.2.1) hr
      · subst h; exact congrArg (fun t => t.2.2.2.1) hr
      · subst h; exact congrArg (fun t => t.2.2.2.2) hr
      · exact h.elim

end Laws



/-- The sign on the parent coordinate is precisely what changes the
permutation representation of the shell into the signed five-cycle. -/
def toFive (z : Option (Child four) → QStar) : R51.FiveQ :=
  (-z none, z (some q1), z (some q2), z (some q3), z (some q4))

def embed (a : Child four → QStar) : R51.FiveQ :=
  toFive (Shell.shellZ a)

theorem toFive_pair (z w : Option (Child four) → QStar) :
    R51.coordPair (toFive z) (toFive w) = Shell.odot z w := by
  change (-z none) * (-w none) +
    (z (some q1) * w (some q1) +
      (z (some q2) * w (some q2) +
        (z (some q3) * w (some q3) + z (some q4) * w (some q4)))) =
    z none * w none +
      (𝟘 + z (some q1) * w (some q1) + z (some q2) * w (some q2) +
        z (some q3) * w (some q3) + z (some q4) * w (some q4))
  simp only [neg_mul_neg, zero_add, add_assoc]

theorem embed_gram (a b : Child four → QStar) :
    R51.coordPair (embed a) (embed b) = Shell.gramQuad a b := by
  unfold embed
  rw [toFive_pair, Shell.odot_shellZ]

theorem toFive_cox (z : Option (Child four) → QStar) :
    R51.signedCycle (toFive z) = toFive (Shell.cox z) := by
  apply Prod.ext
  · change -(z (some q4)) = -(Shell.cox z none)
    simp only [Shell.cox_apply, show Shell.cyc5rev none = some q4 from by decide]
  · apply Prod.ext
    · change -(-z none) = Shell.cox z (some q1)
      simp only [Shell.cox_apply, show Shell.cyc5rev (some q1) = none from by decide, neg_neg]
    · apply Prod.ext
      · change z (some q1) = Shell.cox z (some q2)
        simp only [Shell.cox_apply, show Shell.cyc5rev (some q2) = some q1 from by decide]
      · apply Prod.ext
        · change z (some q2) = Shell.cox z (some q3)
          simp only [Shell.cox_apply, show Shell.cyc5rev (some q3) = some q2 from by decide]
        · change z (some q3) = Shell.cox z (some q4)
          simp only [Shell.cox_apply, show Shell.cyc5rev (some q4) = some q3 from by decide]

theorem embed_intertwines_coxeter (a : Child four → QStar) :
    R51.signedCycle (embed a) = embed (Cliff.coxF a) := by
  unfold embed
  rw [toFive_cox, Cliff.shellZ_coxF]

theorem embed_coxeter_isometry (a b : Child four → QStar) :
    Shell.gramQuad (Cliff.coxF a) (Cliff.coxF b) = Shell.gramQuad a b := by
  calc
    _ = R51.coordPair (embed (Cliff.coxF a)) (embed (Cliff.coxF b)) :=
      (embed_gram _ _).symm
    _ = R51.coordPair (R51.signedCycle (embed a)) (R51.signedCycle (embed b)) := by
      rw [embed_intertwines_coxeter, embed_intertwines_coxeter]
    _ = R51.coordPair (embed a) (embed b) :=
      R51.signedCycle_preserves_coordPair _ _
    _ = Shell.gramQuad a b := embed_gram _ _


/-! ## Isometry and Coxeter intertwining (Claude, R53 host review) -/

section Laws2
variable (p : OmegaNode TreeN.zero) (M : FiveEdgeMark)

local notation "cd" => r164EdgeCoord p
local notation "pr" => omegaHaarCompletion_pair p

theorem pair_unit_eq (A : OmegaHaarNamedEnergyCompletion p) (e : OmegaOrientedEdge TreeN.zero) :
    pr A (r163EdgeUnit p e) = cd A e := rfl

theorem proj_eq_write (U : OmegaHaarNamedEnergyCompletion p) :
    r164EdgeProjection p (selectedEdges M) U = writeFive p M (readFive p M U) := by
  unfold r164EdgeProjection selectedEdges writeFive readFive
  simp only [r164EdgeSum]
  rw [omegaHaarCompletion_add_zero]

theorem decomp (U W : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_add p (omegaHaarCompletion_difference p U W) W = U := by
  unfold omegaHaarCompletion_difference
  rw [omegaHaarCompletion_add_assoc, omegaHaarCompletion_add_comm p (omegaHaarCompletion_neg p W) W,
    omegaHaarCompletion_add_neg_cancel, omegaHaarCompletion_add_zero]

theorem pair_write_right (A : OmegaHaarNamedEnergyCompletion p) (y : FiveReal) :
    pr A (writeFive p M y) =
      y.1 * cd A M.e0 + (y.2.1 * cd A M.e1 + (y.2.2.1 * cd A M.e2 +
        (y.2.2.2.1 * cd A M.e3 + y.2.2.2.2 * cd A M.e4))) := by
  unfold writeFive
  simp only [omegaHaarCompletion_pair_add_right, omegaHaarCompletion_pair_scale_right, pair_unit_eq]

theorem complement_coord (U : OmegaHaarNamedEnergyCompletion p) (f : OmegaOrientedEdge TreeN.zero)
    (hf : InL f (selectedEdges M)) :
    cd (omegaHaarCompletion_difference p U (r164EdgeProjection p (selectedEdges M) U)) f = 𝟘 := by
  rw [cd_diff, projection_coord_in p M U f hf, add_neg_cancel]

theorem complement_orth (U : OmegaHaarNamedEnergyCompletion p) (y : FiveReal) :
    pr (omegaHaarCompletion_difference p U (r164EdgeProjection p (selectedEdges M) U))
      (writeFive p M y) = 𝟘 := by
  rw [pair_write_right, complement_coord p M U _ (Or.inl rfl),
    complement_coord p M U _ (Or.inr (Or.inl rfl)),
    complement_coord p M U _ (Or.inr (Or.inr (Or.inl rfl))),
    complement_coord p M U _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
    complement_coord p M U _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))]
  simp only [mul_zero, add_zero]

def coordPairReal (x y : FiveReal) : TreeR QStar :=
  x.1*y.1 + (x.2.1*y.2.1 + (x.2.2.1*y.2.2.1 + (x.2.2.2.1*y.2.2.2.1 + x.2.2.2.2*y.2.2.2.2)))

theorem pair_write_write (x y : FiveReal) :
    pr (writeFive p M x) (writeFive p M y) = coordPairReal y x := by
  rw [pair_write_right]
  have h := readFive_writeFive p M x
  unfold readFive at h
  rcases x with ⟨a, b, c, d, e⟩
  simp only [Prod.mk.injEq] at h
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  rw [h0, h1, h2, h3, h4]
  rfl

theorem signedCycleReal_coordPair (x y : FiveReal) :
    coordPairReal (signedCycleReal x) (signedCycleReal y) = coordPairReal x y := by
  rcases x with ⟨a, b, c, d, e⟩
  rcases y with ⟨A, B, C, D, E⟩
  change (-e)*(-E) + ((-a)*(-A) + (b*B + (c*C + d*D))) =
    a*A + (b*B + (c*C + (d*D + e*E)))
  rw [neg_mul_neg, neg_mul_neg]
  rw [add_comm (e*E), add_assoc, add_assoc, add_assoc]

theorem pair_split (A B W1 W2 : OmegaHaarNamedEnergyCompletion p)
    (h1 : pr A W2 = 𝟘) (h2 : pr B W1 = 𝟘) :
    pr (omegaHaarCompletion_add p A W1) (omegaHaarCompletion_add p B W2) = pr A B + pr W1 W2 := by
  rw [omegaHaarCompletion_pair_add_left, omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_add_right, h1, omegaHaarCompletion_pair_comm p W1 B, h2,
    add_zero, zero_add]

/-- **Isometry:** the marked ambient operator preserves the energy pairing on all of `H_p`. -/
theorem ambientSignedCycle_isometry (U V : OmegaHaarNamedEnergyCompletion p) :
    pr (ambientSignedCycle p M U) (ambientSignedCycle p M V) = pr U V := by
  have hU : omegaHaarCompletion_add p
      (omegaHaarCompletion_difference p U (r164EdgeProjection p (selectedEdges M) U))
      (writeFive p M (readFive p M U)) = U := by
    rw [← proj_eq_write]; exact decomp p U _
  have hV : omegaHaarCompletion_add p
      (omegaHaarCompletion_difference p V (r164EdgeProjection p (selectedEdges M) V))
      (writeFive p M (readFive p M V)) = V := by
    rw [← proj_eq_write]; exact decomp p V _
  have lhs : pr (ambientSignedCycle p M U) (ambientSignedCycle p M V) =
      pr (omegaHaarCompletion_difference p U (r164EdgeProjection p (selectedEdges M) U))
         (omegaHaarCompletion_difference p V (r164EdgeProjection p (selectedEdges M) V)) +
      coordPairReal (signedCycleReal (readFive p M V)) (signedCycleReal (readFive p M U)) := by
    unfold ambientSignedCycle
    rw [pair_split p _ _ _ _ (complement_orth p M U _) (complement_orth p M V _), pair_write_write]
  have rhs : pr U V =
      pr (omegaHaarCompletion_difference p U (r164EdgeProjection p (selectedEdges M) U))
         (omegaHaarCompletion_difference p V (r164EdgeProjection p (selectedEdges M) V)) +
      coordPairReal (readFive p M V) (readFive p M U) := by
    have e : omegaHaarCompletion_pair p
        (omegaHaarCompletion_add p
          (omegaHaarCompletion_difference p U (r164EdgeProjection p (selectedEdges M) U))
          (writeFive p M (readFive p M U)))
        (omegaHaarCompletion_add p
          (omegaHaarCompletion_difference p V (r164EdgeProjection p (selectedEdges M) V))
          (writeFive p M (readFive p M V))) = pr U V := by rw [hU, hV]
    rw [← e, pair_split p _ _ _ _ (complement_orth p M U _) (complement_orth p M V _),
      pair_write_write]
  rw [lhs, rhs, signedCycleReal_coordPair]

def ofQFive (y : R51.FiveQ) : FiveReal :=
  (TreeR.ofQ y.1, TreeR.ofQ y.2.1, TreeR.ofQ y.2.2.1, TreeR.ofQ y.2.2.2.1, TreeR.ofQ y.2.2.2.2)

theorem signedCycleReal_ofQ (y : R51.FiveQ) :
    signedCycleReal (ofQFive y) = ofQFive (R51.signedCycle y) := by
  rcases y with ⟨a, b, c, d, e⟩
  simp only [signedCycleReal, ofQFive, R51.signedCycle, TreeR.ofQ_neg]

theorem markedShellChart_eq (a : Child four → QStar) :
    markedShellChart p M a = writeFive p M (ofQFive (embed a)) := by
  unfold markedShellChart ofQFive embed toFive
  simp only [Shell.shellZ, neg_neg]

/-- **Intertwining:** on the marked shell chart, the ambient operator is the shell Coxeter element. -/
theorem ambient_markedShellChart (a : Child four → QStar) :
    ambientSignedCycle p M (markedShellChart p M a) = markedShellChart p M (Cliff.coxF a) := by
  rw [markedShellChart_eq, markedShellChart_eq, ambient_writeFive, signedCycleReal_ofQ,
    embed_intertwines_coxeter]

end Laws2

end LocalStar.Rootless.R53

#print axioms LocalStar.Rootless.R53.readFive_writeFive
#print axioms LocalStar.Rootless.R53.ambient_coord_out
#print axioms LocalStar.Rootless.R53.readFive_ambient
#print axioms LocalStar.Rootless.R53.ambientSignedCycle_fifth
#print axioms LocalStar.Rootless.R53.ambient_writeFive
#print axioms LocalStar.Rootless.R53.ambientSignedCycle_isometry
#print axioms LocalStar.Rootless.R53.ambient_markedShellChart
#print axioms LocalStar.Rootless.R53.embed_intertwines_coxeter
