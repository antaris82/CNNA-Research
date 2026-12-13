-- R67C (Claude): the completeness boundary of the named Haar completion, fixed
-- as a sandwich:
--   ChoiceNN  ⇒  Haar class-sequence completeness  ⇒  UnrestrictedCompleteness QStar.
-- The second arrow embeds an arbitrary real Cauchy sequence (with modulus) as
-- the multiples `f n · U₀` of one concrete Haar class `U₀` (unit gradient on a
-- single primitive edge) and reads the limit off at that edge.  No choice, no
-- division, no square root.  Consequently: a choice-free proof of Haar
-- class-sequence completeness would yield a choice-free proof that the quotient
-- Cauchy reals `TreeR QStar` are complete for quotient sequences.
import ConsolidatedR58.HaarStrongClosedOfChoice
import Rootless_Global.G747UnrestrictedRealGradientIntegration
import Rootless_Global.G546HaarTrackedEnergyCompletion
import Rootless_Global.G553HaarCompletionRealScaling
import Rootless_Global.G508PrimitiveTraceFiniteSupport
import LocalStar.PolyIdentity
import Rootless_Global.G282OneEdgeRealEmbedding
import Rootless_Global.G324FiniteRealEdgeIntegration
import Rootless_Global.G0j45EdgewiseLimitUniqueness

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar.Rootless

open Energy

/-! ### 1. Ring identities (kernel-checked certificates) -/

section Identities

open PolyId

def r67C_X0 : PE := PE.var TreeN.zero
def r67C_X1 : PE := PE.var (TreeN.succ TreeN.zero)
def r67C_X2 : PE := PE.var (TreeN.succ (TreeN.succ TreeN.zero))
def r67C_X3 : PE := PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))
def r67C_X4 : PE := PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))

theorem r67C_c1 : polyCheck (r67C_X0 * r67C_X2 + -(r67C_X1 * r67C_X2))
    ((r67C_X0 + -r67C_X1) * r67C_X2) = true := by decide +kernel
theorem r67C_c2 : polyCheck (r67C_X0 * r67C_X0 + -(r67C_X1 * r67C_X1))
    ((r67C_X0 + -r67C_X1) * (r67C_X0 + -(-r67C_X1))) = true := by decide +kernel
theorem r67C_c3 : polyCheck (r67C_X0 * r67C_X0 + -(r67C_X1 * r67C_X1))
    ((r67C_X0 + -r67C_X1) * ((r67C_X0 + -r67C_X1) + (r67C_X1 + r67C_X1))) = true := by
  decide +kernel
theorem r67C_c4 : polyCheck
    ((r67C_X0 + -(r67C_X2 * r67C_X3)) + -(r67C_X1 + -(r67C_X2 * r67C_X4)))
    ((r67C_X0 + -r67C_X1) + -(r67C_X2 * (r67C_X3 + -r67C_X4))) = true := by decide +kernel
theorem r67C_c5 : polyCheck ((r67C_X0 + r67C_X1) + -r67C_X2)
    (r67C_X1 + -(-(r67C_X0 + -r67C_X2))) = true := by decide +kernel
theorem r67C_c6 : polyCheck ((r67C_X2 + r67C_X1) + -r67C_X0)
    (r67C_X1 + -(r67C_X0 + -r67C_X2)) = true := by decide +kernel
theorem r67C_c7 : polyCheck ((-r67C_X0) * (-r67C_X0)) (r67C_X0 * r67C_X0) = true := by
  decide +kernel

theorem r67C_id1 {K : Type} [CRing K] (a b u : K) : a * u + -(b * u) = (a + -b) * u :=
  polyCheck_sound (lookup [a, b, u]) r67C_c1
theorem r67C_id2 {K : Type} [CRing K] (e x : K) :
    e * e + -(x * x) = (e + -x) * (e + -(-x)) :=
  polyCheck_sound (lookup [e, x]) r67C_c2
theorem r67C_id3 {K : Type} [CRing K] (y e : K) :
    y * y + -(e * e) = (y + -e) * ((y + -e) + (e + e)) :=
  polyCheck_sound (lookup [y, e]) r67C_c3
theorem r67C_id4 {K : Type} [CRing K] (l1 l2 a u1 u2 : K) :
    (l1 + -(a * u1)) + -(l2 + -(a * u2)) = (l1 + -l2) + -(a * (u1 + -u2)) :=
  polyCheck_sound (lookup [l1, l2, a, u1, u2]) r67C_c4
theorem r67C_id5 {K : Type} [CRing K] (c e f : K) :
    (c + e) + -f = e + -(-(c + -f)) :=
  polyCheck_sound (lookup [c, e, f]) r67C_c5
theorem r67C_id6 {K : Type} [CRing K] (c e f : K) :
    (f + e) + -c = e + -(c + -f) :=
  polyCheck_sound (lookup [c, e, f]) r67C_c6
theorem r67C_id7 {K : Type} [CRing K] (y : K) : (-y) * (-y) = y * y :=
  polyCheck_sound (lookup [y]) r67C_c7

end Identities

/-! ### 2. Absolute-value / square comparisons in `TreeR`, constructively -/

theorem r67C_sq_le_of_abs_le (x e : TreeR QStar) (h1 : x ≤ e) (h2 : -x ≤ e) :
    x * x ≤ e * e := by
  rw [TreeR.le_def] at h1 h2 ⊢
  rw [r67C_id2]
  exact TreeR.rnonneg_mul h1 h2

theorem r67C_le_of_sq_le (y e : TreeR QStar) (he : (𝟘 : TreeR QStar) ≤ e)
    (h : y * y ≤ e * e) : y ≤ e := by
  apply TreeR.le_of_not_lt
  intro hlt
  rw [TreeR.lt_def] at hlt
  have he' : TreeR.RNonneg e := by
    rw [TreeR.le_def, neg_zero, add_zero] at he
    exact he
  have hp : TreeR.RPos (y * y + -(e * e)) := by
    rw [r67C_id3]
    exact TreeR.rpos_mul hlt (TreeR.rpos_add_nonneg hlt (TreeR.rnonneg_add he' he'))
  have hlt2 : e * e < y * y := by
    rw [TreeR.lt_def]
    exact hp
  exact TreeR.not_lt_of_le h hlt2

theorem r67C_abs_le_of_sq_le (y e : TreeR QStar) (he : (𝟘 : TreeR QStar) ≤ e)
    (h : y * y ≤ e * e) : y ≤ e ∧ -y ≤ e :=
  ⟨r67C_le_of_sq_le y e he h,
    r67C_le_of_sq_le (-y) e he (by rw [r67C_id7]; exact h)⟩

/-! ### 3. A concrete Haar class: unit gradient on one primitive edge -/

theorem r67C_nodup_single {α : Type} (a : α) : NodupL [a] := ⟨fun h => h, trivial⟩

def r67C_edge : OmegaOrientedEdge TreeN.zero := (OmegaNode.spine TreeZ.zeroZ, TreeN.zero)

def r67C_g (e : OmegaOrientedEdge TreeN.zero) : TreeR QStar := TreeR.ofQ (pt r67C_edge e)

theorem r67C_g_energy_le (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F) :
    SComplex.sumRL F (fun e => r67C_g e * r67C_g e) ≤ TreeR.ofQ 𝟙 := by
  have h := SComplex.sumRL_pt hF r67C_edge r67C_g
  change SComplex.sumRL F (fun e => TreeR.ofQ (pt r67C_edge e) * r67C_g e) ≤ TreeR.ofQ 𝟙
  rw [h]
  change TreeR.ofQ (ind (memB r67C_edge F)) * TreeR.ofQ (pt r67C_edge r67C_edge) ≤ TreeR.ofQ 𝟙
  rw [pt_self, ← TreeR.ofQ_mul, mul_one]
  apply TreeR.ofQ_le_ofQ
  cases memB r67C_edge F with
  | true => exact TOField.le_refl _
  | false => exact TOField.le_of_lt zero_lt_one

theorem r67C_g_squareBound : r28SquareBound r67C_g :=
  ⟨TreeR.ofQ 𝟙, r67C_g_energy_le⟩

def r67C_U0 (p : OmegaNode TreeN.zero) : OmegaPinnedRealEnergyCarrier p :=
  omegaPinnedRealRebase
    (omegaOneEdgeReal (OmegaNode.spine TreeZ.zeroZ) TreeN.zero (-TreeR.ofQ 𝟙)) p

theorem r67C_U0_drop (p : OmegaNode TreeN.zero) (e : OmegaOrientedEdge TreeN.zero) :
    omegaRealEdgeDrop (r67C_U0 p).potential e = r67C_g e := by
  unfold r67C_U0
  rw [omegaPinnedRealRebase_edgeDrop]
  by_cases he : e = r67C_edge
  · subst e
    change omegaRealEdgeDrop
        (omegaOneEdgeReal (OmegaNode.spine TreeZ.zeroZ) TreeN.zero (-TreeR.ofQ 𝟙)).potential
        (OmegaNode.spine TreeZ.zeroZ, TreeN.zero) = TreeR.ofQ (pt r67C_edge r67C_edge)
    rw [omegaOneEdgeReal_drop, neg_neg, pt_self]
  · have hne : e ≠ (OmegaNode.spine TreeZ.zeroZ, TreeN.zero) := he
    rw [omegaOneEdgeReal_drop_outside _ _ _ e hne]
    change (𝟘 : TreeR QStar) = TreeR.ofQ (pt r67C_edge e)
    rw [pt_ne he, TreeR.ofQ_zero]

theorem r67C_U0_energy_le (p : OmegaNode TreeN.zero) (F : List (OmegaOrientedEdge TreeN.zero))
    (hF : NodupL F) : omegaRealEnergyOn (r67C_U0 p).potential F ≤ TreeR.ofQ 𝟙 := by
  have hd : ∀ e : OmegaOrientedEdge TreeN.zero,
      omegaRealEdgeDrop (r67C_U0 p).potential e =
      omegaRealEdgeDrop (r28PinnedIntegral p r67C_g r67C_g_squareBound).potential e := by
    intro e
    rw [r67C_U0_drop, r28PinnedIntegral_edge]
  rw [omegaRealEnergyOn_eq_of_drops _ _ hd]
  change omegaRealEnergyOn (r28GradientIntegral p r67C_g) F ≤ TreeR.ofQ 𝟙
  rw [r28GradientIntegral_energyOn]
  exact r67C_g_energy_le F hF

theorem r67C_U0_haarRep (p : OmegaNode TreeN.zero) :
    ∃ A : OmegaHaarNamedEnergyCompletion p,
      omegaHaarNamedEnergyCompletion_pinned p A = r67C_U0 p := by
  apply (omegaHaarNamedEnergyCompletion_range p (r67C_U0 p)).mpr
  apply omegaRealFiniteGradient_truncationData p (r67C_U0 p).potential [r67C_edge]
    (r67C_nodup_single r67C_edge)
  intro e he
  rw [r67C_U0_drop]
  have hne : e ≠ r67C_edge := fun h => he (Or.inl h)
  change TreeR.ofQ (pt r67C_edge e) = 𝟘
  rw [pt_ne hne]
  rfl

/-! ### 4. Haar class-sequence completeness and the sandwich -/

/-- Completeness of the named Haar completion for sequences of classes with an
explicit Cauchy modulus (the R58 statement without its `ChoiceNN` premise). -/
def r67C_HaarClassComplete (p : OmegaNode TreeN.zero) : Prop :=
  ∀ (A : TreeN → OmegaHaarNamedEnergyCompletion p) (μ : TreeN → TreeN),
    OmegaPinnedRealEnergyCauchy (fun n => omegaHaarNamedEnergyCompletion_pinned p (A n)) μ →
      ∃ L : OmegaHaarNamedEnergyCompletion p, OmegaHaarCompletionConverges p A L

/-- Upper bound (R58): `ChoiceNN` gives Haar class-sequence completeness. -/
theorem r67C_haarClassComplete_of_choice (hc : TreeR.ChoiceNN) (p : OmegaNode TreeN.zero) :
    r67C_HaarClassComplete p :=
  fun A μ h => r56_haarNamed_complete_of_choice p hc A μ h

/-- **Lower bound**: Haar class-sequence completeness (at any anchor) implies
unrestricted completeness of the quotient Cauchy reals for sequences with modulus. -/
theorem r67C_unrestrictedCompleteness_of_haarClassComplete (p : OmegaNode TreeN.zero)
    (H : r67C_HaarClassComplete p) : TreeR.UnrestrictedCompleteness QStar := by
  intro f ν hf
  obtain ⟨A0, hA0⟩ := r67C_U0_haarRep p
  let U := (r67C_U0 p).potential
  let A : TreeN → OmegaHaarNamedEnergyCompletion p :=
    fun n => omegaHaarCompletion_scale p (f n) A0
  have hpin : ∀ n, omegaHaarNamedEnergyCompletion_pinned p (A n) =
      omegaPinnedRealScale (f n) (r67C_U0 p) := by
    intro n
    change omegaHaarNamedEnergyCompletion_pinned p (omegaHaarCompletion_scale p (f n) A0) = _
    rw [omegaHaarCompletion_scale_pinned, hA0]
  -- the class sequence is energy-Cauchy with modulus ν
  have hC : OmegaPinnedRealEnergyCauchy
      (fun n => omegaHaarNamedEnergyCompletion_pinned p (A n)) ν := by
    intro k n m hn hm F hF
    change omegaRealEnergyOn (fun v =>
        (omegaHaarNamedEnergyCompletion_pinned p (A n)).potential v +
        -(omegaHaarNamedEnergyCompletion_pinned p (A m)).potential v) F ≤ TreeR.ofQ (eps k)
    rw [hpin n, hpin m]
    have hfun : (fun v => (omegaPinnedRealScale (f n) (r67C_U0 p)).potential v +
        -(omegaPinnedRealScale (f m) (r67C_U0 p)).potential v) =
        omegaRealScale (f n + -f m) U := by
      funext v
      exact r67C_id1 (f n) (f m) (U v)
    rw [hfun, omegaRealEnergyOn_scale]
    have h1 : f n + -f m ≤ TreeR.ofQ (eps k) := by
      have h := hf k n m hn hm
      rw [TreeR.le_def] at h ⊢
      rw [← r67C_id6 (f n) (TreeR.ofQ (eps k)) (f m)]
      exact h
    have h2 : -(f n + -f m) ≤ TreeR.ofQ (eps k) := by
      have h := hf k m n hm hn
      rw [TreeR.le_def] at h ⊢
      rw [← r67C_id5 (f n) (TreeR.ofQ (eps k)) (f m)]
      exact h
    have hsq := r67C_sq_le_of_abs_le _ _ h1 h2
    have hE := TreeR.mul_le_mul_of_nonneg_left (omegaReal_square_nonneg (f n + -f m))
      (r67C_U0_energy_le p F hF)
    rw [← TreeR.one_def, CSR.mul_one] at hE
    apply TreeR.le_trans hE (TreeR.le_trans hsq _)
    rw [← TreeR.ofQ_mul]
    exact TreeR.ofQ_le_ofQ (epsq_le_eps k)
  obtain ⟨L, hL⟩ := H A ν hC
  let c := omegaRealEdgeDrop (omegaHaarNamedEnergyCompletion_pinned p L).potential r67C_edge
  refine ⟨c, fun k => ?_⟩
  obtain ⟨N, hN⟩ := hL (k + k)
  refine ⟨N, fun n hn => ?_⟩
  have h := hN n hn [r67C_edge] (r67C_nodup_single r67C_edge)
  change omegaRealEnergyOn (fun v =>
      (omegaHaarNamedEnergyCompletion_pinned p L).potential v +
      -(omegaHaarNamedEnergyCompletion_pinned p (A n)).potential v) [r67C_edge] ≤
      TreeR.ofQ (eps (k + k)) at h
  rw [hpin n] at h
  change omegaRealEdgeCost (fun v =>
      (omegaHaarNamedEnergyCompletion_pinned p L).potential v +
      -(f n * U v)) r67C_edge + 𝟘 ≤ TreeR.ofQ (eps (k + k)) at h
  rw [add_zero] at h
  unfold omegaRealEdgeCost at h
  have hd : omegaRealEdgeDrop (fun v =>
      (omegaHaarNamedEnergyCompletion_pinned p L).potential v + -(f n * U v)) r67C_edge =
      c + -f n := by
    unfold omegaRealEdgeDrop
    rw [r67C_id4]
    have hu := r67C_U0_drop p r67C_edge
    unfold omegaRealEdgeDrop at hu
    change _ + -(f n * (U r67C_edge.1 + -U (omegaStep TreeN.zero r67C_edge.1 r67C_edge.2))) = _
    rw [hu]
    change _ + -(f n * TreeR.ofQ (pt r67C_edge r67C_edge)) = _
    rw [pt_self, ← TreeR.one_def, CSR.mul_one]
    rfl
  rw [hd, eps_add, TreeR.ofQ_mul] at h
  have he : (𝟘 : TreeR QStar) ≤ TreeR.ofQ (eps k) :=
    TreeR.ofQ_le_ofQ (eps_nonneg (K := QStar) k)
  obtain ⟨hy1, hy2⟩ := r67C_abs_le_of_sq_le (c + -f n) (TreeR.ofQ (eps k)) he h
  constructor
  · rw [TreeR.le_def] at hy2 ⊢
    rw [r67C_id5 c (TreeR.ofQ (eps k)) (f n)]
    exact hy2
  · rw [TreeR.le_def] at hy1 ⊢
    rw [r67C_id6 c (TreeR.ofQ (eps k)) (f n)]
    exact hy1

/-- **The sandwich.** -/
theorem r67C_haarClassComplete_sandwich (p : OmegaNode TreeN.zero) :
    (TreeR.ChoiceNN → r67C_HaarClassComplete p) ∧
      (r67C_HaarClassComplete p → TreeR.UnrestrictedCompleteness QStar) :=
  ⟨fun hc => r67C_haarClassComplete_of_choice hc p,
    r67C_unrestrictedCompleteness_of_haarClassComplete p⟩

end LocalStar.Rootless

#print axioms LocalStar.Rootless.r67C_sq_le_of_abs_le
#print axioms LocalStar.Rootless.r67C_abs_le_of_sq_le
#print axioms LocalStar.Rootless.r67C_U0_haarRep
#print axioms LocalStar.Rootless.r67C_haarClassComplete_of_choice
#print axioms LocalStar.Rootless.r67C_unrestrictedCompleteness_of_haarClassComplete
#print axioms LocalStar.Rootless.r67C_haarClassComplete_sandwich
