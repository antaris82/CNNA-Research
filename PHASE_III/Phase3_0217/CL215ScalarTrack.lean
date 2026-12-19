import Phase3_0217.CL215ProjectiveDynamics
import ConsolidatedR87.MetricComplexRoot
-- CL-215 (claim 61646e75621f4c9b8c34a3fcbd353523): accepted candidate file candidates/CL-215/61646e75621f4c9b8c34a3fcbd353523/ScalarTrack.lean, body verbatim; integrated as native module Phase3_0217.CL215ScalarTrack; import lines renamed to integrated module names.

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar.Rootless.ProjectiveDynamics.ScalarCertificate

open Energy

local notation "E" => omegaHaarCompletion_energy
local notation "F" => TreeR QStar

variable (p : Node) (S : A → H p → H p) (c : R77CofinalSchedule)

def value (x : H p) (n : TreeN) : H p :=
  S (c.stage n) (P p (c.stage n) x)

theorem projection_distance_energy (a : A) (u v : H p) (h : P p a v = u) :
    r73HaarSqDist p v u = E p v + -E p u := by
  have hp := omegaHaarCompletion_reminimize_pythagoras p a v
  change E p v = E p (P p a v) +
    E p (omegaHaarCompletion_difference p v (P p a v)) at hp
  rw [h] at hp
  unfold r73HaarSqDist
  rw [hp,add_comm (E p u),add_assoc,add_neg_cancel,add_zero]

theorem ordered_distance_energy (h : Coherent p S) (x : H p) (i j : TreeN)
    (hij : TreeN.PathLE i j) :
    r73HaarSqDist p (value p S c x j) (value p S c x i) =
      E p (value p S c x j) + -E p (value p S c x i) :=
  projection_distance_energy p (c.stage i) _ _ (h x _ _ (c.mono i j hij))

theorem value_energy_monotone (h : Coherent p S) (x : H p) (i j : TreeN)
    (hij : TreeN.PathLE i j) :
    E p (value p S c x i) ≤ E p (value p S c x j) := by
  have hh : P p (c.stage i) (value p S c x j) = value p S c x i := h x _ _ (c.mono i j hij)
  rw [← hh]
  exact omegaHaarCompletion_reminimize_energy_le p _ _

private theorem sqdist_symm (u v : H p) :
    r73HaarSqDist p u v = r73HaarSqDist p v u := by
  unfold r73HaarSqDist
  rw [r87C_difference_swap p u v,r87C_energy_neg]

def OrderedTail (X : Name p) (m : TreeN → TreeN) : Prop :=
  ∀ k i j, TreeN.PathLE (m k) i → TreeN.PathLE i j →
    E p (value p S c (cls p X) j) + -E p (value p S c (cls p X) i) ≤ ofQ (eps (K := QStar) k)

def VectorTail (X : Name p) (m : TreeN → TreeN) : Prop :=
  ∀ k i j, TreeN.PathLE (m k) i → TreeN.PathLE (m k) j →
    r73HaarSqDist p (value p S c (cls p X) i) (value p S c (cls p X) j) ≤ ofQ (eps (K := QStar) k)

theorem ordered_tail_iff_vector_tail (h : Coherent p S) (X : Name p) (m : TreeN → TreeN) :
    OrderedTail p S c X m ↔ VectorTail p S c X m := by
  constructor
  · intro hs k i j hi hj
    cases TreeN.le_or_lt i j with
    | inl hij =>
        rw [sqdist_symm p (value p S c (cls p X) i) (value p S c (cls p X) j),
          ordered_distance_energy p S c h (cls p X) i j hij]
        exact hs k i j hi hij
    | inr hji =>
        have hle := TreeN.le_of_lt hji
        rw [ordered_distance_energy p S c h (cls p X) j i hle]
        exact hs k j i hj hle
  · intro hv k i j hi hij
    rw [← ordered_distance_energy p S c h (cls p X) i j hij]
    exact hv k j i (TreeN.le_trans hi hij) hi

structure EnergyTrack where
  rep : Name p → TreeN → Name p
  represents : ∀ X n, cls p (rep X n) = value p S c (cls p X) n
  modulus : Name p → TreeN → TreeN
  tail : ∀ X, OrderedTail p S c X (modulus X)

def toTrack (h : Coherent p S) (D : EnergyTrack p S c) : Track p S c where
  rep := D.rep
  represents := D.represents
  modulus := D.modulus
  tail X k i j hi hj := by
    rw [D.represents X i,D.represents X j]
    exact (ordered_tail_iff_vector_tail p S c h X (D.modulus X)).1 (D.tail X) k i j hi hj

def toEnergyTrack (h : Coherent p S) (D : Track p S c) : EnergyTrack p S c where
  rep := D.rep
  represents := D.represents
  modulus := D.modulus
  tail X := by
    apply (ordered_tail_iff_vector_tail p S c h X (D.modulus X)).2
    intro k i j hi hj
    have H := D.tail X k i j hi hj
    rw [D.represents X i,D.represents X j] at H
    exact H

theorem scalar_cap_tail (X : Name p) (m : TreeN → TreeN) (L : F)
    (hcap : ∀ n, E p (value p S c (cls p X) n) ≤ L)
    (hnear : ∀ k i, TreeN.PathLE (m k) i →
       L + -E p (value p S c (cls p X) i) ≤ ofQ (eps (K := QStar) k)) :
    OrderedTail p S c X m := by
  intro k i j hi _
  exact TreeR.le_trans (TreeR.add_le_add_right _ (hcap j)) (hnear k i hi)

theorem energy_preserving_tail (X : Name p) (m : TreeN → TreeN)
    (henergy : ∀ n, E p (value p S c (cls p X) n) =
      E p (P p (c.stage n) (cls p X)))
    (hinput : ∀ k i, TreeN.PathLE (m k) i →
      E p (omegaHaarCompletion_residual p (c.stage i) (cls p X)) ≤ ofQ (eps (K := QStar) k)) :
    OrderedTail p S c X m := by
  apply scalar_cap_tail p S c X m (E p (cls p X))
  · intro n
    rw [henergy]
    exact omegaHaarCompletion_reminimize_energy_le p _ _
  · intro k i hi
    rw [henergy,omegaHaarCompletion_reminimize_pythagoras p (c.stage i) (cls p X),
      add_comm (E p (P p (c.stage i) (cls p X))),add_assoc,add_neg_cancel,add_zero]
    exact hinput k i hi

def stepOfEnergy (h : Coherent p S) (D : EnergyTrack p S c) : H p → H p :=
  step p S c (toTrack p S c h D) h

theorem restricts_energy (h : Coherent p S) (D : EnergyTrack p S c) :
    Realizes p S (stepOfEnergy p S c h D) :=
  restricts p S c (toTrack p S c h D) h

theorem independent_energy (h : Coherent p S) (D : EnergyTrack p S c)
    (d : R77CofinalSchedule) (D' : EnergyTrack p S d) :
    stepOfEnergy p S c h D = stepOfEnergy p S d h D' :=
  unique p S _ _ (restricts_energy p S c h D) (restricts_energy p S d h D')

def rootWord : Node → Word TreeN
  | .spine _ => []
  | .side _ c _ w => w ++ [c]

private theorem rootWord_descends (x : Node) :
    omegaDescend TreeN.zero (.spine (omegaBase x)) (rootWord x) = x := by
  cases x with
  | spine z => rfl
  | side z c hc w => exact omega_side_from_spine z c hc w

def outIndex (a : A) : TreeN :=
  TreeN.maxN (TreeN.maxN a.b (ArityEmbedding.bound (rootWord a.root))) (omegaBase a.root).neg

theorem outIndex_encloses (a : A) : OmegaHaarAnchorLE a (p3dotOut (outIndex a)) := by
  let z := omegaBase a.root
  let w := rootWord a.root
  let b := TreeN.maxN a.b (ArityEmbedding.bound w)
  let q := TreeN.succ (TreeN.succ b)
  let n := outIndex a
  have hbq : TreeN.PathLE b q :=
    TreeN.le_trans (TreeN.le_succ _) (TreeN.le_succ _)
  have hq : TreeN.PathLE (ArityEmbedding.bound w) q :=
    TreeN.le_trans (TreeN.le_maxN_right _ _) hbq
  let W := ArityEmbedding.liftWord q w
    (fun t ht => TreeN.lt_of_lt_of_le (ArityEmbedding.lt_bound ht) hq)
  have ha : OmegaHaarAnchorLE a (p3dotSpineAnchor z b) := by
    refine ⟨TreeN.le_maxN_left _ _,?_⟩
    apply (omegaSelectedWordReach_iff_image TreeN.zero (.spine z) q a.root).mpr
    refine ⟨W,?_⟩
    unfold omegaSelectedWordNode
    dsimp only [W]
    rw [ArityEmbedding.wordOmega_liftWord]
    exact rootWord_descends a.root
  have hn : TreeZ.LE (-TreeZ.ofN z.neg) z := by
    unfold TreeZ.LE
    rw [neg_neg]
    have he : z + TreeZ.ofN z.neg = TreeZ.ofN z.pos := by
      calc
        _ = TreeZ.mkZ z.pos z.neg + TreeZ.ofN z.neg :=
          congrArg (fun x => x + TreeZ.ofN z.neg) (TreeZ.mkZ_self z).symm
        _ = _ := by
          rw [TreeZ.mkZ_eq_sub,TreeZ.add_assoc',neg_add_cancel,add_zero]
    rw [he]
    exact TreeZ.nonNeg_ofN _
  have hz : TreeZ.LE (-TreeZ.ofN n) z := by
    apply TreeZ.le_trans _ hn
    unfold TreeZ.LE
    rw [neg_neg,TreeZ.add_comm']
    exact TreeZ.ofN_le_ofN (TreeN.le_maxN_right b z.neg)
  exact omegaHaarAnchorLE_trans _ _ _ ha (omegaHaarAnchorLE_trans _
    (p3dotSpineAnchor (-TreeZ.ofN n) b) _ (p3dot_spine_order _ _ b hz)
    (p3dot_same_root_arity _ b n (TreeN.le_maxN_left b z.neg)))

def namedScheduleModulus (X : Name p) (k : TreeN) : TreeN :=
  outIndex (X.stage (X.modulus k)).index

theorem named_schedule_residual (X : Name p) (k n : TreeN)
    (hn : TreeN.PathLE (namedScheduleModulus p X k) n) :
    E p (omegaHaarCompletion_residual p (p3dotOut n) (cls p X)) ≤ ofQ (eps (K := QStar) k) := by
  let i := X.modulus k
  let t := X.stage i
  let x := cls p X
  let v := omegaHaarCompletion_includeUnion p (omegaHaarNamedStage_union t)
  have hf : P p t.index v = v := omegaHaarCompletion_reminimize_fixesStage p t.index t.stage
  have htn : OmegaHaarAnchorLE t.index (p3dotOut n) :=
    omegaHaarAnchorLE_trans _ _ _ (outIndex_encloses t.index) (p3dot_out_monotone _ n hn)
  have hV : P p (p3dotOut n) v = v := by
    have hh := omegaHaarCompletion_reminimize_nested_up p t.index _ htn v
    change P p (p3dotOut n) (P p t.index v) = P p t.index v at hh
    rw [hf] at hh
    exact hh
  have hE : E p (omegaHaarCompletion_difference p x v) ≤ ofQ (eps (K := QStar) k) := by
    apply (omegaHaarCompletion_energy_exact p (omegaHaarCompletion_difference p x v)).2
    intro e he
    obtain ⟨L,hL,rfl⟩ := he
    rw [omegaHaarCompletion_difference_pinned]
    change omegaRealEnergyOn
      (fun z => (omegaHaarNamedEnergyLimit p X).potential z +
        -(omegaHaarNamedEnergyCompletion_pinned p v).potential z) L ≤ _
    have hv : omegaHaarNamedEnergyCompletion_pinned p v = omegaHaarNamedStage_pinned p t :=
      omegaHaarCompletion_includeUnion_pinned p _
    rw [hv]
    let V := omegaHaarNamedEnergyStages p X
    let Y := omegaHaarNamedEnergyLimit p X
    have hEdge : OmegaPinnedRealEdgewiseConverges V Y :=
      omegaPinnedRealCauchyLimitCarrier_edgewise V X.modulus X.cauchy (omegaHaarNamedEnergyApproxData p X)
    apply omegaConverges_le_of_eventual_bound _ _ _
      (omegaPinnedRealEdgewiseConverges_stageDifferenceEnergyOn V Y hEdge i L) i
    intro m hm
    exact X.cauchy k m i hm (TreeN.le_refl i) L hL
  exact TreeR.le_trans (r185Residual_bestApprox p (p3dotOut n) x v hV) hE

def energyPreservingTrack (rep : Name p → TreeN → Name p)
    (hrep : ∀ X n, cls p (rep X n) = value p S schedule (cls p X) n)
    (henergy : ∀ X n, E p (value p S schedule (cls p X) n) =
      E p (P p (p3dotOut n) (cls p X))) : EnergyTrack p S schedule where
  rep := rep
  represents := hrep
  modulus := namedScheduleModulus p
  tail X := energy_preserving_tail p S schedule X (namedScheduleModulus p X) (henergy X)
    (named_schedule_residual p X)

theorem energy_preserving_reconstruct (h : Coherent p S) (rep : Name p → TreeN → Name p)
    (hrep : ∀ X n, cls p (rep X n) = value p S schedule (cls p X) n)
    (henergy : ∀ X n, E p (value p S schedule (cls p X) n) =
      E p (P p (p3dotOut n) (cls p X))) : ∃ U, Realizes p S U :=
  ⟨_, restricts_energy p S schedule h (energyPreservingTrack p S rep hrep henergy)⟩

theorem energy_preserving_exists_iff (rep : Name p → TreeN → Name p)
    (hrep : ∀ X n, cls p (rep X n) = value p S schedule (cls p X) n)
    (henergy : ∀ X n, E p (value p S schedule (cls p X) n) =
      E p (P p (p3dotOut n) (cls p X))) : (∃ U, Realizes p S U) ↔ Coherent p S := by
  constructor
  · intro ⟨U,hu⟩
    exact necessary p S U hu
  · intro h
    exact energy_preserving_reconstruct p S h rep hrep henergy

theorem global_energy_le_of_out (x y : H p)
    (h : ∀ n, E p (P p (p3dotOut n) y) ≤ E p (P p (p3dotOut n) x)) :
    E p y ≤ E p x := by
  apply TreeR.le_of_forall_le_add_eps
  intro k
  obtain ⟨n,hn⟩ := p3dot_out_energy_modulus p y k
  have he := TreeR.le_trans (h n) (omegaHaarCompletion_reminimize_energy_le p (p3dotOut n) x)
  rw [omegaHaarCompletion_reminimize_pythagoras p (p3dotOut n) y]
  exact TreeR.add_le_add he (hn n (TreeN.le_refl n))

theorem global_nonexpansive_of_local (U : H p → H p) (hU : Realizes p S U)
    (hlocal : ∀ a x y,
      r73HaarSqDist p (S a (P p a x)) (S a (P p a y)) ≤ r73HaarSqDist p (P p a x) (P p a y))
    (x y : H p) :
    r73HaarSqDist p (U x) (U y) ≤ r73HaarSqDist p x y := by
  unfold r73HaarSqDist
  apply global_energy_le_of_out p
  intro n
  have h := hlocal (p3dotOut n) x y
  rw [← hU x (p3dotOut n),← hU y (p3dotOut n)] at h
  unfold r73HaarSqDist at h
  change E p (omegaHaarCompletion_reminimize p (p3dotOut n) (omegaHaarCompletion_difference p (U x) (U y))) ≤
    E p (omegaHaarCompletion_reminimize p (p3dotOut n) (omegaHaarCompletion_difference p x y))
  rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_difference]
  exact h

theorem realized_energy_preserving (U : H p → H p) (hU : Realizes p S U)
    (henergy : ∀ X n, E p (value p S schedule (cls p X) n) =
      E p (P p (p3dotOut n) (cls p X))) (x : H p) : E p (U x) = E p x := by
  have hp : ∀ n, E p (P p (p3dotOut n) (U x)) = E p (P p (p3dotOut n) x) := by
    induction x using Quotient.ind with
    | _ X =>
        intro n
        change E p (P p (p3dotOut n) (U (cls p X))) = E p (P p (p3dotOut n) (cls p X))
        rw [hU (cls p X) (p3dotOut n)]
        exact henergy X n
  exact TreeR.le_antisymm (global_energy_le_of_out p x (U x) (fun n => hp n ▸ TreeR.le_refl _))
    (global_energy_le_of_out p (U x) x (fun n => (hp n).symm ▸ TreeR.le_refl _))

end LocalStar.Rootless.ProjectiveDynamics.ScalarCertificate

#print axioms LocalStar.Rootless.ProjectiveDynamics.ScalarCertificate.projection_distance_energy
#print axioms LocalStar.Rootless.ProjectiveDynamics.ScalarCertificate.ordered_distance_energy
#print axioms LocalStar.Rootless.ProjectiveDynamics.ScalarCertificate.value_energy_monotone
#print axioms LocalStar.Rootless.ProjectiveDynamics.ScalarCertificate.ordered_tail_iff_vector_tail
#print axioms LocalStar.Rootless.ProjectiveDynamics.ScalarCertificate.toTrack
#print axioms LocalStar.Rootless.ProjectiveDynamics.ScalarCertificate.toEnergyTrack
#print axioms LocalStar.Rootless.ProjectiveDynamics.ScalarCertificate.scalar_cap_tail
#print axioms LocalStar.Rootless.ProjectiveDynamics.ScalarCertificate.energy_preserving_tail
#print axioms LocalStar.Rootless.ProjectiveDynamics.ScalarCertificate.restricts_energy
#print axioms LocalStar.Rootless.ProjectiveDynamics.ScalarCertificate.independent_energy
#print axioms LocalStar.Rootless.ProjectiveDynamics.ScalarCertificate.outIndex_encloses
#print axioms LocalStar.Rootless.ProjectiveDynamics.ScalarCertificate.named_schedule_residual
#print axioms LocalStar.Rootless.ProjectiveDynamics.ScalarCertificate.energyPreservingTrack
#print axioms LocalStar.Rootless.ProjectiveDynamics.ScalarCertificate.energy_preserving_reconstruct
#print axioms LocalStar.Rootless.ProjectiveDynamics.ScalarCertificate.energy_preserving_exists_iff
#print axioms LocalStar.Rootless.ProjectiveDynamics.ScalarCertificate.global_energy_le_of_out
#print axioms LocalStar.Rootless.ProjectiveDynamics.ScalarCertificate.global_nonexpansive_of_local
#print axioms LocalStar.Rootless.ProjectiveDynamics.ScalarCertificate.realized_energy_preserving
