import Phase3_0088.GalerkinEstimate

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy Ground FTree

section
variable (p root : OmegaNode TreeN.zero) (b : TreeN)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "E" => omegaHaarCompletion_pair p
local notation "D" => omegaHaarCompletion_difference p
local notation "Q" => p3cjRealProject p root (TreeN.succ b)
local notation "P" => omegaHaarCompletion_reminimize p (OmegaHaarAnchorIndex.mk root b)
local notation "R" => D (omegaHaarCompletion_scale p (-𝟙) (r163EdgeUnit p (omegaParent TreeN.zero root,omegaIncoming TreeN.zero root))) (p3bzRadialLimit p root b)
variable (A : OmegaHaarNamedEnergyCauchy p)
local notation "X" => omegaHaarNamedEnergy_class p A

def p3clNamedGalerkinModulus (k : TreeN) : TreeN := p3cgNamedSectorModulus p root A (TreeN.succ k)

theorem p3cl_named_galerkin_error (k N : TreeN) (hs : P3cgSupported p root b X)
    (hp : P X = omegaHaarCompletion_zero p) (hr : E X R = 𝟘)
    (hn : TreeN.PathLE (p3clNamedGalerkinModulus p root A k) N) :
    r73HaarSqDist p X (Q N X) ≤ TreeR.ofQ (eps (K := QStar) k) := by
  have hcut := p3cg_named_sector_cut_error p root b A (TreeN.succ k) (TreeN.succ N) hs
    (TreeN.le_trans hn (TreeN.le_succ N))
  change r73HaarSqDist p X (r164EdgeProjection p (p3cgSectorCut root b (TreeN.succ N)) X) ≤
    TreeR.ofQ (eps (K := QStar) (TreeN.succ k)) at hcut
  have h := TreeR.le_trans (p3cl_galerkin_cut_double p root b N X hp hr) (TreeR.add_le_add hcut hcut)
  rw [← TreeR.ofQ_add,eps_succ_add] at h
  exact h

theorem p3cl_named_galerkin_converges (hs : P3cgSupported p root b X)
    (hp : P X = omegaHaarCompletion_zero p) (hr : E X R = 𝟘) :
    OmegaHaarCompletionConverges p (fun n => Q n X) X := by
  apply (r73_haarConverges_iff_sqDist p _ _).mpr
  intro k
  exact ⟨p3clNamedGalerkinModulus p root A k,fun n hn => p3cl_named_galerkin_error p root b A k n hs hp hr hn⟩

end

section
variable (p : OmegaNode TreeN.zero) (A : OmegaHaarNamedEnergyCauchy p)
local notation "X" => omegaHaarNamedEnergy_class p A
local notation "U" => OmegaPinnedRealEnergyCarrier.potential (omegaHaarNamedEnergyLimit p A)
local notation "Ddata" => omegaHaarNamedEnergyLimit_truncation p A

def p3clNamedRationalPotential (j : TreeN) : OmegaNode TreeN.zero → QStar := omegaPrimitiveTruncationStage p U Ddata j

private theorem rationalOutside (j : TreeN) (e : OmegaOrientedEdge TreeN.zero) (he : ¬ InL e (OmegaPrimitiveTruncationData.cuts Ddata j)) :
    omegaEdgeDrop TreeN.zero (p3clNamedRationalPotential p A j) e = 𝟘 :=
  omegaRationalPrimitiveTruncation_outside p _ _ _ e he

def p3clNamedRationalVector (j : TreeN) : OmegaHaarNamedEnergyCompletion p :=
  r163FiniteRationalCompletion p (OmegaPrimitiveTruncationData.cuts Ddata j) (OmegaPrimitiveTruncationData.nodup Ddata j)
    (p3clNamedRationalPotential p A j) (rationalOutside p A j)

theorem p3cl_named_rational_coordinate (j : TreeN) (e : OmegaOrientedEdge TreeN.zero) :
    r164EdgeCoord p (p3clNamedRationalVector p A j) e = TreeR.ofQ (omegaEdgeDrop TreeN.zero (p3clNamedRationalPotential p A j) e) := by
  rw [r164EdgeCoord_drop]
  exact r163FiniteRationalCompletion_drop p _ _ _ _ e

theorem p3cl_named_rational_error (j : TreeN) : r73HaarSqDist p (p3clNamedRationalVector p A j) X ≤ TreeR.ofQ (eps (K := QStar) j) := by
  unfold r73HaarSqDist
  apply (omegaHaarCompletion_energy_exact p _).2
  intro a ha
  obtain ⟨F,hF,rfl⟩ := ha
  rw [omegaHaarCompletion_difference_pinned]
  have he : omegaRealEnergyOn (fun v => (omegaHaarNamedEnergyCompletion_pinned p (p3clNamedRationalVector p A j)).potential v +
      -(omegaHaarNamedEnergyCompletion_pinned p X).potential v) F =
      omegaRealEnergyOn (fun v => TreeR.ofQ (p3clNamedRationalPotential p A j v) + -U v) F := by
    apply omegaRealEnergyOn_eq_of_drops
    intro e
    rw [omegaRealEdgeDrop_sub,omegaRealEdgeDrop_sub,omegaRealEdgeDrop_ofQ,← r164EdgeCoord_drop,p3cl_named_rational_coordinate]; rfl
  rw [he]
  exact TreeR.le_trans ((omegaPrimitiveTruncationStage_error p U Ddata j).2 F hF) (TreeR.ofQ_le_ofQ (Energy.epsq_le_eps j))

end

section
variable (p : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "D" => omegaHaarCompletion_difference p

theorem p3cl_sqDist_triangle (X Y W : H) : r73HaarSqDist p X Y ≤
    omegaRealTwo * r73HaarSqDist p X W + omegaRealTwo * r73HaarSqDist p Y W := by
  unfold r73HaarSqDist
  apply (omegaHaarCompletion_energy_exact p (D X Y)).2
  intro a ha
  obtain ⟨F,hF,rfl⟩ := ha
  rw [omegaHaarCompletion_difference_pinned]
  have ht := omegaRealEnergyOn_difference_triangle (omegaHaarNamedEnergyCompletion_pinned p X).potential
    (omegaHaarNamedEnergyCompletion_pinned p Y).potential (omegaHaarNamedEnergyCompletion_pinned p W).potential F
  rw [← omegaHaarCompletion_difference_pinned p X W,← omegaHaarCompletion_difference_pinned p Y W] at ht
  exact TreeR.le_trans ht (TreeR.add_le_add
    (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg ((omegaHaarCompletion_energy_exact p (D X W)).1 _ ⟨F,hF,rfl⟩))
    (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg ((omegaHaarCompletion_energy_exact p (D Y W)).1 _ ⟨F,hF,rfl⟩)))

end

section
variable (p root : OmegaNode TreeN.zero) (b : TreeN)
variable (A : OmegaHaarNamedEnergyCauchy p)
local notation "X" => omegaHaarNamedEnergy_class p A
local notation "Q" => p3cjRealProject p root (TreeN.succ b)
local notation "P" => omegaHaarCompletion_reminimize p (OmegaHaarAnchorIndex.mk root b)
local notation "E" => omegaHaarCompletion_pair p
local notation "R" => omegaHaarCompletion_difference p (omegaHaarCompletion_scale p (-𝟙) (r163EdgeUnit p (omegaParent TreeN.zero root,omegaIncoming TreeN.zero root))) (p3bzRadialLimit p root b)
local notation "cs" => omegaSelectedChildIndices (TreeN.succ b)
local notation "depthAt" => p3clNamedGalerkinModulus p root A
local notation "jAt" => (fun k : TreeN => TreeN.succ (TreeN.succ k))
local notation "src" => (fun j => p3ciRationalNormalSource root (TreeN.succ b) (omegaEdgeDrop TreeN.zero (p3clNamedRationalPotential p A j)))

def p3clNamedSectorMoves (k : TreeN) : List OmegaCoMovingMove :=
  p3chFiniteMoves root (TreeN.succ b) (p3ciGalerkinPotential (TreeN.succ (TreeN.succ b)) (depthAt (jAt k)) (src (jAt k)))

theorem p3cl_named_sector_moves_valid (k : TreeN) (m : OmegaCoMovingMove) (hm : InL m (p3clNamedSectorMoves p root b A k)) :
    OmegaSelectedDescendant root cs m.vertex ∧ m.children = cs :=
  p3ch_finite_moves_valid root (TreeN.succ b) _ m hm

theorem p3cl_named_sector_moves_vector (k : TreeN) :
    p3cbMovesVector p (p3clNamedSectorMoves p root b A k) = Q (depthAt (jAt k)) (p3clNamedRationalVector p A (jAt k)) := by
  apply Eq.symm
  change Q (depthAt (jAt k)) (p3clNamedRationalVector p A (jAt k)) = p3ciGalerkinVector p root (TreeN.succ b) (depthAt (jAt k)) (src (jAt k))
  apply p3cj_real_project_rational
  intro w _
  exact p3ci_rational_normal_source p root (TreeN.succ b) _ _ (p3cl_named_rational_coordinate p A (jAt k)) w

theorem p3cl_named_sector_moves_error (k : TreeN) (hs : P3cgSupported p root b X)
    (hp : P X = omegaHaarCompletion_zero p) (hr : E X R = 𝟘) :
    r73HaarSqDist p X (p3cbMovesVector p (p3clNamedSectorMoves p root b A k)) ≤ TreeR.ofQ (eps (K := QStar) k) := by
  rw [p3cl_named_sector_moves_vector]
  have h1 := p3cl_named_galerkin_error p root b A (jAt k) (depthAt (jAt k)) hs hp hr (TreeN.le_refl _)
  have h2 := TreeR.le_trans (p3cj_real_project_stability p root (TreeN.succ b) (depthAt (jAt k)) (p3clNamedRationalVector p A (jAt k)) X)
    (p3cl_named_rational_error p A (jAt k))
  have ht := p3cl_sqDist_triangle p X (Q (depthAt (jAt k)) (p3clNamedRationalVector p A (jAt k))) (Q (depthAt (jAt k)) X)
  have hb := TreeR.add_le_add (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg h1)
    (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg h2)
  change _ ≤ omegaRealTwo * TreeR.ofQ (eps (K := QStar) (TreeN.succ (TreeN.succ k))) +
    omegaRealTwo * TreeR.ofQ (eps (K := QStar) (TreeN.succ (TreeN.succ k))) at hb
  rw [omegaRealFourEps_shift k] at hb
  exact TreeR.le_trans ht hb

theorem p3cl_named_sector_in_closure (hs : P3cgSupported p root b X)
    (hp : P X = omegaHaarCompletion_zero p) (hr : E X R = 𝟘) : P3ccSectorClosure p root cs X := by
  refine ⟨p3clNamedSectorMoves p root b A,p3cl_named_sector_moves_valid p root b A,?_⟩
  apply (r73_haarConverges_iff_sqDist p _ _).mpr
  intro k
  exact ⟨k,fun n hn => TreeR.le_trans (p3cl_named_sector_moves_error p root b A n hs hp hr) (TreeR.ofQ_le_ofQ (eps_le_eps hn))⟩

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3clNamedGalerkinModulus
#print axioms LocalStar.Rootless.p3cl_named_galerkin_error
#print axioms LocalStar.Rootless.p3cl_named_galerkin_converges
#print axioms LocalStar.Rootless.p3clNamedRationalPotential
#print axioms LocalStar.Rootless.p3clNamedRationalVector
#print axioms LocalStar.Rootless.p3cl_named_rational_coordinate
#print axioms LocalStar.Rootless.p3cl_named_rational_error
#print axioms LocalStar.Rootless.p3cl_sqDist_triangle
#print axioms LocalStar.Rootless.p3clNamedSectorMoves
#print axioms LocalStar.Rootless.p3cl_named_sector_moves_valid
#print axioms LocalStar.Rootless.p3cl_named_sector_moves_vector
#print axioms LocalStar.Rootless.p3cl_named_sector_moves_error
#print axioms LocalStar.Rootless.p3cl_named_sector_in_closure
