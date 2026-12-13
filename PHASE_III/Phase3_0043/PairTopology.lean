import Phase3_0042.EnergySeparation
import ConsolidatedR89.MetricConvergenceJBridge
import LocalStar.BarycentricLocalObstructions

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "R" => p3hPairRealize o b x ρ
local notation "E" => p3hPairE o b x ρ
local notation "A₊" => p3hPairAdd o b x ρ
local notation "Aₛ" => p3hPairScale o b x ρ
local notation "O" => p3hPairZero o b x ρ
local notation "u" => p3iPairUnit o b x ρ
local notation "δ" => r73HaarSqDist o
local notation "d" => (fun A B : V => r86C_haarDist o (R A) (R B))
local notation "ε" => (fun k : TreeN => TreeR.ofQ (eps (K := QStar) k))

theorem p3as_dist_zero_iff (A B : V) : d A B = 𝟘 ↔ A = B := by
  rw [r86C_haarDist_zero_iff]
  exact ⟨fun h => p3h_pair_realize_injective o b x ρ h,congrArg R⟩

def p3asBall (A : V) (k : TreeN) (B : V) : Prop := d A B < ε k

theorem p3as_ball_self (A : V) (k : TreeN) : p3asBall o b x ρ A k A := by
  change d A A < ε k
  rw [(p3as_dist_zero_iff o b x ρ A A).2 rfl]
  exact TreeR.ofQ_lt_ofQ (eps_pos k)

theorem p3as_ball_mono (A B : V) (k l : TreeN) (h : TreeN.PathLE k l)
    (hB : p3asBall o b x ρ A l B) : p3asBall o b x ρ A k B :=
  TreeR.lt_of_lt_of_le hB (TreeR.ofQ_le_ofQ (eps_le_eps h))

def p3asPairTopology : Topology V where
  IsOpen := fun U => ∀ A, U A → ∃ k : TreeN, ∀ B, p3asBall o b x ρ A k B → U B
  isOpen_univ := fun _ _ => ⟨TreeN.zero,fun _ _ => True.intro⟩
  isOpen_inter := fun U W hU hW A hA => by
    obtain ⟨k,hk⟩ := hU A hA.1
    obtain ⟨l,hl⟩ := hW A hA.2
    exact ⟨TreeN.maxN k l,fun B hB => ⟨hk B (p3as_ball_mono o b x ρ A B k _ (TreeN.le_maxN_left _ _) hB),
      hl B (p3as_ball_mono o b x ρ A B l _ (TreeN.le_maxN_right _ _) hB)⟩⟩
  isOpen_union := fun _ F hF A hA => by
    obtain ⟨i,hi⟩ := hA
    obtain ⟨k,hk⟩ := hF i A hi
    exact ⟨k,fun B hB => ⟨i,hk B hB⟩⟩

theorem p3as_ball_open (A : V) (k : TreeN) : (p3asPairTopology o b x ρ).IsOpen (p3asBall o b x ρ A k) := by
  intro B hB
  change d A B < ε k at hB
  obtain ⟨j,hj⟩ := RBound.exists_margin hB
  refine ⟨j,fun C hC => ?_⟩
  change d A C < ε k
  exact TreeR.lt_of_le_of_lt (r87C_haarDist_triangle o (R A) (R B) (R C))
    (TreeR.lt_of_le_of_lt (TreeR.add_le_add_left _ (TreeR.le_of_lt hC)) hj)

theorem p3as_dist_zero_sq (A : V) : δ (R A) (R O) = E A A := by
  have he : omegaHaarCompletion_difference o (R A) (R O) = R A := by
    apply omegaHaarCompletion_pair_ext o
    intro Z
    rw [omegaHaarCompletion_pair_difference_right,p3h_pair_realize_zero,omegaHaarCompletion_pair_zero_right,neg_zero,add_zero]
  unfold r73HaarSqDist
  rw [he,← omegaHaarCompletion_pair_self] <;> rfl

def p3asPerturb (A : V) (r : TreeR QStar) (i : TreeN) : V := A₊ A (Aₛ r (u i))

theorem p3as_perturb_center_sq (A : V) (r : TreeR QStar) (i : TreeN) : δ (R A) (R (p3asPerturb o b x ρ A r i)) = r*r := by
  unfold p3asPerturb
  calc
    _ = δ (R (A₊ A O)) (R (A₊ A (Aₛ r (u i)))) := by rw [p3h_pair_add_zero]
    _ = δ (R O) (R (Aₛ r (u i))) := p3ar_sqdist_translate o b x ρ A O (Aₛ r (u i))
    _ = r*r := by
      rw [p3g_sqdist_symm o (R O),p3as_dist_zero_sq,p3h_pair_E_scale_right]
      rw [p3m_pair_symm o b x ρ (Aₛ r (u i)) (u i),p3h_pair_E_scale_right,p3i_pair_unit_energy,mul_one]

theorem p3as_perturb_mem_ball (A : V) (k i : TreeN) : p3asBall o b x ρ A k (p3asPerturb o b x ρ A (ε (TreeN.succ k)) i) := by
  change d A (p3asPerturb o b x ρ A (ε (TreeN.succ k)) i) < ε k
  apply TreeR.lt_of_le_of_lt _ (TreeR.ofQ_lt_ofQ (eps_succ_lt k))
  apply (r88C_metric_sq_threshold o (R A) (R (p3asPerturb o b x ρ A (ε (TreeN.succ k)) i)) _ (TreeR.ofQ_le_ofQ (eps_nonneg _))).2
  rw [p3as_perturb_center_sq]
  exact TreeR.le_refl _

theorem p3as_perturb_dist_lower (A : V) (r : TreeR QStar) (i j : TreeN) (hij : i ≠ j) :
    r ≤ d (p3asPerturb o b x ρ A r i) (p3asPerturb o b x ρ A r j) := by
  apply r67C_le_of_sq_le _ _ (r86C_haarDist_nonneg o _ _)
  rw [r86C_haarDist_square]
  change r*r ≤ δ (R (A₊ A (Aₛ r (u i)))) (R (A₊ A (Aₛ r (u j))))
  rw [p3ar_perturbation_separation o b x ρ A r i j hij,left_distrib,mul_one]
  have he := TreeR.add_le_add_left (r*r) (omegaReal_square_nonneg r)
  rw [add_zero] at he
  exact he

theorem p3as_ball_no_finite_cover (A : V) (k : TreeN) (l : List V) :
    ¬ (∀ B, p3asBall o b x ρ A k B → ∃ Y, InL Y l ∧ p3asBall o b x ρ Y (TreeN.succ (TreeN.succ k)) B) := by
  intro hc
  let r := ε (TreeN.succ k)
  let f := p3asPerturb o b x ρ A r
  refine SComplex.pigeonhole_treeN l (fun i Y => p3asBall o b x ρ Y (TreeN.succ (TreeN.succ k)) (f i)) (fun i j Y hi hj => ?_)
    (fun i => hc (f i) (p3as_perturb_mem_ball o b x ρ A k i))
  by_cases hij : i = j
  · exact hij
  · exfalso
    have ht := r87C_haarDist_triangle o (R (f i)) (R Y) (R (f j))
    rw [r87C_haarDist_comm o (R (f i)) (R Y)] at ht
    have hs : d (f i) (f j) < r := by
      change d Y (f i) < ε (TreeN.succ (TreeN.succ k)) at hi
      change d Y (f j) < ε (TreeN.succ (TreeN.succ k)) at hj
      change d (f i) (f j) < TreeR.ofQ (eps (K := QStar) (TreeN.succ k))
      rw [← eps_succ_add (K := QStar) (TreeN.succ k)]
      exact TreeR.lt_of_le_of_lt ht (RBound.add_lt_ofQ_add hi (TreeR.le_of_lt hj))
    exact TreeR.not_lt_of_le (p3as_perturb_dist_lower o b x ρ A r i j hij) hs

theorem p3as_not_locallyCompact (A : V) : ¬ (p3asPairTopology o b x ρ).LocallyCompactAt A := by
  intro ⟨N,⟨U,hU,hA,hUN⟩,hN⟩
  obtain ⟨k,hk⟩ := hU A hA
  obtain ⟨l,hl⟩ := hN V (fun Y => p3asBall o b x ρ Y (TreeN.succ (TreeN.succ k)))
    (fun Y => p3as_ball_open o b x ρ Y _) (fun B _ => ⟨B,p3as_ball_self o b x ρ B _⟩)
  exact p3as_ball_no_finite_cover o b x ρ A k l (fun B hB => hl B (hUN B (hk B hB)))

theorem p3as_no_chart (A : V) {Y : Type} {TY : Topology Y}
    (hy : SComplex.StronglyLocallyCompact TY) (ch : Topology.Chart (p3asPairTopology o b x ρ) TY) : ¬ ch.U A :=
  fun hA => p3as_not_locallyCompact o b x ρ A (SComplex.locallyCompact_of_chart ch hA hy)

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3as_dist_zero_iff
#print axioms LocalStar.Rootless.p3asBall
#print axioms LocalStar.Rootless.p3as_ball_self
#print axioms LocalStar.Rootless.p3as_ball_mono
#print axioms LocalStar.Rootless.p3asPairTopology
#print axioms LocalStar.Rootless.p3as_ball_open
#print axioms LocalStar.Rootless.p3as_dist_zero_sq
#print axioms LocalStar.Rootless.p3asPerturb
#print axioms LocalStar.Rootless.p3as_perturb_center_sq
#print axioms LocalStar.Rootless.p3as_perturb_mem_ball
#print axioms LocalStar.Rootless.p3as_perturb_dist_lower
#print axioms LocalStar.Rootless.p3as_ball_no_finite_cover
#print axioms LocalStar.Rootless.p3as_not_locallyCompact
#print axioms LocalStar.Rootless.p3as_no_chart
