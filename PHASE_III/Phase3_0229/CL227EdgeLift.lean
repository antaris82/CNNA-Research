import Phase3_0218.CL216CompletionDynamics
import Phase3_0010.PresentedClosure
import Rootless_Global.G593HaarFiniteEdgeProjection

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless.EdgeLift
open Energy Ground FTree CompletionDynamics

variable (p : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "Edge" => OmegaOrientedEdge TreeN.zero
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair p
local notation "D" => r73HaarSqDist p
local notation "Z" => omegaHaarCompletion_zero p
local notation "add" => omegaHaarCompletion_add p
local notation "diff" => omegaHaarCompletion_difference p
local notation "sc" => omegaHaarCompletion_scale p
local notation "e₀" => r163EdgeUnit p
local notation "err(" j ")" => TreeR.ofQ (eps (K := QStar) j)
local notation "s" => TreeN.succ

private theorem eq_of_orthogonal (x y : H)
    (hx : B x (diff x y) = 𝟘) (hy : B y (diff x y) = 𝟘) : x = y := by
  apply (omegaHaarCompletion_difference_zero_iff p _ _).mp
  apply (omegaHaarCompletion_pair_definite p _).mp
  rw [omegaHaarCompletion_pair_difference_left, hx, hy, neg_zero, add_zero]

section
variable (T : OmegaHaarNamedEnergyCompletion p → OmegaHaarNamedEnergyCompletion p) (hT : ∀ x y, omegaHaarCompletion_pair p (T x) (T y) = omegaHaarCompletion_pair p x y)
include hT

theorem maps_zero : T Z = Z := by
  apply (omegaHaarCompletion_pair_definite p _).mp
  rw [hT, omegaHaarCompletion_pair_zero_right]

theorem maps_add (x y : H) : T (add x y) = add (T x) (T y) := by
  have hh (z : H) : B (T z) (diff (T (add x y)) (add (T x) (T y))) = 𝟘 := by
    rw [omegaHaarCompletion_pair_difference_right, omegaHaarCompletion_pair_add_right,
      hT, hT, hT, omegaHaarCompletion_pair_add_right, add_neg_cancel]
  apply eq_of_orthogonal p _ _ (hh (add x y))
  rw [omegaHaarCompletion_pair_add_left, hh x, hh y, add_zero]

theorem maps_scale (a : F) (x : H) : T (sc a x) = sc a (T x) := by
  have hh (z : H) : B (T z) (diff (T (sc a x)) (sc a (T x))) = 𝟘 := by
    rw [omegaHaarCompletion_pair_difference_right, omegaHaarCompletion_pair_scale_right,
      hT, hT, omegaHaarCompletion_pair_scale_right, add_neg_cancel]
  apply eq_of_orthogonal p _ _ (hh (sc a x))
  rw [omegaHaarCompletion_pair_scale_left, hh x, mul_zero]

theorem isometry (x y : H) : D (T x) (T y) = D x y := by
  unfold r73HaarSqDist
  rw [← omegaHaarCompletion_pair_self, ← omegaHaarCompletion_pair_self,
    omegaHaarCompletion_pair_difference_left, omegaHaarCompletion_pair_difference_left,
    omegaHaarCompletion_pair_difference_right, omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_difference_right, omegaHaarCompletion_pair_difference_right,
    hT, hT, hT, hT]

end

private theorem smaller (k : TreeN) : err(s (s k)) ≤ err(k) :=
  TreeR.ofQ_le_ofQ (eps_le_eps (TreeN.le_trans (TreeN.le_succ k) (TreeN.le_succ _)))

private theorem merge (k : TreeN) (x y z : H)
    (hxy : D x y ≤ err(s (s k))) (hyz : D y z ≤ err(s (s k))) :
    D x z ≤ err(k) := by
  apply TreeR.le_trans (p3j_sqdist_triangle_bound p x y z)
  rw [← omegaRealFourEps_shift k]
  exact TreeR.add_le_add (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg hxy)
    (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg hyz)

variable {I : Type} (A : TreeN → I → Prop) (U V : I → OmegaHaarNamedEnergyCompletion p → OmegaHaarNamedEnergyCompletion p)
variable (hA : ∀ k n i, TreeN.PathLE k n → A n i → A k i)
variable (hU : ∀ i x y, omegaHaarCompletion_pair p (U i x) (U i y) = omegaHaarCompletion_pair p x y)
variable (hV : ∀ i x y, omegaHaarCompletion_pair p (V i x) (V i y) = omegaHaarCompletion_pair p x y)

def Approaches (x : H) : Prop :=
  ∀ k : TreeN, ∃ n, ∀ i, A n i → D (U i x) (V i x) ≤ err(k)

include hU hV in
theorem scaled (x : H) (hx : Approaches p A U V x) (a : F) :
    Approaches p A U V (sc a x) := by
  intro k
  obtain ⟨m,hm⟩ := TreeR.archimedean (a*a)
  let c : QStar := natCast m
  have ha : a*a ≤ ofQ c := TreeR.le_of_lt hm
  let j := omegaCylinderTraceModulus c k
  obtain ⟨n,hn⟩ := hx j
  refine ⟨n,fun i hi => ?_⟩
  rw [maps_scale p _ (hU i), maps_scale p _ (hV i), p3h_sqdist_scale]
  apply TreeR.le_trans (TreeR.mul_le_mul_of_nonneg_left (omegaReal_square_nonneg a) (hn i hi))
  have hb := TreeR.mul_le_mul_of_nonneg_left (TreeR.ofQ_le_ofQ (eps_nonneg (K := QStar) j)) ha
  rw [mul_comm _ (a*a), mul_comm _ (ofQ c), ← ofQ_mul] at hb
  exact TreeR.le_trans hb (TreeR.ofQ_le_ofQ (TOField.le_trans
    (omegaCylinderTraceModulus_bound c (TOField.natCast_nonneg m) k j (TreeN.le_refl j))
    (Energy.epsq_le_eps k)))

include hA hU hV in
theorem summed (x y : H) (hx : Approaches p A U V x) (hy : Approaches p A U V y) :
    Approaches p A U V (add x y) := by
  intro k
  obtain ⟨n,hn⟩ := hx (s (s k))
  obtain ⟨m,hm⟩ := hy (s (s k))
  refine ⟨TreeN.maxN n m,fun i hi => ?_⟩
  rw [maps_add p _ (hU i), maps_add p _ (hV i)]
  apply TreeR.le_trans (p3h_sqdist_add_bound p _ _ _ _)
  rw [← omegaRealFourEps_shift k]
  exact TreeR.add_le_add
    (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg
      (hn i (hA _ _ i (TreeN.le_maxN_left _ _) hi)))
    (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg
      (hm i (hA _ _ i (TreeN.le_maxN_right _ _) hi)))

include hA hU hV in
theorem finite_sum (he : ∀ e : Edge, Approaches p A U V (e₀ e))
    (L : List Edge) (a : Edge → F) : Approaches p A U V (r164EdgeSum p L a) := by
  induction L with
  | nil =>
    intro k
    refine ⟨TreeN.zero,fun i _ => ?_⟩
    change D (U i Z) (V i Z) ≤ _
    rw [maps_zero p _ (hU i), maps_zero p _ (hV i)]
    unfold r73HaarSqDist
    rw [(omegaHaarCompletion_difference_zero_iff p Z Z).mpr rfl,
      ← omegaHaarCompletion_pair_self, omegaHaarCompletion_pair_zero_right]
    exact TreeR.ofQ_le_ofQ (eps_nonneg k)
  | cons e L ih =>
    change Approaches p A U V (add (sc (a e) (e₀ e)) (r164EdgeSum p L a))
    exact summed p A U V hA hU hV _ _ (scaled p A U V hU hV _ (he e) (a e)) ih

theorem packet_expansion (x : Packet) :
    r164EdgeProjection p x.cut (realize p x) = realize p x := by
  apply (r164EdgeProjection_fixed_iff p x.cut x.nodup _).mpr
  intro e he
  rw [r164EdgeCoord_drop]
  have hu : omegaRealEdgeDrop (omegaHaarNamedEnergyCompletion_pinned p (realize p x)).potential e =
      TreeR.ofQ (omegaEdgeDrop TreeN.zero x.potential e) :=
    r163FiniteRationalCompletion_drop p x.cut x.nodup x.potential x.support e
  rw [hu,x.support e he,TreeR.ofQ_zero]

include hA hU hV in
theorem packet (he : ∀ e : Edge, Approaches p A U V (e₀ e)) (x : Packet) :
    Approaches p A U V (realize p x) := by
  rw [← packet_expansion p x]
  exact finite_sum p A U V hA hU hV he x.cut (r164EdgeCoord p (realize p x))

theorem approx_transfer (f g : H → H)
    (hf : ∀ x y, D (f x) (f y) ≤ D x y)
    (hg : ∀ x y, D (g x) (g y) ≤ D x y)
    (x y : H) (k : TreeN) (hx : D y x ≤ err(s (s (s (s k)))))
    (hy : D (f y) (g y) ≤ err(s (s (s (s k))))) :
    D (f x) (g x) ≤ err(k) := by
  apply merge p k _ (f y)
  · rw [p3g_sqdist_symm]
    exact TreeR.le_trans (hf y x) (TreeR.le_trans hx (smaller (s (s k))))
  · exact merge p (s (s k)) _ (g y) _ hy (TreeR.le_trans (hg y x) hx)

theorem from_packets (hu : ∀ i x y, D (U i x) (U i y) ≤ D x y)
    (hv : ∀ i x y, D (V i x) (V i y) ≤ D x y)
    (hp : ∀ x : Packet, Approaches p A U V (realize p x)) (x : H) :
    Approaches p A U V x := by
  induction x using Quotient.ind with
  | _ X =>
    intro k
    let j := s (s (s (s k)))
    obtain ⟨n,hn⟩ := hp (sample p X j) j
    refine ⟨n,fun i hi => ?_⟩
    exact approx_transfer p (U i) (V i) (hu i) (hv i) _ _ k (sample_error p X j) (hn i hi)

include hA hU hV in
theorem from_edges (he : ∀ (e : Edge) (k : TreeN), ∃ n, ∀ i, A n i →
    D (U i (e₀ e)) (V i (e₀ e)) ≤ err(k)) (x : H) (k : TreeN) :
    ∃ n, ∀ i, A n i → D (U i x) (V i x) ≤ err(k) := by
  apply from_packets p A U V _ _ (packet p A U V hA hU hV he) x k
  · intro i y z
    rw [isometry p _ (hU i)]
    exact TreeR.le_refl _
  · intro i y z
    rw [isometry p _ (hV i)]
    exact TreeR.le_refl _

include hA hU hV in
theorem finite_family (he : ∀ e : Edge, Approaches p A U V (e₀ e))
    (L : List H) (k : TreeN) :
    ∃ n, ∀ i, A n i → ∀ x, InL x L → D (U i x) (V i x) ≤ err(k) := by
  induction L with
  | nil => exact ⟨TreeN.zero,fun _ _ _ h => h.elim⟩
  | cons y L ih =>
    obtain ⟨n,hn⟩ := from_edges p A U V hA hU hV he y k
    obtain ⟨m,hm⟩ := ih
    refine ⟨TreeN.maxN n m,fun i hi x hx => ?_⟩
    rcases hx with h | h
    · rw [h]
      exact hn i (hA _ _ i (TreeN.le_maxN_left _ _) hi)
    · exact hm i (hA _ _ i (TreeN.le_maxN_right _ _) hi) x h

include hA hU hV in
theorem covered_family (he : ∀ e : Edge, Approaches p A U V (e₀ e))
    (C : I → H → Prop)
    (hc : ∀ j : TreeN, ∃ n, ∃ L : List H, ∀ i, A n i → ∀ x, C i x →
      ∃ y, InL y L ∧ D y x ≤ err(j)) (k : TreeN) :
    ∃ n, ∀ i, A n i → ∀ x, C i x → D (U i x) (V i x) ≤ err(k) := by
  let j := s (s (s (s k)))
  obtain ⟨n,L,hn⟩ := hc j
  obtain ⟨m,hm⟩ := finite_family p A U V hA hU hV he L j
  refine ⟨TreeN.maxN n m,fun i hi x hx => ?_⟩
  obtain ⟨y,hy,hd⟩ := hn i (hA _ _ i (TreeN.le_maxN_left _ _) hi) x hx
  have he' := hm i (hA _ _ i (TreeN.le_maxN_right _ _) hi) y hy
  exact approx_transfer p (U i) (V i)
    (fun u v => by rw [isometry p _ (hU i)]; exact TreeR.le_refl _)
    (fun u v => by rw [isometry p _ (hV i)]; exact TreeR.le_refl _) x y k hd he'

include hA hU hV in
theorem moving_input (he : ∀ e : Edge, Approaches p A U V (e₀ e))
    (x : I → H) (y : H)
    (hx : ∀ j : TreeN, ∃ n, ∀ i, A n i → D y (x i) ≤ err(j)) (k : TreeN) :
    ∃ n, ∀ i, A n i → D (U i (x i)) (V i (x i)) ≤ err(k) := by
  let C := fun i z => z = x i
  have hc : ∀ j : TreeN, ∃ n, ∃ L : List H, ∀ i, A n i → ∀ z, C i z →
      ∃ w, InL w L ∧ D w z ≤ err(j) := by
    intro j
    obtain ⟨n,hn⟩ := hx j
    refine ⟨n,[y],fun i hi z hz => ⟨y,Or.inl rfl,?_⟩⟩
    rw [hz]
    exact hn i hi
  obtain ⟨n,hn⟩ := covered_family p A U V hA hU hV he C hc k
  exact ⟨n,fun i hi => hn i hi (x i) rfl⟩

end LocalStar.Rootless.EdgeLift
