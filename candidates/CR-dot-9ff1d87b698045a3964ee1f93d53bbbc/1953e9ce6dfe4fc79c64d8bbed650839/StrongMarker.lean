import FiniteMarkerPackets
import Phase3_0229.CL227EdgeLift
import Phase3_0175.GenesisExteriorOutlet

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.StrongMarker

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "Edge" => OmegaOrientedEdge TreeN.zero
local notation "F" => TreeR QStar
local notation "D" => r73HaarSqDist
local notation "d" => r86C_haarDist
local notation "B" => omegaHaarCompletion_pair
local notation "U" => r163EdgeUnit
local notation "cap" => MarkerModulus.precision
local notation "run" => PrimitiveConjugateMark.run
local notation "flip" => FiniteMarkerPackets.edgeFlip

def word (p : N) (c n : TreeN) : List OmegaHaarAnchorIndex :=
    FiniteMarker.finiteWord p c n (omegaEdgeExhaustion n)

theorem flip_rank (p : N) (e : Edge) (x : H p) :
    flip p e x = ffOutletRankReflection p omegaRealTwo (U p e) x := by
    unfold FiniteMarkerPackets.edgeFlip ffOutletRankReflection
    rw [omegaHaarCompletion_pair_comm p x (U p e)]

theorem flip_pair (p : N) (e : Edge) (x y : H p) :
    B p (flip p e x) (flip p e y) = B p x y := by
    rw [flip_rank,flip_rank]
    apply ff_outlet_rank_pair
    rw [r163EdgeUnit_pair_self,mul_one]
    rfl

theorem sq_bound (p : N) (x y : H p) (n k : TreeN) (hk : TreeN.PathLE k n)
    (h : d p x y ≤ cap n) : D p x y ≤ cap k := by
    have hc : cap n ≤ (𝟙 : F) := by
      exact TreeR.ofQ_le_ofQ (eps_le_one n)
    have hnon := r86C_haarDist_nonneg p x y
    rw [← r86C_haarDist_square]
    apply TreeR.le_trans (TreeR.mul_le_mul_of_nonneg_left hnon h)
    rw [mul_comm]
    have hn : (𝟘 : F) ≤ cap n := TreeR.le_trans hnon h
    apply TreeR.le_trans (TreeR.mul_le_mul_of_nonneg_left hn h)
    apply TreeR.le_trans (TreeR.mul_le_mul_of_nonneg_left hn hc)
    rw [mul_one]
    exact TreeR.ofQ_le_ofQ (eps_le_eps hk)

theorem edge_approaches (p : N) (c : TreeN) (e : Edge) (k : TreeN) :
    ∃ n, ∀ i, TreeN.PathLE n i →
      D p (run p (word p c i) (U p e)) (flip p (p,c) (U p e)) ≤ cap k := by
    obtain ⟨m,hm⟩ := omegaEdgeExhaustion_covers e
    refine ⟨TreeN.maxN m k, fun i hi => ?_⟩
    apply sq_bound p _ _ i k (TreeN.le_trans (TreeN.le_maxN_right _ _) hi)
    rw [FiniteMarkerPackets.edgeFlip_unit]
    exact FiniteMarker.finite_marker p c i (omegaEdgeExhaustion i) e
      (omegaEdgeExhaustion_nested m i (TreeN.le_trans (TreeN.le_maxN_left _ _) hi) e hm)

theorem finite_named (p : N) (c : TreeN) (L : List (H p)) (k : TreeN) :
    ∃ n, ∀ i, TreeN.PathLE n i → ∀ x, InL x L →
      D p (run p (word p c i) x) (flip p (p,c) x) ≤ cap k := by
    exact EdgeLift.finite_family p TreeN.PathLE
      (fun i => run p (word p c i)) (fun _ => flip p (p,c))
      (fun _ _ _ h g => TreeN.le_trans h g)
      (fun i x y => p3dk_primitive_word_pair p (word p c i) x y)
      (fun _ x y => flip_pair p (p,c) x y)
      (fun e k => edge_approaches p c e k) L k

theorem finite_compiler (p : N) (c : TreeN) (L : List (H p)) (k : TreeN) :
    ∃ w : List OmegaHaarAnchorIndex, ∀ x, InL x L →
      D p (run p w x) (flip p (p,c) x) ≤ cap k := by
    obtain ⟨n,hn⟩ := finite_named p c L k
    exact ⟨word p c n, hn n (TreeN.le_refl n)⟩

theorem norm_of_sq (p : N) (x y : H p) (k : TreeN)
    (hs : D p x y ≤ cap (k+k)) : d p x y ≤ cap k := by
    apply TreeR.le_of_not_lt
    intro h
    have hc : (𝟘 : F) < cap k := TreeR.ofQ_lt_ofQ (eps_pos k)
    have hd := TreeR.lt_trans hc h
    have ha := TreeR.mul_lt_mul_of_pos_left hc h
    have hb := TreeR.mul_lt_mul_of_pos_left hd h
    rw [mul_comm (cap k) (d p x y)] at ha
    have he := TreeR.lt_trans ha hb
    rw [r86C_haarDist_square] at he
    unfold MarkerModulus.precision at he
    rw [← ofQ_mul, ← eps_add] at he
    exact TreeR.not_lt_of_le hs he

theorem finite_compiler_norm (p : N) (c : TreeN) (L : List (H p)) (k : TreeN) :
    ∃ w : List OmegaHaarAnchorIndex, ∀ x, InL x L →
      d p (run p w x) (flip p (p,c) x) ≤ cap k := by
    obtain ⟨w,hw⟩ := finite_compiler p c L (k+k)
    exact ⟨w,fun x hx => norm_of_sq p _ _ k (hw x hx)⟩

end LocalStar.Rootless.StrongMarker
