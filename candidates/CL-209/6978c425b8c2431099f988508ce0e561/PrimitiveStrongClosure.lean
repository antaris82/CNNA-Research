import NativeMixFull

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.PrimitiveStrongClosure

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "Cut" => OmegaHaarAnchorIndex
local notation "Edge" => OmegaOrientedEdge TreeN.zero
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "U" => r163EdgeUnit
local notation "E" => omegaHaarCompletion_energy
local notation "Q" => r73HaarSqDist
local notation "d" => r86C_haarDist
local notation "run" => PrimitiveConjugateMark.run
local notation "cap" => MarkerModulus.precision
local notation "rev" => p3dnReverseWord
local notation "s" => TreeN.succ
local notation "flip" => FiniteMarkerPackets.edgeFlip

def Approx (p : N) (T : H p → H p) : Prop :=
    ∀ (L : List (H p)) (k : TreeN), ∃ w : List Cut, ∀ x, InL x L → d p (run p w x) (T x) ≤ cap k

theorem identity (p : N) : Approx p id := by
    intro L k
    refine ⟨[],fun x _ => ?_⟩
    change d p x x ≤ cap k
    rw [(r86C_haarDist_zero_iff p x x).mpr rfl]
    exact ofQ_le_ofQ (eps_nonneg k)

theorem compose (p : N) (f g : H p → H p) (hf : Approx p f) (hg : Approx p g) :
    Approx p (fun x => g (f x)) := by
    intro L k
    obtain ⟨w,hw⟩ := hf L (s k)
    obtain ⟨v,hv⟩ := hg (mapL f L) (s k)
    refine ⟨appL v w,fun x hx => ?_⟩
    rw [PrimitiveConjugateMark.run_append]
    apply TreeR.le_trans (r87C_haarDist_triangle p _ (run p v (f x)) _)
    rw [PrimitiveConjugateMark.run_dist,← FiniteMarker.cap_double k]
    exact TreeR.add_le_add (hw x hx) (hv _ (inL_mapL _ hx))

theorem inverse (p : N) (f g : H p → H p) (hf : Approx p f) (hfg : ∀ x, f (g x) = x) :
    Approx p g := by
    intro L k
    obtain ⟨w,hw⟩ := hf (mapL g L) k
    refine ⟨rev w,fun x hx => ?_⟩
    rw [← PrimitiveConjugateMark.run_dist p w,PrimitiveConjugateMark.run_reverse_right,r87C_haarDist_comm]
    have h := hw _ (inL_mapL _ hx)
    rw [hfg] at h
    exact h

theorem strong_limit (p : N) (T : H p → H p)
    (h : ∀ L k, ∃ f, Approx p f ∧ ∀ x, InL x L → d p (f x) (T x) ≤ cap k) :
    Approx p T := by
    intro L k
    obtain ⟨f,hf,herr⟩ := h L (s k)
    obtain ⟨w,hw⟩ := hf L (s k)
    refine ⟨w,fun x hx => ?_⟩
    rw [← FiniteMarker.cap_double k]
    exact TreeR.le_trans (r87C_haarDist_triangle p _ (f x) _) (TreeR.add_le_add (hw x hx) (herr x hx))

theorem relative_limit (p : N) (T : H p → H p)
    (h : ∀ k, ∃ f, Approx p f ∧ ∀ x, Q p (f x) (T x) ≤ cap k*E p x) : Approx p T := by
    apply strong_limit p T
    intro L k
    obtain ⟨n,hn⟩ := NativeMixFull.finite_budget p L (k+k)
    obtain ⟨f,hf,he⟩ := h n
    exact ⟨f,hf,fun x hx => StrongMarker.norm_of_sq p _ _ k (TreeR.le_trans (he x) (hn x hx))⟩

theorem edge (p : N) (e : Edge) : Approx p (flip p e) :=
    RebasedMarker.arbitrary_edge p e

theorem edge_frame (p : N) (e f : Edge) (h : e ≠ f) : r170OrthonormalFrame p (U p e) (U p f) :=
    ⟨r163EdgeUnit_pair_self p e,r163EdgeUnit_pair_self p f,r163EdgeUnit_pair_distinct p f e h⟩

theorem pi_eq (p : N) (e f : Edge) (hne : e ≠ f) (x : H p) :
    r174AmbientRotation p (U p e) (U p f) (-𝟙,𝟘) x = flip p f (flip p e x) := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    unfold r174AmbientRotation r174PlaneComplement r174PlaneProjection r173RotationAction r169Frame FiniteMarkerPackets.edgeFlip
    repeat first | rw [omegaHaarCompletion_pair_difference_right] | rw [omegaHaarCompletion_pair_difference_left] |
      rw [omegaHaarCompletion_pair_add_right] | rw [omegaHaarCompletion_pair_scale_right] |
      rw [omegaHaarCompletion_pair_scale_left]
    rw [r163EdgeUnit_pair_distinct p e f (fun h => hne h.symm)]
    simp only [zero_mul,mul_zero,neg_zero,add_zero,zero_add,one_mul,neg_mul]
    have ht : (omegaRealTwo : F) = 𝟙+𝟙 := rfl
    rw [ht]
    open PolyId in
    let V := PE.var TreeN.zero
    let X := PE.var TreeN.one
    let Y := PE.var TreeN.two
    let L := PE.var (s TreeN.two)
    let R := PE.var (s (s TreeN.two))
    have hc : polyCheck (V + -(X*L+Y*R) + (-(X*L)+ -(Y*R)))
      ((V + -((PE.one+PE.one)*X*L)) + -((PE.one+PE.one)*Y*R)) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [omegaHaarCompletion_pair p z x,omegaHaarCompletion_pair p x (U p e),
      omegaHaarCompletion_pair p x (U p f),omegaHaarCompletion_pair p z (U p e),omegaHaarCompletion_pair p z (U p f)]) hc

theorem pi (p : N) (e f : Edge) (hne : e ≠ f) : Approx p (r174AmbientRotation p (U p e) (U p f) (-𝟙,𝟘)) := by
    rw [funext (pi_eq p e f hne)]
    exact compose p _ _ (edge p e) (edge p f)

theorem rotation_inv (p : N) (e f : Edge) (hne : e ≠ f) (q : r173RotationCoord)
    (hq : r173RotationUnit q) (h : Approx p (r174AmbientRotation p (U p e) (U p f) q)) :
    Approx p (r174AmbientRotation p (U p e) (U p f) (r173RotationInv q)) := by
    apply inverse p _ _ h
    intro x
    rw [r174AmbientRotation_comp p _ _ x (edge_frame p e f hne),r173Rotation_mul_inv q hq,r174AmbientRotation_one]

theorem rotation_comp (p : N) (e f : Edge) (hne : e ≠ f) (q q' : r173RotationCoord)
    (hq : Approx p (r174AmbientRotation p (U p e) (U p f) q))
    (hq' : Approx p (r174AmbientRotation p (U p e) (U p f) q')) :
    Approx p (r174AmbientRotation p (U p e) (U p f) (r173RotationMul q q')) := by
    have hh := compose p _ _ hq' hq
    have he : (fun x => r174AmbientRotation p (U p e) (U p f) q
      (r174AmbientRotation p (U p e) (U p f) q' x)) =
      r174AmbientRotation p (U p e) (U p f) (r173RotationMul q q') :=
        funext (fun x => r174AmbientRotation_comp p _ _ x (edge_frame p e f hne) q q')
    rw [he] at hh
    exact hh

end LocalStar.Rootless.PrimitiveStrongClosure
