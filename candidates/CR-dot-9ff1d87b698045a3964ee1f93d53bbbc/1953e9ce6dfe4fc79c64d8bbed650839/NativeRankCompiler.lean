import NativeRankElimination
import Phase3_0256.CR91d2748cMirrorEstimate
import Phase3_0256.CR91d2748cMirrorWord

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.NativeRankCompiler
open NativeRankElimination PrimitiveStrongClosure NativeAllEdgeGivens FTree SComplex PolyId
local notation "N" => OmegaNode TreeN.zero
local notation "Edge" => OmegaOrientedEdge TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "U" => r163EdgeUnit
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
local notation "Z" => omegaHaarCompletion_zero
local notation "M" => ffOutletRankReflection
local notation "flip" => FiniteMarkerPackets.edgeFlip
local notation "t" => omegaRealTwo
local notation "s" => TreeN.succ
local notation "o" => TreeN.zero

theorem finite_elimination (p : N) (v : H p) (L : List Edge) (hL : r178FiniteSupported p L v)
    (hv : 𝟘 < B p v v) : ∃ e, Nonempty (Elimination p e v) := by
    obtain ⟨e,he⟩ := (Run3.positiveEnergy_iff_edgeApartZero p v).mp hv
    have ha : TreeR.RApart (r164EdgeCoord p v e) 𝟘 := by
      have hh : r164EdgeCoord p (Z p) e = 𝟘 := omegaHaarCompletion_pair_zero_left p (U p e)
      rw [hh] at he
      exact he
    let l := filterL (fun f : Edge => decide (f≠e)) (dedupL L)
    have hnd : NodupL l := nodup_filterL _ (nodup_dedupL L)
    have hen : ¬ InL e l := by
      intro hh
      have h := (inL_filterL_iff (fun f : Edge => decide (f≠e)) e (dedupL L)).mp hh
      have hh' := of_decide_eq_true h.2
      exact hh' rfl
    have hs : ∀ f, ¬ InL f (e::l) → r164EdgeCoord p v f=𝟘 := by
      intro f hf
      apply hL
      intro hfL
      have hne : f≠e := fun hh => hf (Or.inl hh)
      apply hf
      apply Or.inr
      exact (inL_filterL_iff _ _ _).mpr ⟨(mem_dedupL _ _).mpr hfL,decide_eq_true hne⟩
    have hproj := (r164EdgeProjection_fixed_iff p (e::l) ⟨hen,hnd⟩ v).mpr hs
    change A p (S p (r164EdgeCoord p v e) (U p e)) (r164EdgeSum p l (r164EdgeCoord p v)) = v at hproj
    have hel := eliminate p e l hnd hen (r164EdgeCoord p v e) ha (r164EdgeCoord p v)
    rw [hproj] at hel
    exact ⟨e,hel⟩

theorem scaled_rank (p : N) (e : Edge) (a r : F) (x : H p) (hr : a*(r*r)=t) :
    M p a (S p r (U p e)) x = flip p e x := by
    rw [StrongMarker.flip_rank]
    unfold ffOutletRankReflection
    rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_scale_mul]
    have hh : (a*(r*B p (U p e) x))*r = (a*(r*r))*B p (U p e) x := by
      let X := PE.var o
      let Y := PE.var (s o)
      let L := PE.var (s (s o))
      have hc : polyCheck ((X*(Y*L))*Y) ((X*(Y*Y))*L) = true := by decide +kernel
      exact polyCheck_sound (ρ := lookup [a,r,B p (U p e) x]) hc
    rw [hh,hr]

theorem rank_covariance (p : N) (T : H p → H p) (hi : Isom p T) (v x : H p) (a : F) :
    T (M p a v x) = M p a (T v) (T x) := by
    unfold ffOutletRankReflection
    rw [maps_diff p T hi,EdgeLift.maps_scale p T hi,hi]

theorem eliminating_rank (p : N) (e : Edge) (v : H p) (a : F) (ha : a*B p v v=𝟙+𝟙)
    (d : Elimination p e v) : Approx p (M p a v) := by
    have he := d.pairing v v
    rw [d.output,omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
      r163EdgeUnit_pair_self,mul_one] at he
    have hr : a*(d.radius*d.radius)=t := by rw [he,ha]; rfl
    have hb := inverse p d.forward d.backward d.approximation d.right_inv
    have h := compose p d.forward (flip p e) d.approximation (edge p e)
    have hh := compose p _ d.backward h hb
    have heq : (fun x => d.backward (flip p e (d.forward x))) = M p a v := by
      funext x
      have hT : d.forward (M p a v x) = flip p e (d.forward x) := by
        rw [rank_covariance p d.forward d.pairing,d.output,scaled_rank p e a d.radius _ hr]
      rw [← hT,d.left_inv]
    change Approx p (fun x => d.backward (flip p e (d.forward x))) at hh
    rw [heq] at hh
    exact hh

theorem finite_supported (p : N) (v : H p) (a : F) (ha : a*B p v v=𝟙+𝟙)
    (L : List Edge) (hL : r178FiniteSupported p L v) : Approx p (M p a v) := by
    have hp : 𝟘 < a*B p v v := by
      rw [ha]
      exact r177Positive_add _ _ TreeR.zero_lt_one TreeR.zero_lt_one
    have h := TreeR.apart_of_apart_mul_right (Or.inr hp)
    have hv : 𝟘 < B p v v := by
      rcases h with hn|hv
      · exact (TreeR.not_lt_of_le (omegaHaarCompletion_pair_nonneg p v) hn).elim
      · exact hv
    obtain ⟨e,⟨d⟩⟩ := finite_elimination p v L hL hv
    exact eliminating_rank p e v a ha d

theorem mixed (p : N) (v : H p) (a : F) (ha : a*B p v v=𝟙+𝟙) (hm : CNNA.MarkCoupling.Mix p v) :
    Approx p (M p a v) := by
    obtain ⟨L,hL⟩ := CNNA.CoherentTurns.support p hm
    exact finite_supported p v a ha L hL

theorem arbitrary (p : N) (v : H p) (a : F) (ha : a*B p v v=𝟙+𝟙) :
    Approx p (M p a v) := by
    apply relative_limit p _
    intro k
    obtain ⟨w,b,hm,hb,he⟩ := CNNA.MirrorEstimate.approx p v a ha k
    exact ⟨M p b w,mixed p w b hb hm,fun x => by rw [p3g_sqdist_symm]; exact he x⟩

theorem mirror_word (p : N) (g : H p → H p) (h : CNNA.MirrorWord.Word p g) : Approx p g := by
    induction h with
    | identity => exact identity p
    | mirror hm ha => exact mixed p _ _ ha hm
    | compose _ _ hf hg => exact compose p _ _ hf hg

end LocalStar.Rootless.NativeRankCompiler
