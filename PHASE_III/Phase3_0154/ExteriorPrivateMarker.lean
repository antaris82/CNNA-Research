import Phase3_0154.ExteriorCrossProfile
import Phase3_0154.ExteriorRelay

open CSR CRing TField TreeR ListOps
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "R" => omegaHaarCompletion_reflection

theorem ff_private_marker_narrow (o : N) {b : TreeN} (r : FFMixedProfileRow b)
    (qs : List OmegaHaarAnchorIndex) (x : H o) (hx : P o (r249Base o b) x = x)
    (hq : ∀ q, q ∈ qs → ∀ n, ¬ InL (ffExtraEdge o b r.word r.marker.idx)
        (omegaSectorEdgeCut TreeN.zero q.root (r248Arity q.b) n))
    (hy : P o (r249Base o b)
        (p3exRunCuts o qs (R o (r249Deep o b r.partner r.word) x)) =
        p3exRunCuts o qs (R o (r249Deep o b r.partner r.word) x)) :
    R o (r249Deep o b r.partner r.word) x = R o (r249Deep o b b r.word) x := by
    have hz := ff_mixed_read_base o r _ hy
    have hm := (ff_mixed_read_run_omitted_zero_iff o r qs hq
        (R o (r249Deep o b r.partner r.word) x)).mp hz
    rw [ff_cross_marker_reflection o r x hx] at hm
    have htwo := ff_mixed_real_two_nonzero
    have hc : omegaHaarCompletion_pair o (r249Eta o b r.word) x = 𝟘 :=
        TreeR.eq_zero_of_mul_eq_zero_of_ne htwo hm
    have hp := (ff_cross_voiced_iff o r x hx).mpr hc
    unfold omegaHaarCompletion_reflection
    rw [hp]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_private_marker_narrow
