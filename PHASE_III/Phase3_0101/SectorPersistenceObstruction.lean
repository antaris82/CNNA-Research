import Phase3_0100.GlobalCommutant

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

theorem p3cy_sector_not_universal_commutant (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex) :
    ¬ R181SectorCommutant p (omegaHaarCompletion_reminimize p a) := by
  intro h
  let c : Child (r248Arity a.b) := Child.first (TreeN.zero_lt_succ _)
  let U := p3cxEtaAt p a [c]
  let e := (omegaParent TreeN.zero a.root,omegaIncoming TreeN.zero a.root)
  let V := r163EdgeUnit p e
  let s := p3cxAnchorScalar p (omegaHaarCompletion_reminimize p a) ⟨p,TreeN.zero⟩
  have ha := omegaHaarCompletion_reminimize_add p a
  have hs : ∀ r X, omegaHaarCompletion_reminimize p a (omegaHaarCompletion_scale p r X) =
      omegaHaarCompletion_scale p r (omegaHaarCompletion_reminimize p a X) :=
    fun r X => omegaHaarCompletion_reminimize_scale p a X r
  have hu : U = omegaHaarCompletion_scale p s U :=
    (p3cx_eta_at_fixed p a [c]).symm.trans (p3cx_global_real_commutant_scalar p _ h ha hs U)
  have hv : omegaHaarCompletion_zero p = omegaHaarCompletion_scale p s V :=
    (r185Omitted_unit_zero p a e (r185OmitRegion_incoming a)).symm.trans (p3cx_global_real_commutant_scalar p _ h ha hs V)
  have h1 := congrArg (omegaHaarCompletion_pair p U) hu
  have h0 := congrArg (omegaHaarCompletion_pair p V) hv
  have hU : omegaHaarCompletion_pair p U U = 𝟙 := p3cx_eta_at_root_unit p a c
  have hV : omegaHaarCompletion_pair p V V = 𝟙 := r163EdgeUnit_pair_self p e
  rw [omegaHaarCompletion_pair_scale_right,hU,mul_one] at h1
  rw [omegaHaarCompletion_pair_zero_right,omegaHaarCompletion_pair_scale_right,hV,mul_one] at h0
  exact r171Positive_ne_zero (𝟙 : TreeR QStar) (TreeR.ofQ_lt_ofQ (zero_lt_one (K := QStar))) (h1.trans h0.symm)

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3cy_sector_not_universal_commutant
