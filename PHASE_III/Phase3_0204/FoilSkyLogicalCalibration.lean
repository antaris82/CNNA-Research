import Phase3_0203.FoilResponseSky
import Phase3_0006.ComplexLie
import TreeAnalysis.FoundationsClosure

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless
open PolyId

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

local notation "N" => OmegaNode TreeN.zero
local notation "F" => TreeR QStar

private theorem ff_sky_phase_poly_1 (a b c d : F) :
    (((b*b)+((-a)*(-a)))+((d*d)+((-c)*(-c)))) = (((a*a)+(b*b))+((c*c)+(d*d))) := by
    let pa := PE.var TreeN.zero
    let pb := PE.var TreeN.one
    let pc := PE.var (TreeN.succ TreeN.one)
    let pd := PE.var (TreeN.succ (TreeN.succ TreeN.one))
    have hc : polyCheck (((pb*pb)+((-pa)*(-pa)))+((pd*pd)+((-pc)*(-pc)))) (((pa*pa)+(pb*pb))+((pc*pc)+(pd*pd))) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [a,b,c,d]) hc

private theorem ff_sky_phase_poly_2 (a b c d : F) :
    (((b*d)+((-a)*(-c)))+((b*d)+((-a)*(-c)))) = (((a*c)+(b*d))+((a*c)+(b*d))) := by
    let pa := PE.var TreeN.zero
    let pb := PE.var TreeN.one
    let pc := PE.var (TreeN.succ TreeN.one)
    let pd := PE.var (TreeN.succ (TreeN.succ TreeN.one))
    have hc : polyCheck (((pb*pd)+((-pa)*(-pc)))+((pb*pd)+((-pa)*(-pc)))) (((pa*pc)+(pb*pd))+((pa*pc)+(pb*pd))) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [a,b,c,d]) hc

private theorem ff_sky_phase_poly_3 (a b c d : F) :
    ((((-a)*d)+(-(b*(-c))))+(((-a)*d)+(-(b*(-c))))) = (((b*c)+(-(a*d)))+((b*c)+(-(a*d)))) := by
    let pa := PE.var TreeN.zero
    let pb := PE.var TreeN.one
    let pc := PE.var (TreeN.succ TreeN.one)
    let pd := PE.var (TreeN.succ (TreeN.succ TreeN.one))
    have hc : polyCheck ((((-pa)*pd)+(-(pb*(-pc))))+(((-pa)*pd)+(-(pb*(-pc))))) (((pb*pc)+(-(pa*pd)))+((pb*pc)+(-(pa*pd)))) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [a,b,c,d]) hc

private theorem ff_sky_phase_poly_4 (a b c d : F) :
    (((b*b)+((-a)*(-a)))+(-((d*d)+((-c)*(-c))))) = (((a*a)+(b*b))+(-((c*c)+(d*d)))) := by
    let pa := PE.var TreeN.zero
    let pb := PE.var TreeN.one
    let pc := PE.var (TreeN.succ TreeN.one)
    let pd := PE.var (TreeN.succ (TreeN.succ TreeN.one))
    have hc : polyCheck (((pb*pb)+((-pa)*(-pa)))+(-((pd*pd)+((-pc)*(-pc))))) (((pa*pa)+(pb*pb))+(-((pc*pc)+(pd*pd)))) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [a,b,c,d]) hc

theorem ff_sky_quarter_phase (a b c d : F) :
    ffSkyQuadratic b (-a) d (-c) = ffSkyQuadratic a b c d := by
    apply Cliff.v4_ext
    · exact ff_sky_phase_poly_1 a b c d
    · exact ff_sky_phase_poly_2 a b c d
    · exact ff_sky_phase_poly_3 a b c d
    · exact ff_sky_phase_poly_4 a b c d

theorem ff_sky_frame_phase_invariant (p : N) (k : TreeN) (i : Child (r248Arity k)) (ρ : R248Word k)
    (a b c d : F) :
    let v := r175Coords p (p3fFrame4 p k i ρ)
      (p3fFrame4Complex p k i ρ (r175Embed p (p3fFrame4 p k i ρ) ⟨a,b,c,d⟩))
    ffSkyQuadratic v.y1 v.y2 v.y3 v.y4 = ffSkyQuadratic a b c d := by
    dsimp only
    rw [p3f_frame4_complex_apply,r175Coords_embed]
    exact ff_sky_quarter_phase a b c d

private theorem ff_sky_polarization_poly (a b c d e f g h : F) :
    ((((((a*a)+(b*b))+((c*c)+(d*d)))*(((e*e)+(f*f))+((g*g)+(h*h))))+(-((((a*c)+(b*d))+((a*c)+(b*d)))*(((e*g)+(f*h))+((e*g)+(f*h))))))+((-((((b*c)+(-(a*d)))+((b*c)+(-(a*d))))*(((f*g)+(-(e*h)))+((f*g)+(-(e*h))))))+(-((((a*a)+(b*b))+(-((c*c)+(d*d))))*(((e*e)+(f*f))+(-((g*g)+(h*h)))))))) = (((((((a*g)+(-(b*h)))+(-(c*e)))+(d*f))*((((a*g)+(-(b*h)))+(-(c*e)))+(d*f)))+(((((a*h)+(b*g))+(-(c*f)))+(-(d*e)))*((((a*h)+(b*g))+(-(c*f)))+(-(d*e)))))+((((((a*g)+(-(b*h)))+(-(c*e)))+(d*f))*((((a*g)+(-(b*h)))+(-(c*e)))+(d*f)))+(((((a*h)+(b*g))+(-(c*f)))+(-(d*e)))*((((a*h)+(b*g))+(-(c*f)))+(-(d*e)))))) := by
    let pa := PE.var TreeN.zero
    let pb := PE.var TreeN.one
    let pc := PE.var (TreeN.succ TreeN.one)
    let pd := PE.var (TreeN.succ (TreeN.succ TreeN.one))
    let pe := PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))
    let pf := PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))
    let pg := PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))))
    let ph := PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))))
    have hc : polyCheck ((((((pa*pa)+(pb*pb))+((pc*pc)+(pd*pd)))*(((pe*pe)+(pf*pf))+((pg*pg)+(ph*ph))))+(-((((pa*pc)+(pb*pd))+((pa*pc)+(pb*pd)))*(((pe*pg)+(pf*ph))+((pe*pg)+(pf*ph))))))+((-((((pb*pc)+(-(pa*pd)))+((pb*pc)+(-(pa*pd))))*(((pf*pg)+(-(pe*ph)))+((pf*pg)+(-(pe*ph))))))+(-((((pa*pa)+(pb*pb))+(-((pc*pc)+(pd*pd))))*(((pe*pe)+(pf*pf))+(-((pg*pg)+(ph*ph)))))))) (((((((pa*pg)+(-(pb*ph)))+(-(pc*pe)))+(pd*pf))*((((pa*pg)+(-(pb*ph)))+(-(pc*pe)))+(pd*pf)))+(((((pa*ph)+(pb*pg))+(-(pc*pf)))+(-(pd*pe)))*((((pa*ph)+(pb*pg))+(-(pc*pf)))+(-(pd*pe)))))+((((((pa*pg)+(-(pb*ph)))+(-(pc*pe)))+(pd*pf))*((((pa*pg)+(-(pb*ph)))+(-(pc*pe)))+(pd*pf)))+(((((pa*ph)+(pb*pg))+(-(pc*pf)))+(-(pd*pe)))*((((pa*ph)+(pb*pg))+(-(pc*pf)))+(-(pd*pe)))))) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [a,b,c,d,e,f,g,h]) hc

theorem ff_sky_polarization (p : N) (k : TreeN) (i : Child (r248Arity k)) (ρ : R248Word k)
    (a b c d e f g h : F) :
    r176TwistedPair p (r165ProjectorReflection p (p3dProjector p k (i::ρ) TreeN.one))
      (r175Embed p (p3fFrame4 p k i ρ) (ffSkyQuadratic a b c d))
      (r175Embed p (p3fFrame4 p k i ρ) (ffSkyQuadratic e f g h)) =
    (((((((a*g)+(-(b*h)))+(-(c*e)))+(d*f))*((((a*g)+(-(b*h)))+(-(c*e)))+(d*f)))+(((((a*h)+(b*g))+(-(c*f)))+(-(d*e)))*((((a*h)+(b*g))+(-(c*f)))+(-(d*e)))))+((((((a*g)+(-(b*h)))+(-(c*e)))+(d*f))*((((a*g)+(-(b*h)))+(-(c*e)))+(d*f)))+(((((a*h)+(b*g))+(-(c*f)))+(-(d*e)))*((((a*h)+(b*g))+(-(c*f)))+(-(d*e)))))) := by
    rw [p3ea_increment_signed_pair]
    exact ff_sky_polarization_poly a b c d e f g h

def ffSkyScalarDefect (x : F) : F := x*x

theorem ff_sky_scalar_calibration (p : N) (k : TreeN) (i : Child (r248Arity k)) (ρ : R248Word k) (x : F) :
    r176TwistedPair p (r165ProjectorReflection p (p3dProjector p k (i::ρ) TreeN.one))
      (r175Embed p (p3fFrame4 p k i ρ) (ffSkyQuadratic 𝟙 𝟘 𝟘 𝟘))
      (r175Embed p (p3fFrame4 p k i ρ) (ffSkyQuadratic 𝟙 𝟘 x 𝟘)) =
    ffSkyScalarDefect x + ffSkyScalarDefect x := by
    rw [ff_sky_polarization]
    simp only [one_mul,zero_mul,mul_zero,neg_zero,add_zero,ffSkyScalarDefect]

theorem ff_sky_defect_zero_iff (x : F) : ffSkyScalarDefect x = 𝟘 ↔ x = 𝟘 := by
    change x*x = 𝟘 ↔ x = 𝟘
    constructor
    · intro h
      exact TreeR.eq_of_not_not_eq (fun hx => TreeR.mul_ne_zero' hx hx h)
    · intro h
      rw [h,zero_mul]

theorem ff_sky_defect_positive_iff (x : F) : 𝟘 < ffSkyScalarDefect x ↔ TreeR.RApart x 𝟘 := by
    change 𝟘 < x*x ↔ TreeR.RApart x 𝟘
    constructor
    · intro h
      exact TreeR.apart_of_apart_mul_left (Or.inr h)
    · intro h
      cases TreeR.apart_mul h h with
      | inl hl => exact False.elim (TreeR.not_lt_of_le (omegaReal_square_nonneg x) hl)
      | inr hr => exact hr

theorem ff_sky_defect_wlpo :
    (∀ x : F, ffSkyScalarDefect x = 𝟘 ∨ ffSkyScalarDefect x ≠ 𝟘) ↔ TreeR.WLPO := by
    apply Iff.trans _ (TreeR.decidableZero_iff_wlpo (K := QStar))
    constructor
    · intro hd x
      have he := ff_sky_defect_zero_iff x
      exact Or.elim (hd x) (fun hz => Or.inl (he.mp hz)) (fun hn => Or.inr (fun hz => hn (he.mpr hz)))
    · intro hd x
      have he := ff_sky_defect_zero_iff x
      exact Or.elim (hd x) (fun hz => Or.inl (he.mpr hz)) (fun hn => Or.inr (fun hz => hn (he.mp hz)))

theorem ff_sky_defect_markov :
    (∀ x : F, ffSkyScalarDefect x ≠ 𝟘 → 𝟘 < ffSkyScalarDefect x) ↔ TreeR.MarkovPrinciple := by
    apply Iff.trans _ (TreeR.neImpliesApart_iff_markov (K := QStar))
    constructor
    · intro hd x hx
      exact (ff_sky_defect_positive_iff x).mp (hd x (fun hz => hx ((ff_sky_defect_zero_iff x).mp hz)))
    · intro hd x hx
      exact (ff_sky_defect_positive_iff x).mpr (hd x (fun hz => hx ((ff_sky_defect_zero_iff x).mpr hz)))

theorem ff_sky_defect_lpo :
    (∀ x : F, ffSkyScalarDefect x = 𝟘 ∨ 𝟘 < ffSkyScalarDefect x) ↔ TreeR.LPO := by
    apply Iff.trans _ (TreeR.zeroOrApart_iff_lpo (K := QStar))
    constructor
    · intro hd x
      exact Or.elim (hd x) (fun hz => Or.inl ((ff_sky_defect_zero_iff x).mp hz))
        (fun hp => Or.inr ((ff_sky_defect_positive_iff x).mp hp))
    · intro hd x
      exact Or.elim (hd x) (fun hz => Or.inl ((ff_sky_defect_zero_iff x).mpr hz))
        (fun hp => Or.inr ((ff_sky_defect_positive_iff x).mpr hp))

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_sky_quarter_phase
#print axioms LocalStar.Rootless.ff_sky_frame_phase_invariant
#print axioms LocalStar.Rootless.ff_sky_polarization
#print axioms LocalStar.Rootless.ff_sky_scalar_calibration
#print axioms LocalStar.Rootless.ff_sky_defect_zero_iff
#print axioms LocalStar.Rootless.ff_sky_defect_positive_iff
#print axioms LocalStar.Rootless.ff_sky_defect_wlpo
#print axioms LocalStar.Rootless.ff_sky_defect_markov
#print axioms LocalStar.Rootless.ff_sky_defect_lpo
