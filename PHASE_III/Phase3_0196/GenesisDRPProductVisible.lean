import Phase3_0193.GenesisDRPRecordPullback


open CSR CRing TField TreeR LocalStar.PolyId
namespace LocalStar.Rootless

set_option maxHeartbeats 1500000

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "E" => omegaHaarCompletion_energy

private def v0 : PE := PE.var TreeN.zero
private def v1 : PE := PE.var (TreeN.succ TreeN.zero)
private def v2 : PE := PE.var (TreeN.succ (TreeN.succ TreeN.zero))
private def v3 : PE := PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))
private def v4 : PE := PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))
private def v5 : PE := PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))
private def v6 : PE := PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))
private def v7 : PE := PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))
private def v8 : PE := PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))))
private def v9 : PE := PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))))
private def v10 : PE := PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))))))

private theorem diffCert : polyCheck
    ((v0*v0)*v2+(-v1)*(v0*v4)+(v0*((-v1)*v4)+((-v1)*(-v1))*v3))
    ((v0*v0)*v2+(v1*v1)*v3+ -((v0*v1+v0*v1)*v4)) = true := by decide +kernel

theorem ff_drp_product_weighted_difference (p : N) (x y : H p) (a b : F) :
    E p (A p (S p a x) (S p (-b) y)) =
      (a*a)*E p x+(b*b)*E p y+ -((a*b+a*b)*B p x y) := by
    rw [← omegaHaarCompletion_pair_self, omegaHaarCompletion_pair_add_left,
      omegaHaarCompletion_pair_add_right, omegaHaarCompletion_pair_add_right]
    simp only [omegaHaarCompletion_pair_scale_left, omegaHaarCompletion_pair_scale_right,
      omegaHaarCompletion_pair_self]
    rw [omegaHaarCompletion_pair_comm p y x, omegaHaarCompletion_energy_scale, omegaHaarCompletion_energy_scale]
    exact polyCheck_sound (ρ := lookup [a,b,E p x,E p y,B p x y]) diffCert

private theorem threeCert : polyCheck
    (((v0*v0)*v2+(v1*v1)*v3+ -((v0*v1+v0*v1)*v8))+
      ((v1*v1)*v4+(v0*v0)*v5+ -((v1*v0+v1*v0)*v9))+
      (v0*v1)*(v6+v7+ -((PE.one+PE.one)*v10)))
    ((v0*v0)*(v2+v5)+(v1*v1)*(v4+v3)+(v0*v1)*(v6+v7)+
      -((v0*v1+v0*v1)*(v8+v9+v10))) = true := by decide +kernel

theorem ff_drp_product_three_channel_pair_bound (p : N) (lu lv ru rv tu tv : H p)
    (a b : F) (hab : RNonneg (a*b)) :
    (a*b+a*b)*(B p lu lv+B p ru rv+B p tu tv) ≤
      (a*a)*(E p lu+E p rv)+(b*b)*(E p ru+E p lv)+(a*b)*(E p tu+E p tv) := by
    have hl := omegaHaarCompletion_energy_nonneg p (A p (S p a lu) (S p (-b) lv))
    have hr := omegaHaarCompletion_energy_nonneg p (A p (S p b ru) (S p (-a) rv))
    have ht := omegaHaarCompletion_energy_nonneg p (A p (S p 𝟙 tu) (S p (-𝟙) tv))
    rw [ff_drp_product_weighted_difference] at hl hr ht
    simp only [mul_one,one_mul] at ht
    have hn := rnonneg_add (rnonneg_add hl hr) (rnonneg_mul hab ht)
    have he := polyCheck_sound (ρ := lookup [a,b,E p lu,E p lv,E p ru,E p rv,E p tu,E p tv,
        B p lu lv,B p ru rv,B p tu tv]) threeCert
    change
      (((a*a)*E p lu+(b*b)*E p lv+ -((a*b+a*b)*B p lu lv))+
      ((b*b)*E p ru+(a*a)*E p rv+ -((b*a+b*a)*B p ru rv))+
      (a*b)*(E p tu+E p tv+ -((𝟙+𝟙)*B p tu tv))) = _ at he
    simp only [neg_zero,add_zero] at hn
    rw [he] at hn
    exact hn

local notation "P" => omegaHaarCompletion_reminimize
local notation "D" => omegaHaarCompletion_residual

theorem ff_drp_product_one_cut_pair (p : N) (l : OmegaHaarAnchorIndex) (x y : H p) :
    B p x y = B p (P p l x) (P p l y) + B p (D p l x) (D p l y) := by
    conv => lhs; rw [← omegaHaarCompletion_residual_decompose p l x]
    rw [omegaHaarCompletion_pair_add_left]
    have h₁ : B p (P p l x) y = B p (P p l x) (P p l y) := by
      conv => lhs; rw [← omegaHaarCompletion_residual_decompose p l y]
      rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_reminimize_residual_pair_zero,add_zero]
    have h₂ : B p (D p l x) y = B p (D p l x) (D p l y) := by
      conv => lhs; rw [← omegaHaarCompletion_residual_decompose p l y]
      rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_comm p (D p l x) (P p l y),
        omegaHaarCompletion_reminimize_residual_pair_zero,zero_add]
    rw [h₁,h₂]

theorem ff_drp_product_two_cuts_pair (p : N) (l r : OmegaHaarAnchorIndex)
    (hd : R251EdgeDisjoint r l) (x y : H p) :
    B p x y = B p (P p l x) (P p l y) + B p (P p r x) (P p r y) +
      B p (D p r (D p l x)) (D p r (D p l y)) := by
    have hr (z : H p) : P p r z = P p r (D p l z) := by
      conv => lhs; rw [← omegaHaarCompletion_residual_decompose p l z]
      rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_disjoint_zero p r l _ hd,
        omegaHaarCompletion_zero_add]
    rw [ff_drp_product_one_cut_pair p l x y,ff_drp_product_one_cut_pair p r (D p l x) (D p l y),
      ← hr x, ← hr y, add_assoc]

theorem ff_drp_product_native_cut_bound (p : N) (l r : OmegaHaarAnchorIndex)
    (hd : R251EdgeDisjoint r l) (U : H p → H p)
    (hU : ∀ x y, B p (U x) (U y) = B p x y) (x y : H p) (a b : F) (hab : RNonneg (a*b)) :
    (a*b+a*b)*B p x y ≤
      (a*a)*(E p (P p l (U x))+E p (P p r (U y)))+
      (b*b)*(E p (P p r (U x))+E p (P p l (U y)))+
      (a*b)*(E p (D p r (D p l (U x)))+E p (D p r (D p l (U y)))) := by
    have h := ff_drp_product_three_channel_pair_bound p (P p l (U x)) (P p l (U y))
      (P p r (U x)) (P p r (U y)) (D p r (D p l (U x))) (D p r (D p l (U y))) a b hab
    rw [← ff_drp_product_two_cuts_pair p l r hd (U x) (U y),hU] at h
    exact h

theorem ff_drp_product_two_cuts_energy (p : N) (l r : OmegaHaarAnchorIndex)
    (hd : R251EdgeDisjoint r l) (x : H p) :
    E p x = E p (P p l x) + E p (P p r x) + E p (D p r (D p l x)) := by
    have h := ff_drp_product_two_cuts_pair p l r hd x x
    simp only [omegaHaarCompletion_pair_self] at h
    exact h

theorem ff_drp_product_calibrated_source_overlap (p : N) (g : FFLateralSite) (h : g.arity = TreeN.zero)
    (f : TreeN) (hf : TreeN.PathLE g.arity f) (a b c d : F) :
    B p (ffDRPSourceOnly p g f a b) (ffDRPSourceOnly p g f c d) =
      (a*c + b*d) * ffDRPRecordGain g f := by
    rw [ff_drp_source_span p g h f hf a b, ff_drp_source_span p g h f hf c d]
    simp only [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
      omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right]
    rw [omegaHaarCompletion_pair_comm p (ffDRPSourceOnly p g f 𝟘 𝟙) (ffDRPSourceOnly p g f 𝟙 𝟘),
      ff_drp_source_basis_orthogonal p g h f hf]
    simp only [mul_zero,add_zero,zero_add,omegaHaarCompletion_pair_self,
      ff_drp_calibrated_source_energy p g h f hf,mul_one,mul_zero,add_zero,zero_add,
      ← mul_assoc, right_distrib]
    rw [mul_comm c a, mul_comm d b]

local notation "twoF" => ((𝟙 : F)+𝟙)
local notation "threeF" => (twoF+𝟙)
local notation "sixF" => (twoF*threeF)

private theorem fullCert : polyCheck
    ((v7*v7)*(v0+v3)+(v8*v8)*(v2+v1)+(v7*v8)*(v4+v5))
    ((v7*v8)*((v0+v2+v4)+(v1+v3+v5))+
      (v7*v7+ -(v7*v8))*(v0+v3)+(v8*v8+ -(v7*v8))*(v2+v1)) = true := by decide +kernel

theorem ff_drp_product_absolute_pair_cap (p : N) (l r : OmegaHaarAnchorIndex)
    (hd : R251EdgeDisjoint r l) (U : H p → H p)
    (hU : ∀ x y, B p (U x) (U y) = B p x y) (x y : H p) :
    (sixF+sixF)*B p x y ≤
      sixF*(E p x+E p y)+
      (twoF*twoF+ -sixF)*(E p (P p l (U x))+E p (P p r (U y)))+
      (threeF*threeF+ -sixF)*(E p (P p r (U x))+E p (P p l (U y))) := by
    have hu : RNonneg (𝟙 : F) := by
      have hh := TreeR.le_of_lt (TreeR.zero_lt_one (K := QStar))
      change RNonneg ((𝟙 : F) + -𝟘) at hh
      rw [neg_zero,add_zero] at hh
      exact hh
    have h := ff_drp_product_native_cut_bound p l r hd U hU x y twoF threeF
      (rnonneg_mul (rnonneg_add hu hu) (rnonneg_add (rnonneg_add hu hu) hu))
    let lx := E p (P p l (U x))
    let ly := E p (P p l (U y))
    let rx := E p (P p r (U x))
    let ry := E p (P p r (U y))
    let tx := E p (D p r (D p l (U x)))
    let ty := E p (D p r (D p l (U y)))
    have eq := polyCheck_sound (ρ := lookup [lx,ly,rx,ry,tx,ty,B p x y,twoF,threeF]) fullCert
    have hx : lx+rx+tx = E p x := by
      calc
        lx+rx+tx = E p (U x) := (ff_drp_product_two_cuts_energy p l r hd (U x)).symm
        _ = E p x := by rw [← omegaHaarCompletion_pair_self, hU, omegaHaarCompletion_pair_self]
    have hy : ly+ry+ty = E p y := by
      calc
        ly+ry+ty = E p (U y) := (ff_drp_product_two_cuts_energy p l r hd (U y)).symm
        _ = E p y := by rw [← omegaHaarCompletion_pair_self, hU, omegaHaarCompletion_pair_self]
    change twoF*twoF*(lx+ry)+threeF*threeF*(rx+ly)+sixF*(tx+ty) =
      sixF*((lx+rx+tx)+(ly+ry+ty))+
      (twoF*twoF+ -sixF)*(lx+ry)+(threeF*threeF+ -sixF)*(rx+ly) at eq
    rw [hx,hy] at eq
    change (sixF+sixF)*B p x y ≤ twoF*twoF*(lx+ry)+threeF*threeF*(rx+ly)+sixF*(tx+ty) at h
    rw [eq] at h
    exact h

theorem ff_drp_product_register_disjoint (g : FFLateralSite) :
    R251EdgeDisjoint (ffDRPRegisterCut g true) (ffDRPRegisterCut g false) := by
    apply r188SeparatedCones_disjoint
    exact omega_distinct_child_cones TreeN.zero g.node _ _ (Ne.symm (ffDRPRegisterSite g).outOut)

theorem ff_drp_product_benchmark_source (p : N) (g : FFLateralSite) (h : g.arity = TreeN.zero)
    (f : TreeN) (hf : TreeN.PathLE g.arity f) :
    let fourF := threeF+𝟙
    let x := ffDRPSourceOnly p g f fourF threeF
    let y := ffDRPSourceOnly p g f threeF fourF
    E p x = E p y ∧
      (fourF*fourF+threeF*threeF)*B p x y = (fourF*threeF+threeF*fourF)*E p x := by
    let fourF := threeF+𝟙
    let x := ffDRPSourceOnly p g f fourF threeF
    let y := ffDRPSourceOnly p g f threeF fourF
    change E p x = E p y ∧
      (fourF*fourF+threeF*threeF)*B p x y = (fourF*threeF+threeF*fourF)*E p x
    have hx : E p x = ffDRPRecordGain g f*(fourF*fourF+threeF*threeF) := by
      rw [left_distrib]
      exact ff_drp_calibrated_source_energy p g h f hf fourF threeF
    have hy : E p y = ffDRPRecordGain g f*(threeF*threeF+fourF*fourF) := by
      rw [left_distrib]
      exact ff_drp_calibrated_source_energy p g h f hf threeF fourF
    have hb : B p x y = (fourF*threeF+threeF*fourF)*ffDRPRecordGain g f :=
      ff_drp_product_calibrated_source_overlap p g h f hf _ _ _ _
    constructor
    · rw [hx,hy, add_comm (fourF*fourF)]
    · rw [hx,hb, ← mul_assoc, mul_comm (fourF*fourF+threeF*threeF),mul_assoc,
        mul_comm (fourF*fourF+threeF*threeF)]

end LocalStar.Rootless


#print axioms LocalStar.Rootless.ff_drp_product_weighted_difference
#print axioms LocalStar.Rootless.ff_drp_product_three_channel_pair_bound

#print axioms LocalStar.Rootless.ff_drp_product_one_cut_pair
#print axioms LocalStar.Rootless.ff_drp_product_two_cuts_pair
#print axioms LocalStar.Rootless.ff_drp_product_native_cut_bound
#print axioms LocalStar.Rootless.ff_drp_product_two_cuts_energy
#print axioms LocalStar.Rootless.ff_drp_product_calibrated_source_overlap

#print axioms LocalStar.Rootless.ff_drp_product_absolute_pair_cap
#print axioms LocalStar.Rootless.ff_drp_product_register_disjoint

#print axioms LocalStar.Rootless.ff_drp_product_benchmark_source
