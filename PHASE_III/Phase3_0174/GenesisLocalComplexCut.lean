import Phase3_0173.GenesisComplexCutObstruction

open CSR CRing TreeR TOField
namespace LocalStar.Rootless

local notation "o" => TreeN.zero
local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
local notation "Z" => omegaHaarCompletion_zero
local notation "P" => omegaHaarCompletion_reminimize
local notation "E" => r181ResponseEval
local notation "st" => r181ResponseStar
local notation "L" => ffLateralLimit
local notation "X" => ffLateralOut
local notation "Y" => ffLateralIn

theorem ff_lateral_read_out (p : N) (g : FFLateralSite) (j : TreeN) :
    P p (ffComplexCut g) (X p g j) = X p g j :=
  ff_buffer_read_same p g.node g.arity g.out j

theorem ff_lateral_read_in (p : N) (g : FFLateralSite) (j : TreeN) :
    P p (ffComplexCut g) (Y p g j) = Z p :=
  ff_buffer_read_cross p g.node g.arity g.out g.inlet g.separate j

theorem ff_lateral_out_unit (p : N) (g : FFLateralSite) (j : TreeN) :
    B p (X p g j) (X p g j) = 𝟙 :=
  (ff_buffer_arm_gram p g.node g.arity g.out).1 j

theorem ff_lateral_in_unit (p : N) (g : FFLateralSite) (j : TreeN) :
    B p (Y p g j) (Y p g j) = 𝟙 :=
  (ff_buffer_arm_gram p g.node g.arity g.inlet).1 j

private theorem ff_complex_rank_one_local_no_I (p : N) (g : FFLateralSite) (U J : H p → H p)
    (ht : ∀ x, P p (ffComplexCut g) x = Z p →
      P p (ffComplexCut g) (U x) = S p (B p (Y p g o) x) (X p g o))
    (hw : U (Y p g o) = X p g o)
    (hz : J (Z p) = Z p)
    (hs : ∀ a x, J (S p a x) = S p a (J x))
    (hJ : J (J (X p g o)) = S p (-𝟙) (X p g o))
    (hP : ∀ x, P p (ffComplexCut g) (J x) = J (P p (ffComplexCut g) x))
    (hU : ∀ x, U (J x) = J (U x)) : False := by
  let u := X p g o
  let v := Y p g o
  have hdu : P p (ffComplexCut g) (J v) = Z p := by
    rw [hP,show P p (ffComplexCut g) v = Z p from ff_lateral_read_in p g o,hz]
  have hwrite : U v = u := hw
  have hfix : P p (ffComplexCut g) u = u := ff_lateral_read_out p g o
  let a := B p v (J v)
  have he : J u = S p a u := by
    have hh := ht (J v) hdu
    change P p (ffComplexCut g) (U (J v)) = S p a u at hh
    rw [hU,hwrite,hP,hfix] at hh
    exact hh
  have hj : J (J u) = S p (-𝟙) u := hJ
  rw [he,hs,he,omegaHaarCompletion_scale_mul] at hj
  have hu : B p u u = 𝟙 := (ff_buffer_arm_gram p g.node g.arity g.out).1 o
  have hscalar := congrArg (B p u) hj
  change B p u (S p (a*a) u) = B p u (S p (-𝟙) u) at hscalar
  rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,hu,mul_one,mul_one] at hscalar
  have hnn := omegaHaarCompletion_pair_nonneg p (S p a u)
  rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,hu,mul_one,hscalar] at hnn
  have hn := TreeR.add_lt_add_right (-(𝟙 : TreeR QStar)) (TreeR.zero_lt_one (K := QStar))
  rw [zero_add,add_neg_cancel] at hn
  exact TreeR.not_lt_of_le hnn hn

theorem ff_complex_no_cut_local (p : N) (g : FFLateralSite) (J : H p → H p)
    (hz : J (Z p) = Z p)
    (hs : ∀ a x, J (S p a x) = S p a (J x))
    (hJ : J (J (X p g o)) = S p (-𝟙) (X p g o))
    (hP : ∀ x, P p (ffComplexCut g) (J x) = J (P p (ffComplexCut g) x))
    (hU : ∀ x, L p g false (J x) = J (L p g false x)) : False :=
  ff_complex_rank_one_local_no_I p g (L p g false) J (ff_complex_dark_transfer p g)
    (ff_lateral_limit_arrows p g o).1 hz hs hJ hP hU

#print axioms LocalStar.Rootless.ff_lateral_read_out
#print axioms LocalStar.Rootless.ff_lateral_read_in
#print axioms LocalStar.Rootless.ff_lateral_out_unit
#print axioms LocalStar.Rootless.ff_lateral_in_unit
#print axioms LocalStar.Rootless.ff_complex_no_cut_local

end LocalStar.Rootless
