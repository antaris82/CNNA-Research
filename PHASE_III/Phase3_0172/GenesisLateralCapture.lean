import Phase3_0172.GenesisLateralNamed

open CSR CRing TreeR ListOps
namespace LocalStar.Rootless

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "Z" => omegaHaarCompletion_zero
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "En" => omegaHaarCompletion_energy
local notation "I" => cnnaMemory_iter
local notation "L" => ffLateralLimit

theorem ff_lateral_limit_countdown (p : N) (g : FFLateralSite) (k d : TreeN) :
    I p (L p g false) k (ffLateralIn p g (k+d)) = ffLateralIn p g d := by
  induction k generalizing d with
  | nil => rfl
  | cons c k ih =>
    cases c
    change L p g false (I p (L p g false) k (ffLateralIn p g (s (k+d)))) = _
    rw [← TreeN.add_succ,ih (s d)]
    exact (ff_lateral_limit_arrows p g d).2.2.1

theorem ff_lateral_limit_dark_prehistory (p : N) (g : FFLateralSite) (k d : TreeN) :
    P p (ffBufferRead g.node g.arity g.out)
      (I p (L p g false) k (ffLateralIn p g (k+d))) = Z p := by
  rw [ff_lateral_limit_countdown]
  exact ff_buffer_read_cross p g.node g.arity g.out g.inlet g.separate d

theorem ff_lateral_limit_dark_ready (p : N) (g : FFLateralSite) (a : OmegaHaarAnchorIndex)
    (r x : H p) (hd : P p a (L p g false r) = Z p) :
    En p (P p a (L p g false (A p r x))) = En p (P p a (L p g false x)) ∧
    En p (P p a (L p g false (A p r x))) ≤ En p x := by
  rw [ff_lateral_limit_add,omegaHaarCompletion_reminimize_add,hd,omegaHaarCompletion_zero_add]
  refine ⟨rfl,?_⟩
  have h := omegaHaarCompletion_reminimize_energy_le p a (L p g false x)
  rw [ff_lateral_limit_energy] at h
  exact h

theorem ff_lateral_limit_norm_witness (p : N) (z : TreeZ) (h : TreeN) (hn : h ≠ o)
    (a : Word TreeN) (c d : Child (r248Arity o)) (hc : c.idx ≠ d.idx)
    (F : List (TreeZ × R181ResponseExpr)) (j : TreeN)
    (hj : TreeN.PathLE (ffRaySumBound F) j) :
    let g : FFLateralSite := ⟨z,h,hn,a,o,c,d,hc⟩
    let x := ffLateralOut p g j
    let y := ffLateralOut p g (s j)
    B p x x = 𝟙 ∧ B p y y = 𝟙 ∧
      B p y (D p (L p g false x) (ffRayFiniteSum p F x)) = 𝟙 := by
  let g : FFLateralSite := ⟨z,h,hn,a,o,c,d,hc⟩
  let x := ffLateralOut p g j
  let y := ffLateralOut p g (s j)
  change B p x x = 𝟙 ∧ B p y y = 𝟙 ∧ B p y (D p (L p g false x) (ffRayFiniteSum p F x)) = 𝟙
  have hg := ff_buffer_arm_gram p g.node g.arity g.out
  have hx : B p x x = 𝟙 := hg.1 j
  have hy : B p y y = 𝟙 := hg.1 (s j)
  have hz : B p y (ffRayFiniteSum p F x) = 𝟘 := ff_ray_sum_off_diagonal p z h hn a c F j hj
  have he : L p g false x = y := (ff_lateral_limit_arrows p g j).2.1
  refine ⟨hx,hy,?_⟩
  rw [he,omegaHaarCompletion_pair_difference_right,hy,hz,neg_zero,add_zero]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_lateral_limit_countdown
#print axioms LocalStar.Rootless.ff_lateral_limit_dark_prehistory
#print axioms LocalStar.Rootless.ff_lateral_limit_dark_ready
#print axioms LocalStar.Rootless.ff_lateral_limit_norm_witness
