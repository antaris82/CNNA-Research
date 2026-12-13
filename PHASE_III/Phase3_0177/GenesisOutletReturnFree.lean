import Phase3_0175.GenesisExteriorOutlet

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "A" => omegaHaarCompletion_add
local notation "B" => omegaHaarCompletion_pair
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "a" => (fun p => r249Base p o)
local notation "P[" p "]" => omegaHaarCompletion_reminimize p (r249Base p TreeN.zero)
local notation "R[" p "]" => omegaHaarCompletion_residual p (r249Base p TreeN.zero)
local notation "U" => ffOutsideU
local notation "h" => ffOutsideHidden
local notation "eta" => ffOutsideEta

structure FFOutletGeometry (p : N) where
  k : TreeR QStar
  inlet : H p
  out : TreeN → H p
  slide : H p → H p
  reciprocal : k * B p (h p) (h p) = 𝟙
  inletOrth : B p inlet (h p) = 𝟘
  inletDark : P[p] inlet = Z p
  outDark : ∀ n, P[p] (out n) = Z p
  outOrth : ∀ n, B p (D p (h p) inlet) (out n) = 𝟘
  outUncoupled : ∀ n, U p (out n) = out n
  slideAdd : ∀ x y, slide (A p x y) = A p (slide x) (slide y)
  slideScale : ∀ t x, slide (S p t x) = S p t (slide x)
  slideRegion : ∀ x, P[p] x = x → slide x = x
  slideMouth : slide inlet = out o
  slideOut : ∀ n, slide (out n) = out (TreeN.succ n)

def ffOutletCoupled (p : N) (g : FFOutletGeometry p) : H p → H p :=
  ffOutletStep p g.k g.inlet g.slide

private theorem ffOutlet_region_orth (p : N) (g : FFOutletGeometry p)
    (x : H p) (hx : P[p] x = x) : B p (D p (h p) g.inlet) x = 𝟘 := by
  rw [← hx,omegaHaarCompletion_pair_difference_left,
    ← omegaHaarCompletion_reminimize_selfAdjoint,ff_outside_hidden_dark,
    omegaHaarCompletion_pair_zero_left,
    ← omegaHaarCompletion_reminimize_selfAdjoint,g.inletDark,
    omegaHaarCompletion_pair_zero_left,neg_zero,add_zero]

private theorem ffOutlet_PdarkScaled (p : N) (g : FFOutletGeometry p)
    (n : TreeN) (t : TreeR QStar) : P[p] (S p t (g.out n)) = Z p := by
  rw [omegaHaarCompletion_reminimize_scale,g.outDark]
  apply omegaHaarCompletion_pair_ext p
  intro z
  rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_zero_right,mul_zero]

private theorem ffOutlet_resDark (p : N) (x : H p) (hx : P[p] x = Z p) : R[p] x = x := by
  change D p x (P[p] x) = x
  rw [hx,p3gp_difference_zero_right]

private theorem ffOutlet_eta_fixed (p : N) : P[p] (eta p) = eta p :=
  r249_eta_fixed p o [p3daBinaryChild,p3daBinaryChild]

theorem ff_outlet_coupled_eta (p : N) (g : FFOutletGeometry p) :
    ffOutletCoupled p g (eta p) =
      A p (S p ffOutsideDecay (eta p)) (S p (-omegaRealTwo) (g.out o)) :=
  ff_outlet_step_eta p g.k g.inlet (g.out o) g.slide g.reciprocal g.inletOrth
    (ffOutlet_region_orth p g _ (ffOutlet_eta_fixed p)) g.slideAdd g.slideScale
    (g.slideRegion _ (ffOutlet_eta_fixed p)) g.slideMouth

theorem ff_outlet_coupled_hidden (p : N) (g : FFOutletGeometry p) :
    ffOutletCoupled p g (h p) =
      A p (S p ffOutsideInflux (eta p)) (S p ffOutsideDecay (g.out o)) := by
  unfold ffOutletCoupled ffOutletStep
  rw [ff_outside_hidden_step,ff_outlet_rank_add,ff_outlet_rank_scale,ff_outlet_rank_scale,
    ff_outlet_rank_pass p g.k _ _ (ffOutlet_region_orth p g _ (ffOutlet_eta_fixed p)),
    ff_outlet_matched_swap p g.k _ _ g.reciprocal g.inletOrth,
    g.slideAdd,g.slideScale,g.slideScale,g.slideRegion _ (ffOutlet_eta_fixed p),g.slideMouth]

theorem ff_outlet_coupled_interior (p : N) (g : FFOutletGeometry p) (x : H p) :
    ffOutletCoupled p g (P[p] x) = A p (P[p] (U p (P[p] x)))
      (S p (ffOutsideInput p x * -omegaRealTwo) (g.out o)) := by
  let y := U p (P[p] x)
  have hy : P[p] (P[p] y) = P[p] y := omegaHaarCompletion_reminimize_idem p _ y
  unfold ffOutletCoupled ffOutletStep
  change g.slide (ffOutletRankReflection p g.k (D p (h p) g.inlet) y) = _
  conv => lhs; rw [← omegaHaarCompletion_residual_decompose p (a p) y]
  rw [ff_outlet_rank_add,
    ff_outlet_rank_pass p g.k _ _ (ffOutlet_region_orth p g _ hy)]
  change g.slide (A p (P[p] y) (ffOutletRankReflection p g.k (D p (h p) g.inlet)
    (R[p] (U p (P[p] x))))) = _
  rw [ff_outside_input_rank_one,ff_outlet_rank_scale,
    ff_outlet_matched_swap p g.k _ _ g.reciprocal g.inletOrth,
    g.slideAdd,g.slideScale,g.slideRegion _ hy,g.slideMouth]

theorem ff_outlet_coupled_shift (p : N) (g : FFOutletGeometry p)
    (n : TreeN) (t : TreeR QStar) :
    ffOutletCoupled p g (S p t (g.out n)) = S p t (g.out (TreeN.succ n)) := by
  unfold ffOutletCoupled ffOutletStep
  rw [show U p (S p t (g.out n)) = S p t (U p (g.out n)) from
    r247_iter_scale p _ _ TreeN.one (g.out n) t,
    g.outUncoupled,ff_outlet_rank_scale,ff_outlet_rank_pass p g.k _ _ (g.outOrth n),
    g.slideScale,g.slideOut]

theorem ff_outlet_first_emission (p : N) (g : FFOutletGeometry p) (x : H p) :
    R[p] (ffOutletCoupled p g (P[p] x)) =
      S p (ffOutsideInput p x * -omegaRealTwo) (g.out o) := by
  rw [ff_outlet_coupled_interior,cnnaMemory_residual_add,ffOutlet_resDark p _ (ffOutlet_PdarkScaled p g _ _)]
  have he : R[p] (P[p] (U p (P[p] x))) = Z p := by
    change D p (P[p] (U p (P[p] x))) (P[p] (P[p] (U p (P[p] x)))) = Z p
    rw [omegaHaarCompletion_reminimize_idem]
    exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl
  rw [he,omegaHaarCompletion_zero_add]

theorem ff_outlet_emission_history (p : N) (g : FFOutletGeometry p) (x : H p) (n : TreeN) :
    cnnaMemory_iter p (fun y => R[p] (ffOutletCoupled p g y)) n
      (R[p] (ffOutletCoupled p g (P[p] x))) =
      S p (ffOutsideInput p x * -omegaRealTwo) (g.out n) := by
  induction n with
  | nil => exact ff_outlet_first_emission p g x
  | cons u n ih =>
    cases u
    change R[p] (ffOutletCoupled p g (cnnaMemory_iter p (fun y => R[p] (ffOutletCoupled p g y)) n _)) = _
    rw [ih,ff_outlet_coupled_shift,ffOutlet_resDark p _ (ffOutlet_PdarkScaled p g _ _)]
    rfl

theorem ff_outlet_all_return_kernels_zero (p : N) (g : FFOutletGeometry p)
    (x : H p) (n : TreeN) :
    P[p] (ffOutletCoupled p g (cnnaMemory_iter p (fun y => R[p] (ffOutletCoupled p g y)) n
      (R[p] (ffOutletCoupled p g (P[p] x))))) = Z p := by
  rw [ff_outlet_emission_history,ff_outlet_coupled_shift]
  exact ffOutlet_PdarkScaled p g _ _

private inductive FFOutletSpan (p : N) (g : FFOutletGeometry p) : H p → Prop
  | zero : FFOutletSpan p g (Z p)
  | mode (n : TreeN) (t : TreeR QStar) : FFOutletSpan p g (S p t (g.out n))
  | add {x y : H p} : FFOutletSpan p g x → FFOutletSpan p g y → FFOutletSpan p g (A p x y)

private theorem ffOutlet_span_dark (p : N) (g : FFOutletGeometry p)
    {x : H p} (hx : FFOutletSpan p g x) : P[p] x = Z p := by
  induction hx with
  | zero => exact omegaHaarCompletion_reminimize_zero p _
  | mode n t => exact ffOutlet_PdarkScaled p g n t
  | add _ _ h₁ h₂ =>
    rw [omegaHaarCompletion_reminimize_add,h₁,h₂,omegaHaarCompletion_zero_add]

private theorem ffOutlet_coupled_add (p : N) (g : FFOutletGeometry p) (x y : H p) :
    ffOutletCoupled p g (A p x y) = A p (ffOutletCoupled p g x) (ffOutletCoupled p g y) := by
  unfold ffOutletCoupled ffOutletStep
  rw [show U p (A p x y) = A p (U p x) (U p y) from
    r247_iter_add_vec p _ _ TreeN.one x y,ff_outlet_rank_add,g.slideAdd]

private theorem ffOutlet_coupled_zero (p : N) (g : FFOutletGeometry p) :
    ffOutletCoupled p g (Z p) = Z p := by
  have he := ff_outlet_coupled_shift p g o 𝟘
  rw [omegaHaarCompletion_scale_zero,omegaHaarCompletion_scale_zero] at he
  exact he

private theorem ffOutlet_span_invariant (p : N) (g : FFOutletGeometry p)
    {x : H p} (hx : FFOutletSpan p g x) : FFOutletSpan p g (ffOutletCoupled p g x) := by
  induction hx with
  | zero => rw [ffOutlet_coupled_zero]; exact .zero
  | mode n t => rw [ff_outlet_coupled_shift]; exact .mode _ _
  | add _ _ h₁ h₂ => rw [ffOutlet_coupled_add]; exact .add h₁ h₂

private theorem ffOutlet_coupled_decomp (p : N) (g : FFOutletGeometry p) (x : H p) (n : TreeN) :
    ∃ w, FFOutletSpan p g w ∧
      cnnaMemory_iter p (ffOutletCoupled p g) n (P[p] x) =
        A p (cnnaMemory_iter p (fun y => P[p] (U p y)) n (P[p] x)) w := by
  induction n with
  | nil =>
    exact ⟨Z p,.zero,(omegaHaarCompletion_add_zero p _).symm⟩
  | cons u n ih =>
    cases u
    obtain ⟨w, hw, he⟩ := ih
    let y := cnnaMemory_iter p (fun y => P[p] (U p y)) n (P[p] x)
    have hy : P[p] y = y := by
      cases n with
      | nil => exact omegaHaarCompletion_reminimize_idem p _ x
      | cons u j =>
        cases u
        exact omegaHaarCompletion_reminimize_idem p _ _
    let t := ffOutsideInput p y * -omegaRealTwo
    refine ⟨A p (S p t (g.out o)) (ffOutletCoupled p g w),
      .add (.mode _ _) (ffOutlet_span_invariant p g hw),?_⟩
    change ffOutletCoupled p g (cnnaMemory_iter p (ffOutletCoupled p g) n (P[p] x)) =
      A p (P[p] (U p y)) (A p (S p t (g.out o)) (ffOutletCoupled p g w))
    rw [he,ffOutlet_coupled_add]
    have hs := ff_outlet_coupled_interior p g y
    rw [hy] at hs
    change ffOutletCoupled p g y = A p (P[p] (U p y)) (S p t (g.out o)) at hs
    rw [hs,omegaHaarCompletion_add_assoc]

theorem ff_outlet_region_iterates_exactly (p : N) (g : FFOutletGeometry p) (x : H p)
    (n : TreeN) :
    P[p] (cnnaMemory_iter p (ffOutletCoupled p g) n (P[p] x)) =
      cnnaMemory_iter p (fun y => P[p] (U p y)) n (P[p] x) := by
  obtain ⟨w, hw, he⟩ := ffOutlet_coupled_decomp p g x n
  rw [he,omegaHaarCompletion_reminimize_add,ffOutlet_span_dark p g hw,omegaHaarCompletion_add_zero]
  cases n with
  | nil => exact omegaHaarCompletion_reminimize_idem p _ x
  | cons u j =>
    cases u
    exact omegaHaarCompletion_reminimize_idem p _ _

private theorem ffOutlet_region_eta_next (p : N) (t : TreeR QStar) :
    P[p] (U p (S p t (eta p))) = S p (t * ffOutsideDecay) (eta p) := by
  rw [show U p (S p t (eta p)) = S p t (U p (eta p)) from
    r247_iter_scale p _ _ TreeN.one (eta p) t,
    omegaHaarCompletion_reminimize_scale,ff_outside_eta_step,
    omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
    omegaHaarCompletion_reminimize_scale,ffOutlet_eta_fixed,ff_outside_hidden_dark]
  have hz : S p (-omegaRealTwo) (Z p) = Z p := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_zero_right,mul_zero]
  rw [hz,omegaHaarCompletion_add_zero,omegaHaarCompletion_scale_mul]

private theorem ffOutlet_eta_reduced (p : N) (n : TreeN) :
    cnnaMemory_iter p (fun y => P[p] (U p y)) n (eta p) =
      S p (ffOutsideDelay n 𝟙) (eta p) := by
  induction n with
  | nil => exact (omegaHaarCompletion_scale_one p _).symm
  | cons u n ih =>
    cases u
    change P[p] (U p (cnnaMemory_iter p (fun y => P[p] (U p y)) n (eta p))) = _
    rw [ih,ffOutlet_region_eta_next]
    rfl

theorem ff_outlet_eta_all_depths (p : N) (g : FFOutletGeometry p) (n : TreeN) :
    P[p] (cnnaMemory_iter p (ffOutletCoupled p g) n (eta p)) =
      S p (ffOutsideDelay n 𝟙) (eta p) := by
  have he := ff_outlet_region_iterates_exactly p g (eta p) n
  rw [ffOutlet_eta_fixed] at he
  exact he.trans (ffOutlet_eta_reduced p n)

theorem ff_outlet_eta_energy_all_depths (p : N) (g : FFOutletGeometry p) (n : TreeN) :
    omegaHaarCompletion_energy p (P[p] (cnnaMemory_iter p (ffOutletCoupled p g) n (eta p))) =
      (ffOutsideDelay n 𝟙 * ffOutsideDelay n 𝟙) * omegaHaarCompletion_energy p (eta p) := by
  rw [ff_outlet_eta_all_depths,omegaHaarCompletion_energy_scale]

theorem ff_outlet_initial_hidden_still_responds (p : N) (g : FFOutletGeometry p) :
    P[p] (h p) = Z p ∧ P[p] (ffOutletCoupled p g (h p)) = S p ffOutsideInflux (eta p) := by
  refine ⟨ff_outside_hidden_dark p,?_⟩
  rw [ff_outlet_coupled_hidden,omegaHaarCompletion_reminimize_add,
    omegaHaarCompletion_reminimize_scale p _ (eta p),ffOutlet_eta_fixed,
    ffOutlet_PdarkScaled p g,omegaHaarCompletion_add_zero]

theorem ff_outlet_coupled_pair (p : N) (g : FFOutletGeometry p)
    (hm : B p g.inlet g.inlet = B p (h p) (h p))
    (hs : ∀ x y, B p (g.slide x) (g.slide y) = B p x y) (x y : H p) :
    B p (ffOutletCoupled p g x) (ffOutletCoupled p g y) = B p x y := by
  unfold ffOutletCoupled ffOutletStep
  rw [hs,ff_outlet_rank_pair p g.k _ _ _
    (ff_outlet_matched_reflection p g.k _ _ g.reciprocal hm g.inletOrth),
    omegaHaarCompletion_responseStep_pair]

private theorem ffOutlet_energy_conserved (p : N) (g : FFOutletGeometry p)
    (hm : B p g.inlet g.inlet = B p (h p) (h p))
    (hs : ∀ x y, B p (g.slide x) (g.slide y) = B p x y) (x : H p) (n : TreeN) :
    omegaHaarCompletion_energy p (cnnaMemory_iter p (ffOutletCoupled p g) n x) =
      omegaHaarCompletion_energy p x := by
  induction n with
  | nil => rfl
  | cons u n ih =>
    cases u
    let y := cnnaMemory_iter p (ffOutletCoupled p g) n x
    change omegaHaarCompletion_energy p (ffOutletCoupled p g y) = _
    rw [← omegaHaarCompletion_pair_self,ff_outlet_coupled_pair p g hm hs,
      omegaHaarCompletion_pair_self]
    exact ih

theorem ff_outlet_eta_energy_split (p : N) (g : FFOutletGeometry p)
    (hm : B p g.inlet g.inlet = B p (h p) (h p))
    (hs : ∀ x y, B p (g.slide x) (g.slide y) = B p x y) (n : TreeN) :
    omegaHaarCompletion_energy p (eta p) =
      (ffOutsideDelay n 𝟙 * ffOutsideDelay n 𝟙) * omegaHaarCompletion_energy p (eta p) +
      omegaHaarCompletion_energy p (R[p] (cnnaMemory_iter p (ffOutletCoupled p g) n (eta p))) := by
  have he := omegaHaarCompletion_reminimize_pythagoras p (a p)
    (cnnaMemory_iter p (ffOutletCoupled p g) n (eta p))
  rw [ffOutlet_energy_conserved p g hm hs,ff_outlet_eta_energy_all_depths] at he
  exact he

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_outlet_coupled_eta
#print axioms LocalStar.Rootless.ff_outlet_coupled_hidden
#print axioms LocalStar.Rootless.ff_outlet_coupled_interior
#print axioms LocalStar.Rootless.ff_outlet_coupled_shift
#print axioms LocalStar.Rootless.ff_outlet_first_emission
#print axioms LocalStar.Rootless.ff_outlet_emission_history
#print axioms LocalStar.Rootless.ff_outlet_all_return_kernels_zero
#print axioms LocalStar.Rootless.ff_outlet_region_iterates_exactly
#print axioms LocalStar.Rootless.ff_outlet_eta_all_depths
#print axioms LocalStar.Rootless.ff_outlet_eta_energy_all_depths
#print axioms LocalStar.Rootless.ff_outlet_initial_hidden_still_responds
#print axioms LocalStar.Rootless.ff_outlet_coupled_pair
#print axioms LocalStar.Rootless.ff_outlet_eta_energy_split
