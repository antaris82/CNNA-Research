import Phase3_0175.GenesisExteriorOutlet

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "R" => TreeR QStar
local notation "A" => omegaHaarCompletion_add
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "En" => omegaHaarCompletion_energy
local notation "I" => cnnaMemory_iter

def ffOutletPower (c : R) : TreeN → R
  | .zero => 𝟙
  | .succ n => ffOutletPower c n * c

def ffOutletIterTail (p : N) (T : H p → H p) (c : R) (w : H p) : TreeN → H p
  | .zero => Z p
  | .succ n => A p (S p (ffOutletPower c n) w) (T (ffOutletIterTail p T c w n))

theorem ff_outlet_iteration_decompose (p : N) (T : H p → H p) (c : R) (u w : H p)
    (ha : ∀ x y, T (A p x y) = A p (T x) (T y))
    (hs : ∀ t x, T (S p t x) = S p t (T x))
    (he : T u = A p (S p c u) w) (n : TreeN) :
    I p T n u = A p (S p (ffOutletPower c n) u) (ffOutletIterTail p T c w n) := by
  induction n with
  | nil =>
    change u = A p (S p 𝟙 u) (Z p)
    rw [omegaHaarCompletion_scale_one,omegaHaarCompletion_add_zero]
  | cons j n ih =>
    cases j
    change T (I p T n u) = A p (S p (ffOutletPower c n * c) u)
      (A p (S p (ffOutletPower c n) w) (T (ffOutletIterTail p T c w n)))
    rw [ih,ha,hs,he,omegaHaarCompletion_scale_add,omegaHaarCompletion_scale_mul,omegaHaarCompletion_add_assoc]

private theorem ff_outlet_iter_zero_fixed (p : N) (a : OmegaHaarAnchorIndex) : P p a (Z p) = Z p := by
  apply omegaHaarCompletion_pair_ext p
  intro z
  rw [← omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarCompletion_pair_zero_right,
    omegaHaarCompletion_pair_zero_right]

theorem ff_outlet_iteration_tail_fixed (p : N) (T : H p → H p) (c : R) (w : H p)
    (b : OmegaHaarAnchorIndex) (hw : P p b w = w)
    (hi : ∀ x, P p b x = x → P p b (T x) = T x) (n : TreeN) :
    P p b (ffOutletIterTail p T c w n) = ffOutletIterTail p T c w n := by
  induction n with
  | nil => exact ff_outlet_iter_zero_fixed p b
  | cons j n ih =>
    cases j
    change P p b (A p (S p (ffOutletPower c n) w) (T (ffOutletIterTail p T c w n))) = A p (S p (ffOutletPower c n) w) (T (ffOutletIterTail p T c w n))
    rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,hw,hi _ ih]

theorem ff_outlet_iteration_projected (p : N) (T : H p → H p) (c : R) (u w : H p)
    (a b : OmegaHaarAnchorIndex)
    (ha : ∀ x y, T (A p x y) = A p (T x) (T y))
    (hs : ∀ t x, T (S p t x) = S p t (T x))
    (he : T u = A p (S p c u) w) (hu : P p a u = u) (hw : P p b w = w)
    (hi : ∀ x, P p b x = x → P p b (T x) = T x)
    (hd : ∀ x, P p b x = x → P p a x = Z p) (n : TreeN) :
    P p a (I p T n u) = S p (ffOutletPower c n) u := by
  have ht := hd _ (ff_outlet_iteration_tail_fixed p T c w b hw hi n)
  rw [ff_outlet_iteration_decompose p T c u w ha hs he n,
    omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,hu,ht,
    omegaHaarCompletion_add_zero]

theorem ff_outlet_iteration_energy (p : N) (T : H p → H p) (c : R) (u w : H p)
    (a b : OmegaHaarAnchorIndex)
    (ha : ∀ x y, T (A p x y) = A p (T x) (T y))
    (hs : ∀ t x, T (S p t x) = S p t (T x))
    (he : T u = A p (S p c u) w) (hu : P p a u = u) (hw : P p b w = w)
    (hi : ∀ x, P p b x = x → P p b (T x) = T x)
    (hd : ∀ x, P p b x = x → P p a x = Z p) (n : TreeN) :
    En p (P p a (I p T n u)) = (ffOutletPower c n * ffOutletPower c n) * En p u := by
  rw [ff_outlet_iteration_projected p T c u w a b ha hs he hu hw hi hd n,
    omegaHaarCompletion_energy_scale]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_outlet_iteration_decompose
#print axioms LocalStar.Rootless.ff_outlet_iteration_tail_fixed
#print axioms LocalStar.Rootless.ff_outlet_iteration_projected
#print axioms LocalStar.Rootless.ff_outlet_iteration_energy
