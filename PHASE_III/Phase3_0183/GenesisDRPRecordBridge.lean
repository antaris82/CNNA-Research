import Phase3_0177.GenesisPhaseRouting
import Phase3_0183.GenesisDRPTwoChannel

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "E" => omegaHaarCompletion_energy
local notation "I" => cnnaMemory_iter
local notation "T" => ffParallelLimit
local notation "F" => ffPersistentPhaseInput
local notation "W" => ffPersistentPhasePacket

private theorem ffDRPParallelAdd (p : N) (g : FFParallelSite) (x y : H p) :
    T p g (A p x y) = A p (T p g x) (T p g y) := by
  unfold ffParallelLimit
  simp only [ff_lateral_limit_add]

private theorem ffDRPParallelScale (p : N) (g : FFParallelSite) (a : TreeR QStar) (x : H p) :
    T p g (S p a x) = S p a (T p g x) := by
  unfold ffParallelLimit
  simp only [ff_lateral_limit_scale]

private theorem ffDRPRecordIterAdd (p : N) (g : FFParallelSite) (n : TreeN) (x y : H p) :
    I p (T p g) n (A p x y) = A p (I p (T p g) n x) (I p (T p g) n y) := by
  induction n with
  | nil => rfl
  | cons u n ih =>
    cases u
    change T p g (I p (T p g) n (A p x y)) = A p (T p g (I p (T p g) n x)) (T p g (I p (T p g) n y))
    rw [ih,ffDRPParallelAdd]

private theorem ffDRPRecordIterScale (p : N) (g : FFParallelSite) (n : TreeN) (a : TreeR QStar) (x : H p) :
    I p (T p g) n (S p a x) = S p a (I p (T p g) n x) := by
  induction n with
  | nil => rfl
  | cons u n ih =>
    cases u
    change T p g (I p (T p g) n (S p a x)) = S p a (T p g (I p (T p g) n x))
    rw [ih,ffDRPParallelScale]

theorem ff_drp_route_record_add (p : N) (g : FFParallelSite) (n : TreeN) (x y : H p) :
    ffRouteRecord p g n (A p x y) = A p (ffRouteRecord p g n x) (ffRouteRecord p g n y) := by
  unfold ffRouteRecord ffRouteDecode
  rw [ff_outlet_rank_add,ffDRPRecordIterAdd]

theorem ff_drp_route_record_scale (p : N) (g : FFParallelSite) (n : TreeN) (a : TreeR QStar) (x : H p) :
    ffRouteRecord p g n (S p a x) = S p a (ffRouteRecord p g n x) := by
  unfold ffRouteRecord ffRouteDecode
  rw [ff_outlet_rank_scale,ffDRPRecordIterScale]

def ffDRPRoutedPair (p : N) (g : FFParallelSite) (a d : TreeR QStar) : H p :=
    A p (S p a (F p g.first 𝟙)) (S p d (F p g.first (-𝟙)))

theorem ff_drp_routed_pair_cuts (p : N) (g : FFParallelSite) (n : TreeN) (a d : TreeR QStar) :
    P p (ffComplexCut g.first) (ffRouteRecord p g n (ffDRPRoutedPair p g a d)) = S p a (W p g.first n 𝟙) ∧
    P p (ffComplexCut g.second) (ffRouteRecord p g n (ffDRPRoutedPair p g a d)) = S p d (W p g.second n 𝟙) := by
  unfold ffDRPRoutedPair
  rw [ff_drp_route_record_add,ff_drp_route_record_scale p g n a (F p g.first 𝟙),
      ff_drp_route_record_scale p g n d (F p g.first (-𝟙))]
  constructor
  · rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_reminimize_scale,
      (ff_route_plus_record p g n).1,(ff_route_minus_record p g n).1,omegaHaarCompletion_scale_zeroVector,
      omegaHaarCompletion_add_zero]
  · rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_reminimize_scale,
      (ff_route_plus_record p g n).2,(ff_route_minus_record p g n).2,omegaHaarCompletion_scale_zeroVector,
      omegaHaarCompletion_zero_add]

theorem ff_drp_record_packet_energy (p : N) (g : FFLateralSite) (n : TreeN) :
    E p (W p g n 𝟙) = 𝟙 + 𝟙 := by
  have hg := ff_buffer_arm_gram p g.node g.arity g.out
  have hne : n ≠ s n := fun h => TreeN.lt_irrefl (s n) (h ▸ TreeN.lt_succ_self n)
  have h1 : ∀ m, B p (ffLateralOut p g m) (ffLateralOut p g m) = 𝟙 := fun m => hg.1 m
  have h2 : ∀ m m', m ≠ m' → B p (ffLateralOut p g m) (ffLateralOut p g m') = 𝟘 := fun m m' h => hg.2 m m' h
  unfold ffPersistentPhasePacket; rw [omegaHaarCompletion_scale_one,← omegaHaarCompletion_pair_self,
      omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,h1 n,h1 (s n),h2 n (s n) hne,h2 (s n) n (Ne.symm hne),add_zero,zero_add]

theorem ff_drp_routed_pair_energies (p : N) (g : FFParallelSite) (n : TreeN) (a d : TreeR QStar) :
    E p (P p (ffComplexCut g.first) (ffRouteRecord p g n (ffDRPRoutedPair p g a d))) = (a*a)*(𝟙+𝟙) ∧
    E p (P p (ffComplexCut g.second) (ffRouteRecord p g n (ffDRPRoutedPair p g a d))) = (d*d)*(𝟙+𝟙) := by
  obtain ⟨h₁,h₂⟩ := ff_drp_routed_pair_cuts p g n a d
  constructor
  · rw [h₁,omegaHaarCompletion_energy_scale,ff_drp_record_packet_energy]
  · rw [h₂,omegaHaarCompletion_energy_scale,ff_drp_record_packet_energy]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_drp_route_record_add
#print axioms LocalStar.Rootless.ff_drp_route_record_scale
#print axioms LocalStar.Rootless.ffDRPRoutedPair
#print axioms LocalStar.Rootless.ff_drp_routed_pair_cuts
#print axioms LocalStar.Rootless.ff_drp_record_packet_energy
#print axioms LocalStar.Rootless.ff_drp_routed_pair_energies
