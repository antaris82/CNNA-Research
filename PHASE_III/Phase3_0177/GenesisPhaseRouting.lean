import Phase3_0177.GenesisOutletBlock
import Phase3_0176.GenesisPersistentPhaseReadout
import Phase3_0173.GenesisParallelChannels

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
local notation "D" => omegaHaarCompletion_difference
local notation "Z" => omegaHaarCompletion_zero
local notation "L" => ffLateralLimit
local notation "X" => ffLateralOut
local notation "Y" => ffLateralIn
local notation "T" => ffParallelLimit
local notation "I" => cnnaMemory_iter
local notation "F" => ffPersistentPhaseInput
local notation "W" => ffPersistentPhasePacket
local notation "En" => omegaHaarCompletion_energy

private def ffRouteArity : TreeN := s (s o)
private def ffRouteC0 : Child (r248Arity ffRouteArity) := ⟨o,TreeN.zero_lt_succ _⟩
private def ffRouteC1 : Child (r248Arity ffRouteArity) := ⟨s o,TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_succ_self _))⟩
private def ffRouteC2 : Child (r248Arity ffRouteArity) := ⟨s (s o),TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_succ_self _)⟩
private def ffRouteC3 : Child (r248Arity ffRouteArity) := ⟨s (s (s o)),TreeN.lt_succ_self _⟩

def ffRouteSite (p : N) : FFParallelSite :=
  let g := ffBlockExteriorSite p
  let first : FFLateralSite := ⟨g.z,g.height,g.side,g.address,ffRouteArity,ffRouteC0,ffRouteC1,(show (o : TreeN) ≠ s o from by intro he; cases he)⟩
  ⟨first,ffRouteC2,ffRouteC3,(show (s (s o) : TreeN) ≠ s (s (s o)) from by intro he; cases he),(show (o : TreeN) ≠ s (s o) from by intro he; cases he),
    (show (o : TreeN) ≠ s (s (s o)) from by intro he; cases he),(show (s o : TreeN) ≠ s (s o) from by intro he; cases he),(show (s o : TreeN) ≠ s (s (s o)) from by intro he; cases he)⟩

private theorem ffRoute_add (p : N) (g : FFParallelSite) (x y : H p) :
    T p g (A p x y) = A p (T p g x) (T p g y) := by
  unfold ffParallelLimit
  simp only [ff_lateral_limit_add]

private theorem ffRoute_scale (p : N) (g : FFParallelSite) (t : TreeR QStar) (x : H p) :
    T p g (S p t x) = S p t (T p g x) := by
  unfold ffParallelLimit
  simp only [ff_lateral_limit_scale]

private theorem ffRoute_packet_transfer (p : N) (g : FFParallelSite) (a : FFLateralSite)
    (hm : T p g (Y p a o) = X p a o)
    (hi : T p g (Y p a (s o)) = Y p a o)
    (ho : ∀ j, T p g (X p a j) = X p a (s j)) (t : TreeR QStar) (n : TreeN) :
    I p (T p g) (s (s n)) (F p a t) = W p a n t := by
  induction n with
  | nil =>
    change T p g (T p g (A p (Y p a (s o)) (S p t (Y p a o)))) =
      A p (X p a o) (S p t (X p a (s o)))
    simp only [ffRoute_add,ffRoute_scale,hi,hm,ho]
  | cons c n ih =>
    cases c
    change T p g (I p (T p g) (s (s n)) (F p a t)) =
      A p (X p a (s n)) (S p t (X p a (s (s n))))
    rw [ih]
    unfold ffPersistentPhasePacket
    simp only [ffRoute_add,ffRoute_scale,ho]

theorem ff_route_two_packet_transfer (p : N) (g : FFParallelSite) (t : TreeR QStar) (n : TreeN) :
    I p (T p g) (s (s n)) (F p g.first t) = W p g.first n t ∧
      I p (T p g) (s (s n)) (F p g.second t) = W p g.second n t :=
  ⟨ffRoute_packet_transfer p g g.first (ff_parallel_entry p g).1 (ff_parallel_inlet p g o).1
    (fun j => (ff_parallel_output p g j).1) t n,
   ffRoute_packet_transfer p g g.second (ff_parallel_entry p g).2 (ff_parallel_inlet p g o).2
    (fun j => (ff_parallel_output p g j).2) t n⟩

private theorem ffRoute_cross_in (p : N) (g : FFParallelSite) (a b : TreeR QStar) :
    B p (F p g.second a) (F p g.first b) = 𝟘 := by
  have he (j k : TreeN) : B p (Y p g.second j) (Y p g.first k) = 𝟘 :=
    ff_buffer_arms_orthogonal p g.first.node g.first.arity g.in₂ g.first.inlet
      (fun hh => g.in_cross_in (congrArg Child.idx hh).symm) j k
  unfold ffPersistentPhaseInput
  simp only [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,he,mul_zero,add_zero]

private theorem ffRoute_opposite_in (p : N) (g : FFLateralSite) :
    B p (F p g (-𝟙)) (F p g 𝟙) = 𝟘 := by
  have hg := ff_buffer_arm_gram p g.node g.arity g.inlet
  have ha : B p (Y p g TreeN.one) (Y p g o) = 𝟘 := hg.2 _ _ (by intro he; cases he)
  have hb : B p (Y p g o) (Y p g TreeN.one) = 𝟘 := hg.2 _ _ (by intro he; cases he)
  have hc : B p (Y p g o) (Y p g o) = 𝟙 := hg.1 _
  have hd : B p (Y p g TreeN.one) (Y p g TreeN.one) = 𝟙 := hg.1 _
  unfold ffPersistentPhaseInput
  simp only [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,ha,hb,hc,hd,
    mul_zero,add_zero,zero_add,mul_one,one_mul,add_neg_cancel]

private theorem ffRoute_norm_plus (p : N) (g : FFLateralSite) : B p (F p g 𝟙) (F p g 𝟙) = 𝟙+𝟙 := by
  rw [omegaHaarCompletion_pair_self,ff_phase_input_energy,one_mul]

private theorem ffRoute_norm_minus (p : N) (g : FFLateralSite) : B p (F p g (-𝟙)) (F p g (-𝟙)) = 𝟙+𝟙 := by
  rw [omegaHaarCompletion_pair_self,ff_phase_input_energy,neg_mul,mul_neg,neg_neg,one_mul]

private def ffRouteHalf : TreeR QStar := ofQ (eps (K := QStar) TreeN.one)
private theorem ffRoute_half_two : ffRouteHalf * (𝟙+𝟙) = 𝟙 := by
  unfold ffRouteHalf
  change ofQ (eps (K := QStar) TreeN.one) * (ofQ (𝟙 : QStar) + ofQ (𝟙 : QStar)) = ofQ (𝟙 : QStar)
  rw [← ofQ_add,← ofQ_mul]
  exact congrArg ofQ (of_decide_eq_true (inst := decEqK _ _) (by decide +kernel))

def ffRouteDecode (p : N) (g : FFParallelSite) (x : H p) : H p :=
  ffOutletRankReflection p ffRouteHalf (D p (F p g.first (-𝟙)) (F p g.second 𝟙)) x

theorem ff_route_decode_plus (p : N) (g : FFParallelSite) :
    ffRouteDecode p g (F p g.first 𝟙) = F p g.first 𝟙 := by
  unfold ffRouteDecode
  apply ff_outlet_rank_pass
  rw [omegaHaarCompletion_pair_difference_left,ffRoute_opposite_in,ffRoute_cross_in,neg_zero,add_zero]

theorem ff_route_decode_minus (p : N) (g : FFParallelSite) :
    ffRouteDecode p g (F p g.first (-𝟙)) = F p g.second 𝟙 := by
  unfold ffRouteDecode
  apply ff_outlet_matched_swap
  · rw [ffRoute_norm_minus,ffRoute_half_two]
  · exact ffRoute_cross_in p g _ _

theorem ff_route_decode_pair (p : N) (g : FFParallelSite) (x y : H p) :
    B p (ffRouteDecode p g x) (ffRouteDecode p g y) = B p x y := by
  unfold ffRouteDecode
  apply ff_outlet_rank_pair
  apply ff_outlet_matched_reflection
  · rw [ffRoute_norm_minus,ffRoute_half_two]
  · rw [ffRoute_norm_plus,ffRoute_norm_minus]
  · exact ffRoute_cross_in p g _ _

private theorem ffRoute_read_packet (p : N) (g : FFLateralSite) (a : OmegaHaarAnchorIndex) (j : TreeN)
    (ha : ∀ k, P p a (X p g k) = X p g k) : P p a (W p g j 𝟙) = W p g j 𝟙 := by
  unfold ffPersistentPhasePacket
  simp only [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,ha]

private theorem ffRoute_read_dark (p : N) (g : FFLateralSite) (a : OmegaHaarAnchorIndex) (j : TreeN)
    (ha : ∀ k, P p a (X p g k) = Z p) : P p a (W p g j 𝟙) = Z p := by
  unfold ffPersistentPhasePacket
  simp only [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,ha,
    omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_add_zero]

def ffRouteRecord (p : N) (g : FFParallelSite) (n : TreeN) (x : H p) : H p :=
  I p (T p g) (s (s n)) (ffRouteDecode p g x)

theorem ff_route_plus_record (p : N) (g : FFParallelSite) (n : TreeN) :
    P p (ffComplexCut g.first) (ffRouteRecord p g n (F p g.first 𝟙)) = W p g.first n 𝟙 ∧
    P p (ffComplexCut g.second) (ffRouteRecord p g n (F p g.first 𝟙)) = Z p := by
  unfold ffRouteRecord
  rw [ff_route_decode_plus,(ff_route_two_packet_transfer p g 𝟙 n).1]
  exact ⟨ffRoute_read_packet p _ _ n (ff_lateral_read_out p g.first),
    ffRoute_read_dark p _ _ n (fun j => ff_buffer_read_cross p g.first.node g.first.arity g.out₂ g.first.out (Ne.symm g.out_cross_out) j)⟩

theorem ff_route_minus_record (p : N) (g : FFParallelSite) (n : TreeN) :
    P p (ffComplexCut g.first) (ffRouteRecord p g n (F p g.first (-𝟙))) = Z p ∧
    P p (ffComplexCut g.second) (ffRouteRecord p g n (F p g.first (-𝟙))) = W p g.second n 𝟙 := by
  unfold ffRouteRecord
  rw [ff_route_decode_minus,(ff_route_two_packet_transfer p g 𝟙 n).2]
  exact ⟨ffRoute_read_dark p _ _ n (fun j => ff_buffer_read_cross p g.first.node g.first.arity g.first.out g.out₂ g.out_cross_out j),
    ffRoute_read_packet p _ _ n (ff_lateral_read_out p g.second)⟩

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ffRouteSite
#print axioms LocalStar.Rootless.ff_route_two_packet_transfer
#print axioms LocalStar.Rootless.ff_route_decode_plus
#print axioms LocalStar.Rootless.ff_route_decode_minus
#print axioms LocalStar.Rootless.ff_route_decode_pair
#print axioms LocalStar.Rootless.ff_route_plus_record
#print axioms LocalStar.Rootless.ff_route_minus_record
