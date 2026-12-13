import Phase3_0173.GenesisLateralCaptureLaws

open CSR CRing TField TreeR
namespace LocalStar.Rootless

local notation "o" => TreeN.zero
local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "Z" => omegaHaarCompletion_zero
local notation "L" => ffLateralLimit
local notation "X" => ffLateralOut
local notation "Y" => ffLateralIn
local notation "C" => ffComplexCut
local notation "S" => omegaHaarCompletion_scale
local notation "A" => omegaHaarCompletion_add
local notation "q" => r248Arity

structure FFParallelSite where
  first : FFLateralSite
  out₂ : Child (q first.arity)
  in₂ : Child (q first.arity)
  separate₂ : out₂.idx ≠ in₂.idx
  out_cross_out : first.out.idx ≠ out₂.idx
  out_cross_in : first.out.idx ≠ in₂.idx
  in_cross_out : first.inlet.idx ≠ out₂.idx
  in_cross_in : first.inlet.idx ≠ in₂.idx

def FFParallelSite.second (g : FFParallelSite) : FFLateralSite :=
  { g.first with out := g.out₂, inlet := g.in₂, separate := g.separate₂ }

def ffParallelLimit (p : N) (g : FFParallelSite) (x : H p) : H p :=
  L p g.first false (L p g.second false x)

theorem ff_lateral_foreign_cut (p : N) (g : FFLateralSite) (r : Bool) (a : OmegaHaarAnchorIndex)
    (h : ∀ j, P p a (X p g j) = Z p ∧ P p a (Y p g j) = Z p) (x : H p) :
    P p a (L p g r x) = P p a x := by
  apply omegaHaarCompletion_pair_ext p
  intro y
  have hf : L p g r (P p a y) = P p a y := by
    apply ff_lateral_limit_off_bank
    intro j
    constructor
    · rw [← omegaHaarCompletion_reminimize_selfAdjoint p a (X p g j) y,(h j).1,omegaHaarCompletion_pair_zero_left]
    · rw [← omegaHaarCompletion_reminimize_selfAdjoint p a (Y p g j) y,(h j).2,omegaHaarCompletion_pair_zero_left]
  calc
    B p y (P p a (L p g r x)) = B p (P p a y) (L p g r x) :=
      (omegaHaarCompletion_reminimize_selfAdjoint p _ _ _).symm
    _ = B p (L p g r (P p a y)) (L p g r x) := by rw [hf]
    _ = B p (P p a y) x := ff_lateral_limit_pair p g r _ _
    _ = B p y (P p a x) := omegaHaarCompletion_reminimize_selfAdjoint p _ _ _

private theorem ff_parallel_first_fixes_second (p : N) (g : FFParallelSite) (r : Bool) (j : TreeN) :
    L p g.first r (X p g.second j) = X p g.second j ∧
      L p g.first r (Y p g.second j) = Y p g.second j := by
  have h (c : Child (q g.first.arity)) (hc : g.first.out.idx ≠ c.idx) (hd : g.first.inlet.idx ≠ c.idx) :
      L p g.first r (ffBufferMode p g.first.node g.first.arity (ffBufferWord g.first.arity c j)) =
        ffBufferMode p g.first.node g.first.arity (ffBufferWord g.first.arity c j) := by
    apply ff_lateral_limit_off_bank
    intro k
    exact ⟨ff_buffer_arms_orthogonal p g.first.node g.first.arity g.first.out c (fun he => hc (congrArg Child.idx he)) k j,
      ff_buffer_arms_orthogonal p g.first.node g.first.arity g.first.inlet c (fun he => hd (congrArg Child.idx he)) k j⟩
  exact ⟨h g.out₂ g.out_cross_out g.in_cross_out,h g.in₂ g.out_cross_in g.in_cross_in⟩

private theorem ff_parallel_second_fixes_first (p : N) (g : FFParallelSite) (r : Bool) (j : TreeN) :
    L p g.second r (X p g.first j) = X p g.first j ∧
      L p g.second r (Y p g.first j) = Y p g.first j := by
  have h (c : Child (q g.first.arity)) (hc : g.out₂.idx ≠ c.idx) (hd : g.in₂.idx ≠ c.idx) :
      L p g.second r (ffBufferMode p g.first.node g.first.arity (ffBufferWord g.first.arity c j)) =
        ffBufferMode p g.first.node g.first.arity (ffBufferWord g.first.arity c j) := by
    apply ff_lateral_limit_off_bank
    intro k
    exact ⟨ff_buffer_arms_orthogonal p g.first.node g.first.arity g.out₂ c (fun he => hc (congrArg Child.idx he)) k j,
      ff_buffer_arms_orthogonal p g.first.node g.first.arity g.in₂ c (fun he => hd (congrArg Child.idx he)) k j⟩
  exact ⟨h g.first.out (Ne.symm g.out_cross_out) (Ne.symm g.out_cross_in),
    h g.first.inlet (Ne.symm g.in_cross_out) (Ne.symm g.in_cross_in)⟩

theorem ff_parallel_entry (p : N) (g : FFParallelSite) :
    ffParallelLimit p g (Y p g.first o) = X p g.first o ∧
      ffParallelLimit p g (Y p g.second o) = X p g.second o := by
  unfold ffParallelLimit
  constructor
  · rw [(ff_parallel_second_fixes_first p g false o).2]
    exact (ff_lateral_limit_arrows p g.first o).1
  · rw [(ff_lateral_limit_arrows p g.second o).1]
    exact (ff_parallel_first_fixes_second p g false o).1

theorem ff_parallel_output (p : N) (g : FFParallelSite) (j : TreeN) :
    ffParallelLimit p g (X p g.first j) = X p g.first (TreeN.succ j) ∧
      ffParallelLimit p g (X p g.second j) = X p g.second (TreeN.succ j) := by
  unfold ffParallelLimit
  constructor
  · rw [(ff_parallel_second_fixes_first p g false j).1]
    exact (ff_lateral_limit_arrows p g.first j).2.1
  · rw [(ff_lateral_limit_arrows p g.second j).2.1]
    exact (ff_parallel_first_fixes_second p g false (TreeN.succ j)).1

theorem ff_parallel_inlet (p : N) (g : FFParallelSite) (j : TreeN) :
    ffParallelLimit p g (Y p g.first (TreeN.succ j)) = Y p g.first j ∧
      ffParallelLimit p g (Y p g.second (TreeN.succ j)) = Y p g.second j := by
  unfold ffParallelLimit
  constructor
  · rw [(ff_parallel_second_fixes_first p g false (TreeN.succ j)).2]
    exact (ff_lateral_limit_arrows p g.first j).2.2.1
  · rw [(ff_lateral_limit_arrows p g.second j).2.2.1]
    exact (ff_parallel_first_fixes_second p g false j).2

theorem ff_parallel_grouped_transfer (p : N) (g : FFParallelSite) (x : H p)
    (ha : P p (C g.first) x = Z p) (hb : P p (C g.second) x = Z p) :
    A p (P p (C g.first) (ffParallelLimit p g x)) (P p (C g.second) (ffParallelLimit p g x)) =
      A p (S p (B p (Y p g.first o) x) (X p g.first o))
        (S p (B p (Y p g.second o) x) (X p g.second o)) := by
  have h1 (y : H p) : P p (C g.first) (L p g.second false y) = P p (C g.first) y := by
    apply ff_lateral_foreign_cut
    intro j
    exact ⟨ff_buffer_read_cross p g.first.node g.first.arity g.first.out g.out₂ g.out_cross_out j,
      ff_buffer_read_cross p g.first.node g.first.arity g.first.out g.in₂ g.out_cross_in j⟩
  have h2 (y : H p) : P p (C g.second) (L p g.first false y) = P p (C g.second) y := by
    apply ff_lateral_foreign_cut
    intro j
    exact ⟨ff_buffer_read_cross p g.first.node g.first.arity g.out₂ g.first.out (Ne.symm g.out_cross_out) j,
      ff_buffer_read_cross p g.first.node g.first.arity g.out₂ g.first.inlet (Ne.symm g.in_cross_out) j⟩
  have hdark : P p (C g.first) (L p g.second false x) = Z p := (h1 x).trans ha
  have he : B p (Y p g.first o) (L p g.second false x) = B p (Y p g.first o) x := by
    calc
      _ = B p (L p g.second false (Y p g.first o)) (L p g.second false x) := by
        rw [(ff_parallel_second_fixes_first p g false o).2]
      _ = _ := ff_lateral_limit_pair p g.second false _ _
  unfold ffParallelLimit
  rw [ff_complex_dark_transfer p g.first _ hdark,he,h2,ff_complex_dark_transfer p g.second x hb]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_lateral_foreign_cut
#print axioms LocalStar.Rootless.ff_parallel_entry
#print axioms LocalStar.Rootless.ff_parallel_output
#print axioms LocalStar.Rootless.ff_parallel_inlet
#print axioms LocalStar.Rootless.ff_parallel_grouped_transfer
