import Phase3_0130.WindowTransport

/-!
Host test 3.0130 (Claude): energy splitting of nested windows.
For nested anchors a' <= a <= d <= d' the outer window energy splits
exactly into the inner window energy and the energy of the ring
W_{a',d'} x - W_{a,d} x.  This is the additivity premise that a
resolution-type weight family on the diagonal windows needs.
Reuses p3eh_window_absorption, p3eb_increment_idem and
p3eb_increment_selfAdjoint; no new structure.
-/

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless
open Energy

section
variable (o : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion o
local notation "W" => p3ebIncrement o
local notation "B" => omegaHaarCompletion_pair o
local notation "D" => omegaHaarCompletion_difference o
local notation "E" => omegaHaarCompletion_energy o

theorem p3ehHost_nested_cross (a d a' d' : OmegaHaarAnchorIndex)
    (ha : OmegaHaarAnchorLE a' a) (h : OmegaHaarAnchorLE a d)
    (hd : OmegaHaarAnchorLE d d') (x : H) :
    B (W a d x) (W a' d' x) = B (W a d x) (W a d x) := by
  have hn := omegaHaarAnchorLE_trans _ _ _ (omegaHaarAnchorLE_trans _ _ _ ha h) hd
  calc
    B (W a d x) (W a' d' x) = B (W a' d' (W a d x)) x :=
      (p3eb_increment_selfAdjoint o a' d' (W a d x) x).symm
    _ = B (W a d x) x := by rw [p3eh_window_absorption o a d a' d' ha h hd x]
    _ = B (W a d (W a d x)) x := by rw [p3eb_increment_idem o a d h x]
    _ = B (W a d x) (W a d x) := p3eb_increment_selfAdjoint o a d (W a d x) x

theorem p3ehHost_nested_energy_split (a d a' d' : OmegaHaarAnchorIndex)
    (ha : OmegaHaarAnchorLE a' a) (h : OmegaHaarAnchorLE a d)
    (hd : OmegaHaarAnchorLE d d') (x : H) :
    E (W a' d' x) = E (W a d x) + E (D (W a' d' x) (W a d x)) := by
  have hc := p3ehHost_nested_cross o a d a' d' ha h hd x
  have hc' : B (W a' d' x) (W a d x) = B (W a d x) (W a d x) :=
    (omegaHaarCompletion_pair_comm o _ _).trans hc
  rw [← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self,
    omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_difference_right,hc,hc',add_neg_cancel,neg_zero,add_zero,
    ← CSR.add_assoc,CSR.add_comm (B (W a d x) (W a d x)),CSR.add_assoc,
    add_neg_cancel,add_zero]

theorem p3ehHost_diagonal_energy_split {m n : TreeN} (hmn : TreeN.PathLE m n) (x : H) :
    E (W (p3egHostInner n) (p3egHostOuter n) x) =
      E (W (p3egHostInner m) (p3egHostOuter m) x) +
      E (D (W (p3egHostInner n) (p3egHostOuter n) x) (W (p3egHostInner m) (p3egHostOuter m) x)) := by
  obtain ⟨ha,hd⟩ := p3egHost_diagonal_monotone hmn
  exact p3ehHost_nested_energy_split o _ _ _ _ ha (p3egHost_diagonal_nested m) hd x

theorem p3ehHost_diagonal_energy_monotone {m n : TreeN} (hmn : TreeN.PathLE m n) (x : H) :
    E (W (p3egHostInner m) (p3egHostOuter m) x) ≤ E (W (p3egHostInner n) (p3egHostOuter n) x) := by
  rw [p3ehHost_diagonal_energy_split o hmn x]
  have h0 := omegaHaarCompletion_energy_nonneg o
    (D (W (p3egHostInner n) (p3egHostOuter n) x) (W (p3egHostInner m) (p3egHostOuter m) x))
  have := TreeR.add_le_add (TreeR.le_refl (E (W (p3egHostInner m) (p3egHostOuter m) x))) h0
  rwa [add_zero] at this

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3ehHost_nested_cross
#print axioms LocalStar.Rootless.p3ehHost_nested_energy_split
#print axioms LocalStar.Rootless.p3ehHost_diagonal_energy_split
#print axioms LocalStar.Rootless.p3ehHost_diagonal_energy_monotone
