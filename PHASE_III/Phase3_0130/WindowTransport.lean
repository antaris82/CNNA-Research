import Phase3_0130.MonotoneDiagonal

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless
open Energy

section
variable (o : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion o
local notation "P" => omegaHaarCompletion_reminimize o
local notation "W" => p3ebIncrement o
local notation "Z" => omegaHaarCompletion_zero o

theorem p3eh_window_absorption (a d a' d' : OmegaHaarAnchorIndex)
    (ha : OmegaHaarAnchorLE a' a) (h : OmegaHaarAnchorLE a d)
    (hd : OmegaHaarAnchorLE d d') (x : H) :
    W a' d' (W a d x) = W a d x := by
  have hn := omegaHaarAnchorLE_trans _ _ _ (omegaHaarAnchorLE_trans _ _ _ ha h) hd
  have hf : P d (W a d x) = W a d x := p3dg_increment_fixed o a d h x
  have hk : P a (W a d x) = Z := p3dg_increment_killed o a d h x
  apply (p3eb_increment_fixed_iff o a' d' hn _).mpr
  constructor
  · calc
      P d' (W a d x) = P d' (P d (W a d x)) := congrArg (P d') hf.symm
      _ = P d (W a d x) := omegaHaarCompletion_reminimize_nested_up o d d' hd _
      _ = W a d x := hf
  · calc
      P a' (W a d x) = P a' (P a (W a d x)) := (omegaHaarCompletion_reminimize_nested_down o a' a ha _).symm
      _ = Z := by rw [hk,omegaHaarCompletion_reminimize_zero]

theorem p3eh_diagonal_absorption {m n : TreeN} (h : TreeN.PathLE m n) (x : H) :
    W (p3egHostInner n) (p3egHostOuter n) (W (p3egHostInner m) (p3egHostOuter m) x) =
      W (p3egHostInner m) (p3egHostOuter m) x := by
  obtain ⟨ha,hd⟩ := p3egHost_diagonal_monotone h
  exact p3eh_window_absorption o _ _ _ _ ha (p3egHost_diagonal_nested m) hd x

def p3ehCenteredWindow (c : TreeZ) (n : TreeN) (x : H) : H :=
  W ⟨.spine (TreeZ.ofN n + c),TreeN.zero⟩ ⟨.spine (-TreeZ.ofN n + c),n⟩ x

theorem p3eh_centered_transport (c t : TreeZ) (n : TreeN) (x : H) :
    p3selTransport t o (p3ehCenteredWindow o c n x) =
      p3ehCenteredWindow o (c + -t) n (p3selTransport t o x) := by
  unfold p3ehCenteredWindow
  rw [p3eb_increment_transport]
  change W ⟨.spine ((TreeZ.ofN n + c) + -t),TreeN.zero⟩
    ⟨.spine ((-TreeZ.ofN n + c) + -t),n⟩ _ = _
  rw [CSR.add_assoc,CSR.add_assoc]

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3eh_window_absorption
#print axioms LocalStar.Rootless.p3eh_diagonal_absorption
#print axioms LocalStar.Rootless.p3ehCenteredWindow
#print axioms LocalStar.Rootless.p3eh_centered_transport
