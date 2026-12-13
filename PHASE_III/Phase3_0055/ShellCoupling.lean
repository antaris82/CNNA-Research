import Phase3_0055.ProjectorBlocks

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o t : OmegaNode TreeN.zero) (c : TreeN)
local notation "H" => R174Vector o
local notation "E" => omegaHaarCompletion_pair o
local notation "e" => (omegaParent TreeN.zero t,omegaIncoming TreeN.zero t)
local notation "f" => (t,c)
local notation "F" => r164MarkedShellEdges t [c]
local notation "s" => r164MarkedShellSign t
local notation "a" => r164MarkedShellReciprocal [c]
local notation "A" => r165ShellMode o t c [c]

theorem p3be_singleton_shell_energy : E A A = 𝟙 + -a := by
  have hc : NodupL ([c] : List TreeN) := by exact ⟨fun h => h,True.intro⟩
  unfold r165ShellMode
  rw [r164MarkedShellProjector_selfAdjoint,r164MarkedShellProjector_idem o t [c] hc,omegaHaarCompletion_pair_comm]
  change r164EdgeCoord o (r164ShellProjection o F s a (r163EdgeUnit o f)) f = _
  rw [r164ShellProjection_unitCoord o F (r164MarkedShell_nodup t [c] hc) s a f (Or.inr (Or.inl rfl)),r164MarkedShellSign_sq,mul_one]

theorem p3be_singleton_shell_pair (X : H) (hz : r164EdgeCoord o X e = 𝟘) :
    E X A = (𝟙 + -a) * r164EdgeCoord o X f := by
  have hc : NodupL ([c] : List TreeN) := by exact ⟨fun h => h,True.intro⟩
  have hs : s f = 𝟙 := by
    unfold r164MarkedShellSign
    rw [ite_eq_right (show f ≠ e from fun h => omega_parent_ne_self TreeN.zero t (congrArg Prod.fst h).symm)]
  have hn : E X (r164ShellNormal o F s) = r164EdgeCoord o X f := by
    unfold r164ShellNormal
    rw [r164EdgeSum_pair_right]
    change s e * r164EdgeCoord o X e + (s f * r164EdgeCoord o X f + 𝟘) = _
    rw [hz,mul_zero,hs,one_mul,add_zero,zero_add]
  unfold r165ShellMode
  rw [← r164MarkedShellProjector_selfAdjoint]
  change r164EdgeCoord o (r164ShellProjection o F s a X) f = _
  rw [r164ShellProjection_coord_in o F (r164MarkedShell_nodup t [c] hc) s a X f (Or.inr (Or.inl rfl)),hn,hs,mul_one,right_distrib,one_mul,neg_mul]

end

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "H" => R174Vector o
local notation "E" => omegaHaarCompletion_pair o
local notation "U" => p3fUnitIncrement o b (x::ρ)
local notation "t" => OmegaHaarAnchorIndex.root (r249Deep o b b (x::ρ))
local notation "P" => p3bdProjector o b x ρ

theorem p3be_unit_shell_pair (n c : TreeN) :
    E (U n) (r165ShellMode o t c [c]) = (𝟙 + -r164MarkedShellReciprocal [c]) * r164EdgeCoord o (U n) (t,c) := by
  apply p3be_singleton_shell_pair
  apply p3ax_unit_edge_omitted o b x ρ n
  · exact r185OmitRegion_incoming (r249Deep o b (b+n) (x::ρ))
  · exact r185OmitRegion_incoming (r249Deep o b (b+TreeN.succ n) (x::ρ))

theorem p3be_shell_parseval (c : TreeN) :
    TreeR.ConvergesTo (fun n => p3gSquareSum (fun i => (𝟙 + -r164MarkedShellReciprocal [c]) * r164EdgeCoord o (U i) (t,c)) (p3gTwice n))
      (E (P (r165ShellMode o t c [c])) (P (r165ShellMode o t c [c]))) := by
  have he : (fun i => (𝟙 + -r164MarkedShellReciprocal [c]) * r164EdgeCoord o (U i) (t,c)) =
      (fun i => E (U i) (r165ShellMode o t c [c])) := funext (fun i => (p3be_unit_shell_pair o b x ρ i c).symm)
  rw [he]
  exact p3be_global_parseval o b x ρ _

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3be_singleton_shell_energy
#print axioms LocalStar.Rootless.p3be_singleton_shell_pair
#print axioms LocalStar.Rootless.p3be_unit_shell_pair
#print axioms LocalStar.Rootless.p3be_shell_parseval
