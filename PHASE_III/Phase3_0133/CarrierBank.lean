import Phase3_0104.BinaryAtoms
import RESEARCH_R252_GENERAL_COMPLEX_SUPPORT.R252_RebaseSupport
import Phase3_0118.RegionalAccess

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "Z" => omegaHaarCompletion_zero
local notation "J" => omegaHaarCompletion_rebase
local notation "m" => (fun t => r249Base t TreeN.one)
local notation "path" => (fun n : TreeN => Word.rep p3daBinaryChild n)

def p3dotCaptureBank (g t : OmegaNode TreeN.zero) (n : TreeN) : H g :=
  J t g (p3daBinaryMode t (path n))

theorem p3dot_capture_bank_unit (g t : OmegaNode TreeN.zero) (n : TreeN) :
    E g (p3dotCaptureBank g t n) = 𝟙 := by
  unfold p3dotCaptureBank
  rw [omegaHaarCompletion_energy_rebase, ← omegaHaarCompletion_pair_self, p3da_binary_mode_unit]

theorem p3dot_capture_bank_orth (g t : OmegaNode TreeN.zero) (n k : TreeN) (h : n ≠ k) :
    B g (p3dotCaptureBank g t n) (p3dotCaptureBank g t k) = 𝟘 := by
  unfold p3dotCaptureBank
  rw [r252_rebase_pair]
  apply p3da_binary_mode_orth
  intro he
  have hh := congrArg Word.depth he
  rw [Word.depth_rep, Word.depth_rep] at hh
  exact h hh

theorem p3dot_capture_bank_fixed (g t : OmegaNode TreeN.zero) (n : TreeN) :
    P g (m t) (p3dotCaptureBank g t n) = p3dotCaptureBank g t n := by
  unfold p3dotCaptureBank
  rw [← omegaHaarCompletion_reminimize_rebase]
  apply congrArg (J t g)
  have he : OmegaHaarAnchorLE (r249Base t TreeN.zero) (m t) :=
    ⟨TreeN.zero_le _, OmegaSelectedWordReach.origin⟩
  have hp := omegaHaarCompletion_reminimize_nested_up t (r249Base t TreeN.zero) (m t) he
    (p3daBinaryMode t (path n))
  rw [p3da_binary_mode_fixed] at hp
  exact hp

theorem p3dot_capture_bank_exterior (g t s : OmegaNode TreeN.zero)
    (h : R251EdgeDisjoint (m t) (m s)) (n : TreeN) :
    P g (m t) (p3dotCaptureBank g s n) = Z g := by
  calc
    _ = P g (m t) (P g (m s) (p3dotCaptureBank g s n)) :=
      congrArg (P g (m t)) (p3dot_capture_bank_fixed g s n).symm
    _ = _ := omegaHaarCompletion_reminimize_disjoint_zero g _ _ _ h

theorem p3dot_capture_bank_cross (g t s : OmegaNode TreeN.zero)
    (h : R251EdgeDisjoint (m t) (m s)) (n k : TreeN) :
    B g (p3dotCaptureBank g t n) (p3dotCaptureBank g s k) = 𝟘 := by
  calc
    _ = B g (P g (m t) (p3dotCaptureBank g t n)) (p3dotCaptureBank g s k) :=
      congrArg (fun x => B g x (p3dotCaptureBank g s k)) (p3dot_capture_bank_fixed g t n).symm
    _ = B g (p3dotCaptureBank g t n) (P g (m t) (p3dotCaptureBank g s k)) :=
      omegaHaarCompletion_reminimize_selfAdjoint g _ _ _
    _ = _ := by rw [p3dot_capture_bank_exterior g t s h, omegaHaarCompletion_pair_zero_right]

theorem p3dot_capture_sibling_macros (r : OmegaNode TreeN.zero)
    (i j : Child (r248Arity TreeN.two)) (hij : i ≠ j) :
    R251EdgeDisjoint
      (m ((r249Deep r TreeN.two TreeN.one [i]).root))
      (m ((r249Deep r TreeN.two TreeN.one [j]).root)) := by
  let a := (r249Deep r TreeN.two TreeN.one [i]).root
  let b := (r249Deep r TreeN.two TreeN.one [j]).root
  intro edge
  letI := omegaConeDecidable a edge.1
  by_cases ha : OmegaInCone TreeN.zero a edge.1
  · right
    intro n hn
    exact r249C_sibling_disjoint r TreeN.two i j [] hij edge.1 ha
      (r227_cut_parent_in_cone _ _ _ edge hn)
  · exact Or.inl (fun n hn => ha (r227_cut_parent_in_cone _ _ _ edge hn))

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3dotCaptureBank
#print axioms LocalStar.Rootless.p3dot_capture_bank_unit
#print axioms LocalStar.Rootless.p3dot_capture_bank_orth
#print axioms LocalStar.Rootless.p3dot_capture_bank_fixed
#print axioms LocalStar.Rootless.p3dot_capture_bank_exterior
#print axioms LocalStar.Rootless.p3dot_capture_bank_cross

#print axioms LocalStar.Rootless.p3dot_capture_sibling_macros
