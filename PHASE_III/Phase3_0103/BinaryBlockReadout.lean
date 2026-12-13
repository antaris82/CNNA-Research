import Phase3_0102.FixedArityDynamics
import Phase3_0100.RankBlockSpan
import RESEARCH_R249_GENERAL_BLOCKS.R249C_PathProjectors

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion o
local notation "W" => R248Word TreeN.zero
local notation "P" => omegaHaarCompletion_reminimize o
local notation "B" => omegaHaarCompletion_pair o
local notation "S" => omegaHaarCompletion_scale o
local notation "Z" => omegaHaarCompletion_zero o
local notation "base" => r249Base o TreeN.zero
local notation "deep" => r249Deep o TreeN.zero TreeN.zero
local notation "block" => r249Block o TreeN.zero

def p3daBinaryChild : Child (r248Arity TreeN.zero) := ⟨TreeN.zero,TreeN.zero_lt_succ _⟩

def p3daBinaryMode (w : W) : H := r249Eval o TreeN.zero w p3daBinaryChild

theorem p3da_binary_mode_unit (w : W) : B (p3daBinaryMode o w) (p3daBinaryMode o w) = 𝟙 :=
  r249_eval_unit o TreeN.zero w p3daBinaryChild

theorem p3da_binary_mode_fixed (w : W) : P base (p3daBinaryMode o w) = p3daBinaryMode o w :=
  r249_eval_fixed o TreeN.zero w p3daBinaryChild

theorem p3da_binary_mode_orth (u v : W) (h : u ≠ v) : B (p3daBinaryMode o u) (p3daBinaryMode o v) = 𝟘 :=
  r249_block_pair_distinct o TreeN.zero u v _ _ (r249_amp_balanced _ _) (r249_amp_balanced _ _) h

theorem p3da_binary_block_line (w : W) (A : TreeN → QStar)
    (hA : FinSum.sumC (r248Arity TreeN.zero) (fun c => A c.idx) = 𝟘) :
    block w A = S (TreeR.ofQ (A TreeN.zero)) (p3daBinaryMode o w) := by
  let C := r249Amplitude TreeN.zero p3daBinaryChild
  have hC := r249_amp_balanced TreeN.zero p3daBinaryChild
  have h0 : C TreeN.zero = 𝟙 := r249_amp_selected TreeN.zero p3daBinaryChild
  have hD : FinSum.sumC (r248Arity TreeN.zero) (fun c => A TreeN.zero * C c.idx) = 𝟘 := by
    rw [FinSum.sumC_mul_left,hC,mul_zero]
  refine (p3cx_block_congr o TreeN.zero w A (fun k => A TreeN.zero * C k) hA hD ?_).trans ?_
  · intro j
    have ha := r228_binary_amplitude_scale A hA
    have hc := r228_binary_amplitude_scale C hC
    have hj := congrFun ha j.idx
    have hk := congrFun hc j.idx
    change omegaFiniteSectorAmplitudeExtend TreeN.zero (fun c => A c.idx) j.idx =
      A TreeN.zero * omegaFiniteSectorAmplitudeExtend TreeN.zero omegaHaarWitnessBinaryAmplitude j.idx at hj
    change omegaFiniteSectorAmplitudeExtend TreeN.zero (fun c => C c.idx) j.idx =
      C TreeN.zero * omegaFiniteSectorAmplitudeExtend TreeN.zero omegaHaarWitnessBinaryAmplitude j.idx at hk
    rw [h0,one_mul] at hk
    unfold omegaFiniteSectorAmplitudeExtend at hj hk
    simp only [dite_eq_left j.lt] at hj hk
    change A j.idx = A TreeN.zero * (omegaHaarWitnessBinaryAmplitude j) at hj
    change C j.idx = omegaHaarWitnessBinaryAmplitude j at hk
    exact hj.trans (congrArg (fun t => A TreeN.zero * t) hk).symm
  · exact p3cx_block_scale o TreeN.zero w (A TreeN.zero) C hC

theorem p3da_binary_modes_total (U : H) (hU : P base U = U)
    (h : ∀ w : W, B U (p3daBinaryMode o w) = 𝟘) : U = Z := by
  apply r249_zero_of_block_orth o TreeN.zero U hU
  intro w A hA
  change B U (block w A) = 𝟘
  rw [p3da_binary_block_line o w A hA,omegaHaarCompletion_pair_scale_right,h w,mul_zero]

theorem p3da_equal_arity_ancestor_block_zero (b : TreeN) (s : R248Word b) (c : Child (r248Arity b))
    (w : R248Word b) (A : TreeN → QStar) (hA : FinSum.sumC (r248Arity b) (fun j => A j.idx) = 𝟘) :
    P (r249Deep o b b (appL (appL s [c]) w)) (r249Block o b w A) = Z := by
  have hh := r249C_ancestor_action_diag o b s c w A hA
  unfold omegaHaarAngle at hh
  rw [r249C_block_fixed o b w A] at hh
  rw [p3cz_same_arity_commute o (r249Base o b) (r249Deep o b b (appL (appL s [c]) w)) rfl,
    r249C_block_fixed o b w A] at hh
  exact hh

theorem p3da_binary_project_below (u w : W) : P (deep w) (p3daBinaryMode o (appL u w)) = p3daBinaryMode o (appL u w) :=
  r249_block_below_fixed o TreeN.zero TreeN.zero (TreeN.le_refl _) w u _ (r249_amp_balanced _ _)

theorem p3da_binary_project_above (s : W) (c : Child (r248Arity TreeN.zero)) (w : W) :
    P (deep (appL (appL s [c]) w)) (p3daBinaryMode o w) = Z :=
  p3da_equal_arity_ancestor_block_zero o TreeN.zero s c w _ (r249_amp_balanced _ _)

theorem p3da_binary_project_disjoint (u w : W)
    (h : ∀ v, OmegaInCone TreeN.zero (omegaSelectedWordNode TreeN.zero o u) v →
      ¬ OmegaInCone TreeN.zero (omegaSelectedWordNode TreeN.zero o w) v) :
    P (deep u) (p3daBinaryMode o w) = Z :=
  r249_block_disjoint_zero o TreeN.zero TreeN.zero u w _ (r249_amp_balanced _ _) h

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3daBinaryChild
#print axioms LocalStar.Rootless.p3daBinaryMode
#print axioms LocalStar.Rootless.p3da_binary_mode_unit
#print axioms LocalStar.Rootless.p3da_binary_mode_fixed
#print axioms LocalStar.Rootless.p3da_binary_mode_orth
#print axioms LocalStar.Rootless.p3da_binary_block_line
#print axioms LocalStar.Rootless.p3da_binary_modes_total
#print axioms LocalStar.Rootless.p3da_equal_arity_ancestor_block_zero
#print axioms LocalStar.Rootless.p3da_binary_project_below
#print axioms LocalStar.Rootless.p3da_binary_project_above
#print axioms LocalStar.Rootless.p3da_binary_project_disjoint
