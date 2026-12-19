import SectorProjectedBoundary
import TriangularDescendantSummation
import Rootless_Global.G563HaarSectorReflection

open CSR CRing TField TOField TreeR ListOps LocalStar.PolyId
namespace LocalStar.Rootless.SectorRationalShellBinding
open SectorBoundaryCurrent SectorProjectedBoundary RationalRecurrenceSummation TriangularDescendantSummation

local notation "F" => TreeR QStar
local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "s" => TreeN.succ
local notation "z" => TreeN.zero
local notation "S" => SComplex.sumRL
local notation "I" => omegaRealIncomingDrop
local notation "W" => omegaSectorCylinderWeight

def shellDensity (q : TreeN) (root : N) (U : N → F) (n : TreeN) : F :=
  ofQ (W q (s n))*incomingShell q root U (s n)

theorem shell_density_square_bound (q n : TreeN) (hq : (𝟘 : QStar) < natCast q) (root : N) (U : N → F) :
    shellDensity q root U n * shellDensity q root U n ≤
      ofQ (W q (s n)) * omegaRealEnergyOn U (omegaSectorLevelEdges z root q n) := by
  let f := fun w : Word (Child q) => I U (omegaSelectedWordNode z root w)
  have he : S (omegaSectorWords q (s n)) (fun w => f w * f w) =
      omegaRealEnergyOn U (omegaSectorLevelEdges z root q n) := by
    rw [omegaRealSectorWords_succ_sum]
    unfold omegaRealEnergyOn omegaSectorLevelEdges
    rw [SComplex.sumRL_bindL]
    apply SComplex.sumRL_congr
    intro w _
    rw [omegaRealSum_map]
    apply SComplex.sumRL_congr
    intro c _
    change I U (omegaStep z (omegaSelectedWordNode z root w) c.idx) *
      I U (omegaStep z (omegaSelectedWordNode z root w) c.idx) =
      omegaRealEdgeCost U (omegaSelectedWordNode z root w,c.idx)
    rw [omegaRealIncomingDrop_step]
    rfl
  have hh := omegaRealCylinderMean_square_le q (s n) hq f
  unfold omegaRealCylinderPair at hh
  rw [he] at hh
  exact hh

theorem finite_energy_shell_decay (b : TreeN) (root : N) (U : N → F)
    (M : F) (hM : ∀ n, omegaRealEnergyOn U (omegaSectorLevelEdges z root (s (s b)) n) ≤ M) :
    TreeR.ConvergesTo (shellDensity (s (s b)) root U) 𝟘 := by
  let q := s (s b)
  have hq : (𝟘 : QStar) < natCast q := natCast_pos (TreeN.zero_lt_succ _)
  obtain ⟨B,hB⟩ := TreeR.archimedean M
  intro k
  obtain ⟨j,hj⟩ := omegaRational_scaled_eps (natCast B) (natCast_nonneg (K := QStar) B) (k+k)
  refine ⟨j,fun n hn => ?_⟩
  apply omegaReal_square_close_zero
  have hw : W q (s n) ≤ eps (K := QStar) j := by
    unfold q
    rw [omegaSectorCylinderWeight_decay]
    exact TOField.le_trans (omegaNoteBranching_decay_le_eps b (s n)) (eps_le_eps (TreeN.le_trans hn (TreeN.le_succ n)))
  have hb := TreeR.le_trans (hM n) (TreeR.le_of_lt hB)
  have hh := TreeR.le_trans (shell_density_square_bound q n hq root U)
    (TreeR.mul_le_mul_of_nonneg_left (ofQ_le_ofQ (omegaSectorCylinderWeight_nonneg q hq _)) hb)
  have hwt := TreeR.mul_le_mul_of_nonneg_left (ofQ_le_ofQ (natCast_nonneg (K := QStar) B)) (ofQ_le_ofQ hw)
  rw [mul_comm (ofQ (natCast (K := QStar) B)) (ofQ (W q (s n)))] at hwt
  have ht := TreeR.le_trans hh hwt
  rw [← ofQ_mul] at ht
  exact TreeR.le_trans ht (ofQ_le_ofQ hj)

private theorem telescoping_add {K : Type} [CRing K] (x y d a : K) :
    x + -y = d → x = a → y = a + -d := by
  intro hd he
  rw [← he,← hd,neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add]

theorem exact_mean_from_shell (q : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (root : N) (U : N → F) (f : TreeN → QStar)
    (hs : ∀ n, shellDensity q root U n = ofQ (f n)) (n : TreeN) :
    cylinderMean q root U n = U root + -ofQ (partialSum f n) := by
  induction n with
  | nil =>
      change cylinderMean q root U z = U root + -ofQ (𝟘 : QStar)
      rw [mean_zero,ofQ_zero,neg_zero,add_zero]
  | cons c n ih =>
      cases c
      change cylinderMean q root U (s n) = U root + -ofQ (partialSum f n + f n)
      have hd : cylinderMean q root U n + -cylinderMean q root U (s n) = ofQ (f n) := by
        rw [adjacent_mean_difference q n hq root U]
        exact hs n
      have hh := telescoping_add _ _ _ _ hd ih
      rw [ofQ_add,neg_add,← add_assoc] 
      exact hh

structure ShellName (p : N) (a : OmegaHaarAnchorIndex) (x : H p) (w : Word (Child (width a))) where
  start : QStar
  lanes : List Lane
  weights : Lane → QStar
  triangular : IsTriangular lanes
  gains : ∀ l, InL l lanes → (𝟙 + -l.gain : QStar) ≠ 𝟘
  value : inputPotential p a x (node a w) = ofQ start
  shell : ∀ n, shellDensity (width a) (node a w) (inputPotential p a x) n = ofQ (linearRead lanes weights n)

def ShellName.meanValue {p : N} {a : OmegaHaarAnchorIndex} {x : H p} {w : Word (Child (width a))}
    (t : ShellName p a x w) : QStar :=
  t.start + -rationalSum (t.lanes.map Lane.gain) (linearRead t.lanes t.weights)

theorem ShellName.inputMean_exact {p : N} {a : OmegaHaarAnchorIndex} {x : H p} {w : Word (Child (width a))}
    (t : ShellName p a x w) : TreeR.ConvergesTo (inputMean p a x w) (ofQ t.meanValue) := by
  let U := inputPotential p a x
  let r := node a w
  let q := width a
  let f := linearRead t.lanes t.weights
  have hq : (𝟘 : QStar) < natCast q := natCast_pos (TreeN.zero_lt_succ _)
  have hM (n : TreeN) : omegaRealEnergyOn U (omegaSectorLevelEdges z r q n) ≤ omegaHaarCompletion_energy p x := by
    unfold U inputPotential
    rw [omegaPinnedRealRebase_energyOn]
    exact (omegaHaarCompletion_energy_exact p x).1 _ ⟨_,omegaSectorLevelEdges_nodup _ _ _ _,rfl⟩
  have hz : TreeR.ConvergesTo (shellDensity q r U) 𝟘 :=
    finite_energy_shell_decay a.b r U _ hM
  have hfun : shellDensity q r U = fun n => ofQ (f n) := funext t.shell
  rw [hfun] at hz
  have hsum := triangular_series_converges t.lanes t.triangular t.gains t.weights hz
  have hn := TreeR.converges_add (omegaRealConverges_constant (ofQ t.start)) (TreeR.converges_neg hsum)
  have he : inputMean p a x w = fun n => ofQ t.start + -ofQ (partialSum f n) := by
    funext n
    change cylinderMean q r U n = _
    rw [exact_mean_from_shell q hq r U f t.shell n]
    change inputPotential p a x (node a w) + -ofQ (partialSum f n) = _
    rw [t.value]
  rw [he,ShellName.meanValue,ofQ_add,ofQ_neg]
  exact hn

theorem actual_edge_from_named_shells (p : N) (a : OmegaHaarAnchorIndex) (x : H p)
    (names : ∀ w, ShellName p a x w) (w : Word (Child (width a))) (c : Child (width a)) :
    r164EdgeCoord p (omegaHaarCompletion_reminimize p a x) (node a w,c.idx) =
      ofQ (rationalIncoming a (fun u => (names u).meanValue) (c::w)) :=
  actual_rational_edge p a x _ (fun u => (names u).inputMean_exact) w c

theorem actual_reflection_edge_from_named_shells (p : N) (a : OmegaHaarAnchorIndex) (x : H p)
    (names : ∀ w, ShellName p a x w) (w : Word (Child (width a))) (c : Child (width a))
    (r : QStar) (hr : r164EdgeCoord p x (node a w,c.idx) = ofQ r) :
    r164EdgeCoord p (omegaHaarCompletion_reflection p a x) (node a w,c.idx) =
      ofQ ((𝟙 + 𝟙)*rationalIncoming a (fun u => (names u).meanValue) (c::w) + -r) := by
  have hh := actual_edge_from_named_shells p a x names w c
  unfold r164EdgeCoord at hh hr ⊢
  rw [omegaHaarCompletion_reflection,omegaHaarCompletion_pair_difference_left,
    omegaHaarCompletion_pair_scale_left,hh,hr,ofQ_add,ofQ_mul,ofQ_neg]
  rfl

end LocalStar.Rootless.SectorRationalShellBinding
