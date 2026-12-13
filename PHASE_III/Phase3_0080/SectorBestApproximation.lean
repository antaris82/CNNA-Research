import Phase3_0079.SectorOverlap
import Phase3_0008.LinearSeries

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy

section
variable (p : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "E" => omegaHaarCompletion_pair p
local notation "D" => omegaHaarCompletion_difference p
local notation "S" => omegaHaarCompletion_scale p

private theorem differenceSplit (U V W : H) :
    omegaHaarCompletion_add p (D U V) (D V W) = D U W := by
  apply omegaHaarCompletion_pair_ext p
  intro Z
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right p Z U V,
    omegaHaarCompletion_pair_difference_right p Z V W,omegaHaarCompletion_pair_difference_right p Z U W]
  exact CRing.sub_add_sub _ _ _

private theorem differenceEnergySymm (U V : H) : E (D U V) (D U V) = E (D V U) (D V U) := by
  rw [omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self]
  exact p3g_sqdist_symm p U V

private def scaleMoves (a : QStar) (ms : List OmegaCoMovingMove) : List OmegaCoMovingMove :=
  mapL (fun m => {m with amount := a*m.amount}) ms

private theorem scaleMovesVector (a : QStar) (ms : List OmegaCoMovingMove) :
    p3cbMovesVector p (scaleMoves a ms) = S (TreeR.ofQ a) (p3cbMovesVector p ms) := by
  apply omegaHaarCompletion_pair_ext p
  intro Z
  unfold p3cbMovesVector scaleMoves
  rw [p3b_finite_linear_sum_pair,omegaHaarCompletion_pair_scale_right,p3b_finite_linear_sum_pair,
    SComplex.sumRL_mapL,← SComplex.sumRL_mul_left]
  apply SComplex.sumRL_congr
  intro m _
  change TreeR.ofQ (a*m.amount)*E Z (p3boMarkedNormal p m.vertex m.children) =
    TreeR.ofQ a*(TreeR.ofQ m.amount*E Z (p3boMarkedNormal p m.vertex m.children))
  rw [TreeR.ofQ_mul,mul_assoc]

theorem p3cd_sector_rational_scale (root : OmegaNode TreeN.zero) (cs : List TreeN) (Y : H) (a : QStar)
    (ha : a*a ≤ 𝟙) (hY : P3ccSectorClosure p root cs Y) :
    P3ccSectorClosure p root cs (S (TreeR.ofQ a) Y) := by
  obtain ⟨ms,hm,hl⟩ := hY
  refine ⟨fun n => scaleMoves a (ms n),?_,?_⟩
  · intro n m h
    unfold scaleMoves at h
    obtain ⟨v,hv,he⟩ := inL_mapL_inv h
    rw [he]
    exact hm n v hv
  · apply (r73_haarConverges_iff_sqDist p _ _).mpr
    intro k
    obtain ⟨N,hN⟩ := (r73_haarConverges_iff_sqDist p _ _).mp hl k
    refine ⟨N,fun n hn => ?_⟩
    rw [scaleMovesVector,p3h_sqdist_scale,← TreeR.ofQ_mul]
    have he := r73_sqDist_nonneg p Y (p3cbMovesVector p (ms n))
    have h := TreeR.mul_le_mul_of_nonneg_left he (TreeR.ofQ_le_ofQ ha)
    rw [TreeR.ofQ_one,mul_one] at h
    rw [mul_comm (TreeR.ofQ (a*a)) (r73HaarSqDist p Y (p3cbMovesVector p (ms n)))]
    exact TreeR.le_trans h (hN n hn)

variable (root : OmegaNode TreeN.zero) (b : TreeN)
local notation "j" => (TreeN.succ b)
local notation "q" => (omegaNoteArity j)
local notation "t" => (omegaNoteArity (TreeN.succ j))
local notation "r" => (inv q)
local notation "s" => (inv t)
local notation "A" => (omegaSelectedChildIndices j)
local notation "B" => (omegaSelectedChildIndices (TreeN.succ j))
local notation "L" => (p3bzRadialLimit p root b)
local notation "M" => (p3bzRadialLimit p root (TreeN.succ b))
local notation "C" => (S (-𝟙) (r163EdgeUnit p (omegaParent TreeN.zero root,omegaIncoming TreeN.zero root)))
local notation "c" => (q*s)
local notation "U" => (S (TreeR.ofQ c) L)

private theorem residualDifference (Z : H) : E (D L M) Z = E (D C M) Z + -E (D C L) Z := by
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_left,
    omegaHaarCompletion_pair_difference_left,CRing.neg_sub' (E L Z) (E C Z),add_comm (E C Z + -E M Z)]
  exact (CRing.sub_add_sub (E L Z) (E C Z) (E M Z)).symm

theorem p3cd_nested_residual_orthogonal (Y : H) (hY : P3ccSectorClosure p root B Y) : E (D L M) Y = 𝟘 := by
  have ha := p3cc_radial_residual_larger_closed p root b Y hY
  obtain ⟨ms,hm,hl⟩ := hY
  have hb := p3cb_radial_residual_closed p root (TreeN.succ b) Y ms hm hl
  rw [residualDifference p root b,ha,hb,neg_zero,add_zero]

theorem p3cd_nested_distance : E (D L M) (D L M) = TreeR.ofQ (r + -s) := by
  have h := p3cc_radial_nested_pair p root b
  have h' := (omegaHaarCompletion_pair_comm p M L).trans h
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right p L L M,
    omegaHaarCompletion_pair_difference_right p M L M,p3cb_radial_limit_energy p root b,
    p3cb_radial_limit_energy p root (TreeN.succ b),h,h',add_neg_cancel,neg_zero,add_zero,← TreeR.ofQ_neg,← TreeR.ofQ_add]

theorem p3cd_nested_best_energy (Y : H) (hY : P3ccSectorClosure p root B Y) :
    E (D L Y) (D L Y) = TreeR.ofQ (r + -s) + E (D M Y) (D M Y) := by
  have ho : E (D L M) (D M Y) = 𝟘 := by
    rw [omegaHaarCompletion_pair_difference_right,
      p3cd_nested_residual_orthogonal p root b M (p3cc_radial_in_sector p root (TreeN.succ b)),
      p3cd_nested_residual_orthogonal p root b Y hY,neg_zero,add_zero]
  have he := p3n_orthogonal_sum_energy p (D L M) (D M Y)
    ((omegaHaarCompletion_pair_comm p (D M Y) (D L M)).trans ho)
  rw [differenceSplit,p3cd_nested_distance] at he
  exact he

theorem p3cd_nested_best (Y : H) (hY : P3ccSectorClosure p root B Y) :
    E (D L M) (D L M) ≤ E (D L Y) (D L Y) := by
  rw [p3cd_nested_distance,p3cd_nested_best_energy p root b Y hY]
  have h := TreeR.add_le_add_left (TreeR.ofQ (r + -s)) (omegaHaarCompletion_pair_nonneg p (D M Y))
  rw [add_zero] at h
  exact h

theorem p3cd_nested_best_unique (Y : H) (hY : P3ccSectorClosure p root B Y)
    (h : E (D L Y) (D L Y) = E (D L M) (D L M)) : Y = M := by
  rw [p3cd_nested_best_energy p root b Y hY,p3cd_nested_distance] at h
  have hz : E (D M Y) (D M Y) = 𝟘 := CRing.add_left_cancel (h.trans (add_zero _).symm)
  exact ((omegaHaarCompletion_difference_zero_iff p M Y).mp ((omegaHaarCompletion_pair_definite p (D M Y)).mp hz)).symm

private theorem cPositive : (𝟘 : QStar) < c :=
  TOField.mul_pos (omegaNoteArity_positive j) (TOField.inv_pos (omegaNoteArity_positive (TreeN.succ j)))

private theorem cTimesR : c*r = s := by
  rw [mul_comm q s,mul_assoc,LocalStar.mul_inv_self (omegaNoteArity_ne_zero j),mul_one]

private theorem oneMinusC : 𝟙 + -c = s := by
  have ht : t = q + 𝟙 := by
    unfold omegaNoteArity
    exact add_comm _ _
  have he : c+s = 𝟙 := by
    calc
      c+s = q*s+𝟙*s := by rw [one_mul]
      _ = (q+𝟙)*s := (right_distrib _ _ _).symm
      _ = 𝟙 := by rw [← ht,LocalStar.mul_inv_self (omegaNoteArity_ne_zero (TreeN.succ j))]
  calc
    𝟙 + -c = (c+s)+ -c := congrArg (fun z : QStar => z + -c) he.symm
    _ = s := by rw [add_comm c s,add_assoc,add_neg_cancel,add_zero]

private theorem cSquareBound : c*c ≤ (𝟙 : QStar) := by
  have hc : c ≤ 𝟙 := by
    apply TOField.le_of_sub_nonneg
    rw [oneMinusC b]
    exact TOField.le_of_lt (TOField.inv_pos (omegaNoteArity_positive (TreeN.succ j)))
  have h := TOField.mul_le_mul (TOField.le_of_lt (cPositive b)) hc (TOField.le_of_lt (cPositive b)) hc
  rw [one_mul] at h
  exact h

theorem p3cd_reverse_witness_in_sector : P3ccSectorClosure p root A U :=
  p3cd_sector_rational_scale p root A L c (cSquareBound b) (p3cc_radial_in_sector p root b)

private theorem reverseLineOrthogonal : E (D M U) L = 𝟘 := by
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_comm p M L,
    p3cc_radial_nested_pair,omegaHaarCompletion_pair_scale_left,p3cb_radial_limit_energy,
    ← TreeR.ofQ_mul,cTimesR b,add_neg_cancel]

private theorem reverseGapVector : D L U = S (TreeR.ofQ s) L := by
  apply omegaHaarCompletion_pair_ext p
  intro Z
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right]
  calc
    _ = 𝟙 * E Z L + -(TreeR.ofQ c * E Z L) := by rw [one_mul]
    _ = (𝟙 + -TreeR.ofQ c) * E Z L := by rw [right_distrib,neg_mul]
    _ = _ := by rw [← TreeR.ofQ_one,← TreeR.ofQ_neg,← TreeR.ofQ_add,oneMinusC b]

theorem p3cd_reverse_gap : E (D M L) (D M L) =
    E (D M U) (D M U) + TreeR.ofQ (s*s*r) := by
  have ho : E (D M U) (D U L) = 𝟘 := by
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
      reverseLineOrthogonal p root b,mul_zero,neg_zero,add_zero]
  have he := p3n_orthogonal_sum_energy p (D M U) (D U L)
    ((omegaHaarCompletion_pair_comm p (D U L) (D M U)).trans ho)
  rw [differenceSplit,differenceEnergySymm p U L,reverseGapVector p root b,
    omegaHaarCompletion_pair_self p (S (TreeR.ofQ s) L),omegaHaarCompletion_energy_scale,
    ← omegaHaarCompletion_pair_self p L,p3cb_radial_limit_energy,
    ← TreeR.ofQ_mul,← TreeR.ofQ_mul] at he
  exact he

theorem p3cd_reverse_strict_improvement : E (D M U) (D M U) < E (D M L) (D M L) := by
  rw [p3cd_reverse_gap]
  have hs := TOField.inv_pos (omegaNoteArity_positive (TreeN.succ j))
  have hr := TOField.inv_pos (omegaNoteArity_positive j)
  have h := TreeR.ofQ_lt_ofQ (TOField.mul_pos (TOField.mul_pos hs hs) hr)
  rw [TreeR.ofQ_zero] at h
  have hh := TreeR.add_lt_add_right (E (D M U) (D M U)) h
  rw [zero_add,add_comm (TreeR.ofQ (s*s*r))] at hh
  exact hh

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3cd_sector_rational_scale
#print axioms LocalStar.Rootless.p3cd_nested_residual_orthogonal
#print axioms LocalStar.Rootless.p3cd_nested_distance
#print axioms LocalStar.Rootless.p3cd_nested_best_energy
#print axioms LocalStar.Rootless.p3cd_nested_best
#print axioms LocalStar.Rootless.p3cd_nested_best_unique
#print axioms LocalStar.Rootless.p3cd_reverse_witness_in_sector
#print axioms LocalStar.Rootless.p3cd_reverse_gap
#print axioms LocalStar.Rootless.p3cd_reverse_strict_improvement
