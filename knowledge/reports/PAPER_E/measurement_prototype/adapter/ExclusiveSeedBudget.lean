import DetectorPairTap
import ConsolidatedR85.HaarEnergyNorm
import Phase3_0196.GenesisDRPWordDistance

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex
namespace CNNA.DotExclusiveSeedBudget

local notation "F" => TreeR QStar
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "N" => OmegaNode TreeN.zero
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "D" => omegaHaarCompletion_difference
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
def sq (x : F) := x*x

theorem pair_distance (p : N) (T : H p → H p)
    (ht : ∀ x y, B p (T x) (T y)=B p x y) (x y : H p) :
    E p (D p (T x) (T y)) = E p (D p x y) := by
    rw [ff_wd_difference_energy,ff_wd_difference_energy,ht]
    simp only [← omegaHaarCompletion_pair_self,ht]

theorem two_frame_budget (p : N) (e f x : H p) (h : r170OrthonormalFrame p e f) :
    sq (B p x e)+sq (B p x f) ≤ E p x := by
    let P := r169Frame p e f (B p x e) (B p x f)
    have hP : E p P = sq (B p x e)+sq (B p x f) := by
        unfold P sq
        rw [← omegaHaarCompletion_pair_self,r169Frame_pair p e f 𝟙 𝟙 h.1 h.2.1 h.2.2,one_mul,one_mul]
    have hXP : B p x P = E p P := by
        rw [hP]
        unfold P sq
        rw [r169Frame_pair_right]
    have hn := omegaHaarCompletion_energy_nonneg p (D p x P)
    rw [ff_wd_difference_energy,hXP] at hn
    have hh := TreeR.add_le_add_right (E p P) hn
    rw [zero_add] at hh
    have he : E p x+E p P+ -(E p P+E p P)+E p P = E p x := by
        let X := PE.var o
        let Y := PE.var (s o)
        exact polyCheck_sound (lookup [E p x,E p P]) (show polyCheck
            (X+Y+ -(Y+Y)+Y) X = true from by decide +kernel)
    rw [he,hP] at hh
    exact hh

theorem abs_gap (a b x y : F) (_ha : 𝟘 ≤ a) (hab : a ≤ b)
    (hx : b ≤ absR x) (hy : absR y ≤ a) : sq (b+ -a) ≤ sq (x+ -y) := by
    have hxy : x = (x+ -y)+y := (LocalStar.sub_add_cancel' x y).symm
    have hh := absR_add_le (x+ -y) y
    rw [← hxy] at hh
    have h₁ := TreeR.le_trans hx (TreeR.le_trans hh (TreeR.add_le_add_left (absR (x+ -y)) hy))
    have h₂ := TreeR.add_le_add_right (-a) h₁
    rw [add_assoc,add_neg_cancel,add_zero] at h₂
    have h₃ := TreeR.add_le_add_right (-a) hab
    rw [add_neg_cancel] at h₃
    have h₄ : 𝟘 ≤ absR (x+ -y) := absR_nonneg _
    have hs := TreeR.le_trans (TreeR.mul_le_mul_of_nonneg_left h₃ h₂)
        (by simpa only [mul_comm (b+ -a) (absR (x+ -y))] using TreeR.mul_le_mul_of_nonneg_left h₄ h₂)
    unfold sq
    rw [← r85D_absR_square (x+ -y)]
    exact hs

theorem opposite_read_budget (p : N) (T : H p → H p)
    (ht : ∀ u v, B p (T u) (T v)=B p u v)
    (e f x y : H p) (h : r170OrthonormalFrame p e f)
    (a b : F) (ha : 𝟘 ≤ a) (hab : a ≤ b)
    (hxe : b ≤ absR (B p (T x) e)) (hxf : absR (B p (T x) f) ≤ a)
    (hye : absR (B p (T y) e) ≤ a) (hyf : b ≤ absR (B p (T y) f)) :
    sq (b+ -a)+sq (b+ -a) ≤ E p (D p x y) := by
    have h₁ := abs_gap a b _ _ ha hab hxe hye
    have h₂ := abs_gap a b _ _ ha hab hyf hxf
    unfold sq at h₂
    rw [← r85D_absR_square (B p (T y) f+ -B p (T x) f),absR_sub_comm,
        r85D_absR_square] at h₂
    have hh := two_frame_budget p e f (D p (T x) (T y)) h
    rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_left,
      pair_distance p T ht] at hh
    exact TreeR.le_trans (TreeR.add_le_add h₁ h₂) hh

theorem seed_difference (p : N) (r u : H p) :
    D p (A p r u) (D p r u) = S p (𝟙+𝟙) u := by
    apply omegaHaarCompletion_pair_ext p
    intro w
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,right_distrib,one_mul]
    let X := PE.var o
    let Y := PE.var (s o)
    exact polyCheck_sound (lookup [B p w r,B p w u]) (show polyCheck
       ((X+Y)+ -(X+ -Y)) (Y+Y) = true from by decide +kernel)

theorem symmetric_seed_budget (p : N) (T : H p → H p)
    (ht : ∀ u v, B p (T u) (T v)=B p u v)
    (e f r u : H p) (h : r170OrthonormalFrame p e f)
    (a b : F) (ha : 𝟘 ≤ a) (hab : a ≤ b)
    (hxe : b ≤ absR (B p (T (A p r u)) e)) (hxf : absR (B p (T (A p r u)) f) ≤ a)
    (hye : absR (B p (T (D p r u)) e) ≤ a) (hyf : b ≤ absR (B p (T (D p r u)) f)) :
    sq (b+ -a)+sq (b+ -a) ≤ ((𝟙+𝟙)*(𝟙+𝟙))*E p u := by
    have hB := opposite_read_budget p T ht e f (A p r u) (D p r u) h a b ha hab hxe hxf hye hyf
    rw [seed_difference,omegaHaarCompletion_energy_scale] at hB
    exact hB

end CNNA.DotExclusiveSeedBudget

namespace CNNA.DotExclusiveSeedBudget
open CNNA.PaperEFront CNNA.SixArm CNNA.DotDetectorPairTap
local notation "F" => TreeR QStar
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "N" => OmegaNode TreeN.zero
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "D" => omegaHaarCompletion_difference
local notation "A" => omegaHaarCompletion_add

theorem two_record_frame (p : N) (c : Site) (i j : TreeN) :
    r170OrthonormalFrame p (ffLateralOut p c.g.first i) (ffLateralOut p c.g.second j) :=
  ⟨(ff_buffer_arm_gram p c.g.first.node c.g.first.arity c.g.first.out).1 i,
   (ff_buffer_arm_gram p c.g.first.node c.g.first.arity c.g.secondOut).1 j,
   ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.g.secondOut c.g.first.out
     (fun e => c.g.outOut (congrArg Child.idx e.symm)) j i⟩

theorem cycle_pair (p : N) (T : H p → H p)
    (ht : ∀ x y, B p (T x) (T y)=B p x y) (n : TreeN) (x y : H p) :
    B p (travel T x n) (travel T y n) = B p x y := by
    induction n with
    | nil => rfl
    | cons d n ih =>
      rw [travel,travel,ht,ih]

theorem actual_record_seed_budget {p : N} {c : Site} {z v : r173RotationCoord} {T R : H p → H p}
    (h : Native p c z v T R) (hz : r173RotationUnit z) (hv : r173RotationUnit v)
    (j k : TreeZ) (n i l : TreeN) (r u : H p) (a b : F) (ha : 𝟘 ≤ a) (hab : a ≤ b) :
    let W := recordStep p c T j k
    let x := travel W (A p r u) n
    let y := travel W (D p r u) n
    let e := ffLateralOut p c.g.first i
    let f := ffLateralOut p c.g.second l
    b ≤ absR (B p x e) → absR (B p x f) ≤ a →
      absR (B p y e) ≤ a → b ≤ absR (B p y f) →
      sq (b+ -a) ≤ (𝟙+𝟙)*E p u := by
    dsimp only
    intro hxe hxf hye hyf
    have hp := cycle_pair p (recordStep p c T j k) (recordStep_pair p c T j k (native_pair h hz hv)) n
    have hc := symmetric_seed_budget p (fun x => travel (recordStep p c T j k) x n)
        hp _ _ r u (two_record_frame p c i l) a b ha hab hxe hxf hye hyf
    have he : (𝟙+𝟙)*sq (b+ -a) = sq (b+ -a)+sq (b+ -a) := by
      rw [right_distrib,one_mul]
    rw [← he, mul_assoc] at hc
    apply TreeR.le_of_not_lt
    intro hn
    have h₀ : (𝟘 : F) < 𝟙+𝟙 := by
      have hh := TreeR.add_le_add_right (𝟙 : F) (TreeR.le_of_lt TreeR.zero_lt_one)
      rw [zero_add] at hh
      exact TreeR.lt_of_lt_of_le TreeR.zero_lt_one hh
    exact TreeR.not_lt_of_le hc (TreeR.mul_lt_mul_of_pos_left h₀ hn)

end CNNA.DotExclusiveSeedBudget
