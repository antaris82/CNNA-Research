import FrontAttenuation
import Phase3_0185.GenesisDRPMetastability

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless Energy
open CNNA.PaperFO6Concurrent CNNA.SixArm CNNA.TreeCellCoordinates CNNA.OmegaCellTreeN
open CNNA.PaperFNativeSampling CNNA.PaperEFront
namespace CNNA.DotFrontTrigger

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "U" => r173RotationOne
local notation "W" => r173RotationNorm
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "N" => OmegaNode TreeN.zero
local notation "s" => TreeN.succ
local notation "Zₙ" => TreeZ.ofN
local notation "E" => omegaHaarCompletion_energy
local notation "A" => omegaHaarCompletion_add
local notation "P" => omegaHaarCompletion_reminimize
local notation "Z" => omegaHaarCompletion_zero

theorem atom_energy (p : N) (c : Site) (j : TreeZ) (q : C) :
    E p (atom p c j q) = W q := by
    rw [← omegaHaarCompletion_pair_self,atom,
        r169Frame_pair p _ _ 𝟙 𝟙 (right_self p c j) (left_self p c j) (lr p c j j),
        one_mul,one_mul]
    rfl

def incident (p : N) (c : Site) (T : H p → H p) (j : TreeZ) (i : Bool) (n : TreeN) : H p :=
    let d := if i then Zₙ (s n) else -Zₙ (s n)
    atom p c (j+d) (pulse p c T j U (s n) d)

theorem dark_first_front_bound {p : N} {c : Site} {T R : H p → H p} {b : TreeN}
    (h : Native p c (coin b) (coin b) T R) (j : TreeZ)
    (a : Bool → OmegaHaarAnchorIndex) (det : Bool → H p → H p) (r : Bool → H p)
    (ha : ∀ i x y, det i (A p x y) = A p (det i x) (det i y))
    (he : ∀ i x, E p (det i x) ≤ E p x)
    (hd : ∀ i, P p (a i) (det i (r i)) = Z p) (q : F) (hq : 𝟘 < q) :
    ∃ m, ∀ n, TreeN.PathLE m n → ∀ i,
      ffDRPCutEnergy p (a i) (det i) (A p (r i) (incident p c T j i n)) < q := by
    obtain ⟨m,hm⟩ := both_below h j q q hq hq
    refine ⟨m,fun n hn i => ?_⟩
    have hb := (ff_drp_dark_ready_no_release p (a i) (det i) (ha i) (he i)
        (r i) (incident p c T j i n) (hd i)).2
    apply TreeR.lt_of_le_of_lt hb
    cases i
    · unfold incident
      rw [ite_eq_right Bool.false_ne_true,atom_energy]
      exact (hm n hn).2
    · unfold incident
      rw [ite_eq_left rfl,atom_energy]
      exact (hm n hn).1

theorem bounded_first_front_trigger {p : N} {c : Site} {T R : H p → H p} {b : TreeN}
    (h : Native p c (coin b) (coin b) T R) (j : TreeZ)
    (a : Bool → OmegaHaarAnchorIndex) (det : Bool → H p → H p) (r : Bool → H p)
    (ha : ∀ i x y, det i (A p x y) = A p (det i x) (det i y))
    (he : ∀ i x, E p (det i x) ≤ E p x)
    (q M delta : F) (hq : 𝟘 ≤ q) (hM : 𝟘 ≤ M) (hd : 𝟘 < delta)
    (hsmall : delta*((M+M)+(M+M)) < q*q) (hr : ∀ i, E p (r i) ≤ M) :
    ∃ m, ∀ n, TreeN.PathLE m n → ∀ i,
      E p (A p (r i) (incident p c T j i n)) ≤ M →
      ¬ q ≤ ffDRPTriggerDelta p (a i) (det i) (r i) (incident p c T j i n) := by
    obtain ⟨m,hm⟩ := both_below h j delta delta hd hd
    refine ⟨m,fun n hn i hru hg => ?_⟩
    have hl : E p (incident p c T j i n) ≤ delta := by
      apply TreeR.le_of_lt
      cases i
      · unfold incident
        rw [ite_eq_right Bool.false_ne_true,atom_energy]
        exact (hm n hn).2
      · unfold incident
        rw [ite_eq_left rfl,atom_energy]
        exact (hm n hn).1
    have hc : 𝟘 ≤ (M+M)+(M+M) := c109_add_nonneg (c109_add_nonneg hM hM) (c109_add_nonneg hM hM)
    have hh := TreeR.mul_le_mul_of_nonneg_left hc hl
    rw [mul_comm _ (E p (incident p c T j i n)),mul_comm _ delta] at hh
    have hg' := ff_drp_release_requires_finite_trigger p (a i) (det i) (ha i) (he i)
      (r i) (incident p c T j i n) q M hq hg (hr i) hru
    exact TreeR.not_lt_of_le (TreeR.le_trans hg' hh) hsmall

end CNNA.DotFrontTrigger
