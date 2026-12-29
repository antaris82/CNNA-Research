import Phase3_0265.PreludeFunding
import Phase3_0264.ClockGeometry

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent (mode)
open CNNA.SixArm (Site)
open CNNA.ClosedReturn

namespace CNNA.Radiative.DonorReload.ClockCoupling

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "E" => omegaHaarCompletion_energy
local notation "D" => omegaHaarCompletion_difference
local notation "num" => (TreeR.natR : TreeN → F)

variable (p : N) (c : Site) (b : TreeN)
local notation "L" => mode p c.g.first c.l
local notation "W" => ffLateralIn p c.g.second
local notation "gR" => ffDRPSiblingSideSite c.g.first.node
local notation "R" => ffLateralOut p gR
local notation "J" => ffLateralIn p gR
local notation "Y" => ffLateralOut p c.g.second
local notation "U" => run p c b
local notation "G" => Radiative.step p c b
local notation "H" => next p c b
local notation "Q" => SiblingCapture.recordCut c
local notation "I" => fresh p c.toPorts
local notation "X₀" => start p c b

set_option maxHeartbeats 400000
set_option maxRecDepth 4096

def source (x : V p) (d : TreeN) : F := B p (W d) x
def receive (x : V p) (d : TreeN) : F := slot p c.toPorts (U x (s d))
def register (x : V p) (d j : TreeN) : F :=
    B p (R (s j)) (P p Q (U x (s (s d)+j)))

theorem run_append (x : V p) (m n : TreeN) : U x (m+n) = U (U x m) n := by
    induction n with
    | nil =>
        change U x (m+o) = U (U x m) o
        rw [TreeN.add_zero,run_zero]
    | cons h n ih =>
        cases h
        change U x (m+s n) = U (U x m) (s n)
        rw [TreeN.add_succ,run_succ,ih,run_succ]

theorem receive_source (x : V p) (d : TreeN) : receive p c b x d = source p c x d :=
    run_arrival p c b x (s d)

theorem register_contact (x : V p) (d j : TreeN) :
    register p c b x d j = I (G (U x (s d))) :=
    permanent p c b x (s d) j

theorem same_preparation (x : V p) (d j : TreeN) :
    B p (W d) x = slot p c.toPorts (U x (s d)) ∧
    B p (R (s j)) (P p Q (U x (s (s d)+j))) = I (G (U x (s d))) ∧
    E p (U x (s (s d)+j)) = E p x :=
    ⟨(receive_source p c b x d).symm,register_contact p c b x d j,
        run_energy p c b x (s (s d)+j)⟩

theorem native_age (d j : TreeN) :
    num (s (s d)+j) + -num j = num (s d)+𝟙 := by
    rw [natR_add,add_assoc,add_neg_cancel,add_zero,← TreeN.add_one (s d),natR_add,natR_one]

theorem corrected_rank_unique (d e j k : TreeN)
    (h : num (s (s d)+j) + -num j = num (s (s e)+k) + -num k) : d = e := by
    rw [native_age,native_age] at h
    exact TreeN.succ_injective (TreeR.natR_injective (CRing.add_right_cancel h))

theorem two_funded_tags (j : TreeN) :
    receive p c b X₀ o = 𝟙 ∧ receive p c b X₀ (s o) = -𝟙 ∧
    𝟘 < register p c b X₀ o j ∧ register p c b X₀ (s o) j < 𝟘 := by
    have hh := start_reads p c b
    dsimp only at hh
    refine ⟨(receive_source p c b _ _).trans hh.2.2.2.2.2.2.1,
        (receive_source p c b _ _).trans hh.2.2.2.2.2.2.2,?_⟩
    have he := inlet_two_records p c b j
    unfold register
    rw [show s (s o)+j = s o+(s o+j) by rfl,
        show s (s (s o))+j = s o+(s (s o)+j) by rfl,
        run_append p c b X₀ (s o) (s o+j),run_append p c b X₀ (s o) (s (s o)+j),run_one]
    exact he


private theorem record_left_orth (i j : TreeN) : B p (J i) (R j) = 𝟘 :=
    ff_buffer_arms_orthogonal p (gR).node (gR).arity (gR).inlet (gR).out
        (fun h => (gR).separate (congrArg Child.idx h.symm)) i j

private theorem record_inlet_unit (i : TreeN) : B p (J i) (J i) = 𝟙 :=
    (ff_buffer_arm_gram p (gR).node (gR).arity (gR).inlet).1 i

theorem next_record_inlet (x : V p) (j : TreeN) : B p (J j) (H x) = B p (J (s j)) x := by
    unfold next
    change B p (mode p gR (gR).inlet j) (swap p c (SiblingCapture.next p c b x)) = _
    rw [swap_untouched p c _ _
        ((omegaHaarCompletion_pair_comm _ _ _).trans (SiblingCapture.lane_orth p c c.l (gR).inlet (s (s (s o))) j))
        ((omegaHaarCompletion_pair_comm _ _ _).trans (SiblingCapture.lane_orth p c c.l (gR).inlet o j))]
    change B p (J j) (SiblingCapture.next p c b x) = _
    unfold SiblingCapture.next
    have h := ff_lateral_limit_pair p gR false (J (s j)) (SiblingCapture.write p c (G x))
    rw [(ff_lateral_limit_arrows p gR j).2.2.1] at h
    rw [h]
    unfold SiblingCapture.write ffOutletRankReflection
    have hy : B p (J (s j)) (Y (s o)) = 𝟘 :=
        (omegaHaarCompletion_pair_comm _ _ _).trans (SiblingCapture.lane_orth p c c.g.secondOut (gR).inlet (s o) (s j))
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_difference_right,
        hy,record_left_orth p c,neg_zero,add_zero,mul_zero,neg_zero,add_zero]
    exact SiblingCapture.radiative_lane_read p c b (gR).inlet (s j) x

theorem run_record_inlet (x : V p) (n j : TreeN) : B p (J j) (U x n) = B p (J (j+n)) x := by
    induction n generalizing j with
    | nil =>
        change B p (J j) (U x o) = B p (J (j+o)) x
        rw [run_zero,TreeN.add_zero]
    | cons h n ih =>
        cases h
        change B p (J j) (U x (s n)) = B p (J (j+s n)) x
        rw [run_succ,next_record_inlet,ih,TreeN.succ_add,TreeN.add_succ]

theorem start_record_inlet_dark (j : TreeN) : B p (J j) X₀ = 𝟘 := by
    have hz (w : Child (r248Arity c.g.first.arity)) (i : TreeN) :
        B p (J j) (mode p c.g.first w i) = 𝟘 :=
        (omegaHaarCompletion_pair_comm _ _ _).trans (SiblingCapture.lane_orth p c w (gR).inlet i j)
    have hy : B p (J j) (Y o) = 𝟘 := hz c.g.secondOut o
    have hw (i : TreeN) : B p (J j) (W i) = 𝟘 := hz c.g.secondIn i
    rw [start_read,prepared_read,Radiative.arrived,LoadedContact.loaded]
    simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        hz,hy,hw,mul_zero,add_zero]

theorem funded_record_inlet_dark (n j : TreeN) : B p (J j) (U X₀ n) = 𝟘 := by
    rw [run_record_inlet,start_record_inlet_dark]

def recordMirror (j : TreeN) (x : V p) :=
    ffOutletRankReflection p 𝟙 (D p (R j) (J j)) x

theorem mirror_reads_inlet (j : TreeN) (x : V p) :
    B p (R j) (recordMirror p c j x) = B p (J j) x := by
    rw [recordMirror,ff_outlet_rank_adjoint,
        ff_outlet_matched_swap p 𝟙 _ _ (by rw [SiblingCapture.out_unit,one_mul])
            (record_left_orth p c j j)]

theorem funded_record_mirror_obstruction (j : TreeN) :
    let x := U X₀ (s (s o)+j)
    let y := U X₀ (s (s (s o))+j)
    B p (R (s j)) (recordMirror p c (s j) x) = 𝟘 ∧
    B p (R (s j)) (recordMirror p c (s j) y) = 𝟘 ∧
    recordMirror p c (s j) x ≠ x ∧ recordMirror p c (s j) y ≠ y := by
    dsimp only
    have ha := two_funded_tags p c b j
    unfold register at ha
    rw [← omegaHaarCompletion_reminimize_selfAdjoint,SiblingCapture.regional_mode,
        ← omegaHaarCompletion_reminimize_selfAdjoint,SiblingCapture.regional_mode] at ha
    have h1 : B p (R (s j)) (recordMirror p c (s j) (U X₀ (s (s o)+j))) = 𝟘 := by
        rw [mirror_reads_inlet,funded_record_inlet_dark]
    have h2 : B p (R (s j)) (recordMirror p c (s j) (U X₀ (s (s (s o))+j))) = 𝟘 := by
        rw [mirror_reads_inlet,funded_record_inlet_dark]
    refine ⟨h1,h2,?_,?_⟩
    · intro he
      rw [he] at h1
      rw [h1] at ha
      exact TreeR.lt_irrefl _ ha.2.2.1
    · intro he
      rw [he] at h2
      rw [h2] at ha
      exact TreeR.lt_irrefl _ ha.2.2.2

end CNNA.Radiative.DonorReload.ClockCoupling
