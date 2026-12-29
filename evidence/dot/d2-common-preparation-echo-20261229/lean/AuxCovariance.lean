import AuxGeometry

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent (mode)
open CNNA.SixArm (Site)
open CNNA.ClosedReturn
open CNNA.ContactTreeN (turn turn_unit)

namespace CNNA.Radiative.DonorReload.AuxEcho

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "E" => omegaHaarCompletion_energy
local notation "D" => omegaHaarCompletion_difference
local notation "A" => omegaHaarCompletion_add
local notation "Z" => omegaHaarCompletion_zero
local notation "LE" => TreeN.PathLE

variable (p : N) (c : Site) (b : TreeN)
local notation "g" => c.g.first
local notation "hsite" => c.g.second
local notation "gR" => ffDRPSiblingSideSite c.g.first.node
local notation "v" => c.g.first.node
local notation "L" => mode p g c.l
local notation "W" => ffLateralIn p hsite
local notation "Y" => ffLateralOut p hsite
local notation "R" => ffLateralOut p gR
local notation "J" => ffLateralIn p gR
local notation "U" => run p c b
local notation "G" => Radiative.step p c b
local notation "H" => next p c b
local notation "Q" => SiblingCapture.recordCut c
local notation "X₀" => start p c b

set_option maxHeartbeats 120000
set_option maxRecDepth 4096

local notation "gE" => auxSite c
local notation "X" => ffLateralOut p gE
local notation "T" => ffLateralIn p gE
local notation "M" => mode p gE

private theorem source_fixed (w : Child (r248Arity (gE).arity)) (j : TreeN) (d : Bool) :
    ffLateralLimit p g d (M w j) = M w j := by
    apply ff_lateral_limit_off_bank
    intro i
    exact ⟨source_orth p c (g).out w i j,source_orth p c (g).inlet w i j⟩

private theorem second_fixed (w : Child (r248Arity (gE).arity)) (j : TreeN) (d : Bool) :
    ffLateralLimit p hsite d (M w j) = M w j := by
    apply ff_lateral_limit_off_bank
    intro i
    exact ⟨source_orth p c c.g.secondOut w i j,source_orth p c c.g.secondIn w i j⟩

private theorem record_fixed (w : Child (r248Arity (gE).arity)) (j : TreeN) :
    ffLateralLimit p gR false (M w j) = M w j := by
    apply ff_lateral_limit_off_bank
    intro i
    exact ⟨record_orth p c (gR).out w i j,record_orth p c (gR).inlet w i j⟩

private theorem round_fixed (w : Child (r248Arity (gE).arity)) (j : TreeN) :
    round p c.toPorts b (M w j) = M w j := by
    unfold round CNNA.PaperFO6Concurrent.run
    rw [source_fixed]
    have hb : B p (cl104U p g c.k) (M w j) = 𝟘 := source_orth p c c.k w o j
    have ho : B p (ffLateralOut p g o) (M w j) = 𝟘 := source_orth p c (g).out w o j
    have ht : B p (ffLateralOut p hsite o) (M w j) = 𝟘 := source_orth p c c.g.secondOut w o j
    have ha : B p (cl104U p hsite c.k) (M w j) = 𝟘 := source_orth p c c.k w o j
    change ewBridgeOutletStep p hsite c.k b (ewBridgeOutletStep p g c.k b (M w j)) = _
    unfold ewBridgeOutletStep
    rw [cl104_rot_spectator p g c.k b _ hb ho,source_fixed,
        cl104_rot_spectator p hsite c.k b _ ha ht,second_fixed]

private theorem rotate_extra (a k x z : V p) (q : r173RotationCoord)
    (ha : B p z a = 𝟘) (hk : B p z k = 𝟘) :
    r174AmbientRotation p a k q (A p x z) = A p (r174AmbientRotation p a k q x) z := by
    apply omegaHaarCompletion_pair_ext p
    intro y
    unfold r174AmbientRotation r174PlaneComplement r174PlaneProjection r173RotationAction
    simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_add_left,ha,hk,add_zero]
    rw [add_right_comm (B p y x),add_right_comm (B p y x + -B p y (r169Frame p a k (B p x a) (B p x k)))]

private theorem radiative_extra (x : V p) (w : Child (r248Arity (gE).arity)) (j : TreeN) :
    G (A p x (M w j)) = A p (G x) (M w j) := by
    let z := M w j
    have hctrl : LoadedContact.control p c (A p x z) = LoadedContact.control p c x := by
        unfold LoadedContact.control LoadedContact.pilot slot
        rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right]
        change (B p (L (s (s o))) x + B p (L (s (s o))) z) *
            (B p (mode p g c.g.secondOut o) x + B p (mode p g c.g.secondOut o) z) = _
        rw [source_orth p c c.l w,source_orth p c c.g.secondOut w,add_zero,add_zero]
        rfl
    have ha : B p (M w j) (L o) = 𝟘 := (omegaHaarCompletion_pair_comm _ _ _).trans (source_orth p c c.l w o j)
    have hk : B p (M w j) (cl104U p g c.k) = 𝟘 := (omegaHaarCompletion_pair_comm _ _ _).trans (source_orth p c c.k w o j)
    unfold Radiative.step Radiative.contact
    rw [hctrl,rotate_extra p _ _ _ _ _ ha hk,
        round_add,round_fixed]

private theorem writer_fixed (w : Child (r248Arity (gE).arity)) (j : TreeN) :
    SiblingCapture.write p c (M w j) = M w j := by
    unfold SiblingCapture.write
    apply ff_outlet_rank_pass
    rw [omegaHaarCompletion_pair_difference_left]
    change B p (mode p g c.g.secondOut (s o)) (M w j) + -B p (mode p gR (gR).out o) (M w j) = 𝟘
    rw [source_orth p c c.g.secondOut w,record_orth p c (gR).out w,neg_zero,add_zero]

private theorem swap_fixed (w : Child (r248Arity (gE).arity)) (j : TreeN) :
    swap p c (M w j) = M w j := by
    unfold swap
    apply ff_outlet_rank_pass
    rw [omegaHaarCompletion_pair_difference_left,source_orth p c c.l w,
        source_orth p c c.l w,neg_zero,add_zero]

theorem next_extra (x : V p) (w : Child (r248Arity (gE).arity)) (j : TreeN) :
    H (A p x (M w j)) = A p (H x) (M w j) := by
    unfold next SiblingCapture.next
    rw [radiative_extra]
    have hw (x y : V p) : SiblingCapture.write p c (A p x y) =
        A p (SiblingCapture.write p c x) (SiblingCapture.write p c y) := by
        unfold SiblingCapture.write
        exact ff_outlet_rank_add p _ _ _ _
    have hs (x y : V p) : swap p c (A p x y) = A p (swap p c x) (swap p c y) := by
        unfold swap
        exact ff_outlet_rank_add p _ _ _ _
    rw [hw,writer_fixed,ff_lateral_limit_add,record_fixed,hs,swap_fixed]

theorem next_aux_read (x : V p) (w : Child (r248Arity (gE).arity)) (j : TreeN) :
    B p (M w j) (H x) = B p (M w j) x := by
    unfold next swap
    rw [ff_outlet_rank_adjoint,show ffOutletRankReflection p 𝟙 (D p (L (s (s (s o)))) (L o)) (M w j) = M w j from swap_fixed p c w j]
    unfold SiblingCapture.next
    have hs := ff_lateral_limit_pair p gR false (M w j) (SiblingCapture.write p c (G x))
    rw [record_fixed p c] at hs
    rw [hs]
    unfold SiblingCapture.write
    rw [ff_outlet_rank_adjoint,show ffOutletRankReflection p 𝟙 (D p (Y (s o)) (R o)) (M w j) = M w j from writer_fixed p c w j]
    have hr := round_pair p c.toPorts b (M w j) (Radiative.contact p c x)
    rw [round_fixed p c b] at hr
    unfold Radiative.step
    rw [hr]
    unfold Radiative.contact
    exact Radiative.untouched p c _ _
        ((omegaHaarCompletion_pair_comm _ _ _).trans (source_orth p c c.l w o j))
        ((omegaHaarCompletion_pair_comm _ _ _).trans (source_orth p c c.k w o j)) _ (turn_unit _)

def Dark (x : V p) : Prop := ∀ w j, B p (M w j) x = 𝟘

theorem start_dark : Dark p c X₀ := by
    intro w j
    have hz (u : Child (r248Arity (g).arity)) (i : TreeN) :
        B p (M w j) (mode p g u i) = 𝟘 :=
        (omegaHaarCompletion_pair_comm _ _ _).trans (source_orth p c u w i j)
    have hy : B p (M w j) (Y o) = 𝟘 := hz c.g.secondOut o
    have hw (i : TreeN) : B p (M w j) (W i) = 𝟘 := hz c.g.secondIn i
    rw [start_read,prepared_read,Radiative.arrived,LoadedContact.loaded]
    simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        hz,hy,hw,mul_zero,add_zero]

theorem run_dark (x : V p) (hx : Dark p c x) (t : TreeN) : Dark p c (U x t) := by
    induction t with
    | nil => exact hx
    | cons z t ih =>
        cases z
        intro w j
        change B p (M w j) (U x (s t)) = 𝟘
        rw [run_succ,next_aux_read]
        exact ih w j



end CNNA.Radiative.DonorReload.AuxEcho
