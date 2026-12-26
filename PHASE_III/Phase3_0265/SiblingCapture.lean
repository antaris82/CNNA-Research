import Phase3_0265.MovingRecordLimits

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent (mode)
open CNNA.SixArm (Site)
open CNNA.ClosedReturn
open CNNA.ContactTreeN (turn_unit)

namespace CNNA.Radiative.SiblingCapture

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "D" => omegaHaarCompletion_difference
local notation "P" => omegaHaarCompletion_reminimize
local notation "Z" => omegaHaarCompletion_zero
variable (p : N) (c : Site) (b : TreeN)
local notation "v" => c.g.first.node
local notation "g" => c.g.first
local notation "hsite" => c.g.second
local notation "gR" => ffDRPSiblingSideSite v
local notation "Y" => ffLateralOut p hsite
local notation "R" => ffLateralOut p gR
local notation "J" => ffLateralIn p gR
local notation "G" => Radiative.step p c b
local notation "I" => fresh p c.toPorts
set_option maxHeartbeats 320000
set_option maxRecDepth 4096

private theorem sibling_root (z0 : N) : (ffDRPSiblingSideSite z0).node = omegaStep o (omegaParent o z0) (s (omegaIncoming o z0)) := by
    have hk : s (omegaIncoming o z0) ≠ o := by intro he; cases he
    unfold ffDRPSiblingSideSite
    cases he : omegaParent o z0 with
    | spine z => simp only [FFLateralSite.node,omegaStep,dite_eq_right hk]
    | side z t ht w => rfl

theorem sibling_node : (gR).node = omegaStep o (omegaParent o v) (s (omegaIncoming o v)) := sibling_root v

theorem separated (u : Child (r248Arity (g).arity)) (w : Child (r248Arity (gR).arity)) :
    R251EdgeDisjoint (ffBufferRead v (g).arity u) (ffBufferRead (gR).node (gR).arity w) := by
    have hn : omegaIncoming o v ≠ s (omegaIncoming o v) := by
        intro he
        have ht := TreeN.lt_succ_self (omegaIncoming o v)
        rw [← he] at ht
        exact TreeN.lt_irrefl _ ht
    apply cnna111_disjoint_descendant_anchors _ _ (omegaParent o v) _ _ hn
    · rw [omegaStep_parent]
      exact ⟨[u.idx],rfl⟩
    · refine ⟨[w.idx],?_⟩
      change omegaStep o (omegaStep o (omegaParent o v) (s (omegaIncoming o v))) w.idx = omegaStep o (gR).node w.idx
      rw [sibling_node]

theorem lane_orth (u : Child (r248Arity (g).arity)) (w : Child (r248Arity (gR).arity)) (i j : TreeN) :
    B p (mode p g u i) (mode p gR w j) = 𝟘 := by
    have hu : P p (ffBufferRead v (g).arity u) (mode p g u i) = mode p g u i :=
        ff_buffer_read_same p v (g).arity u i
    have hw : P p (ffBufferRead (gR).node (gR).arity w) (mode p gR w j) = mode p gR w j :=
        ff_buffer_read_same p (gR).node (gR).arity w j
    have hh := omegaHaarCompletion_reminimize_disjoint_zero p _ _ (mode p gR w j) (separated c u w)
    rw [hw] at hh
    calc
        B p (mode p g u i) (mode p gR w j) = B p (P p (ffBufferRead v (g).arity u) (mode p g u i)) (mode p gR w j) := by rw [hu]
        _ = 𝟘 := by rw [omegaHaarCompletion_reminimize_selfAdjoint,hh,omegaHaarCompletion_pair_zero_right]

theorem source_first_fixes (w : Child (r248Arity (gR).arity)) (j : TreeN) (d : Bool) :
    ffLateralLimit p g d (mode p gR w j) = mode p gR w j := by
    apply ff_lateral_limit_off_bank
    intro i
    exact ⟨lane_orth p c (g).out w i j,lane_orth p c (g).inlet w i j⟩

theorem source_second_fixes (w : Child (r248Arity (gR).arity)) (j : TreeN) (d : Bool) :
    ffLateralLimit p hsite d (mode p gR w j) = mode p gR w j := by
    apply ff_lateral_limit_off_bank
    intro i
    exact ⟨lane_orth p c c.g.secondOut w i j,lane_orth p c c.g.secondIn w i j⟩

theorem out_source_orth (u : Child (r248Arity (g).arity)) (i j : TreeN) : B p (mode p g u i) (R j) = 𝟘 :=
    lane_orth p c u (gR).out i j

theorem src_out_orth (i j : TreeN) : B p (Y i) (R j) = 𝟘 :=
    lane_orth p c c.g.secondOut (gR).out i j

theorem out_unit (j : TreeN) : B p (R j) (R j) = 𝟙 :=
    (ff_buffer_arm_gram p (gR).node (gR).arity (gR).out).1 j

theorem out_ne (i j : TreeN) (hne : i ≠ j) : B p (R i) (R j) = 𝟘 :=
    (ff_buffer_arm_gram p (gR).node (gR).arity (gR).out).2 i j hne

local notation "K" => D p (Y (s o)) (R o)

def write (x : V p) := ffOutletRankReflection p 𝟙 K x

theorem writer_norm : (𝟙 : F) * B p K K = 𝟙+𝟙 :=
    ff_outlet_matched_reflection p 𝟙 _ _ (by rw [FixedRecord.output_unit,one_mul])
        (by rw [FixedRecord.output_unit,out_unit]) ((omegaHaarCompletion_pair_comm _ _ _).trans (src_out_orth p c _ _))

theorem write_pair (x y : V p) : B p (write p c x) (write p c y) = B p x y :=
    ff_outlet_rank_pair p _ _ _ _ (writer_norm p c)

theorem write_inverse (x : V p) : write p c (write p c x) = x :=
    ff_outlet_rank_involutive p _ _ _ (writer_norm p c)

theorem write_read (x : V p) : B p (R o) (write p c x) = I x := by
    unfold write ffOutletRankReflection fresh
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
        one_mul,omegaHaarCompletion_pair_difference_right,
        (omegaHaarCompletion_pair_comm p (R o) (Y (s o))).trans (src_out_orth p c _ _),
        out_unit,zero_add,omegaHaarCompletion_pair_difference_left,mul_neg,mul_one,
        neg_neg,add_comm (B p (R o) x),add_assoc,neg_add_cancel,add_zero]

theorem writer_old (x : V p) (j : TreeN) : B p (R (s j)) (write p c x) = B p (R (s j)) x := by
    have hn : s j ≠ o := by intro he; cases he
    unfold write ffOutletRankReflection
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_difference_right,
        (omegaHaarCompletion_pair_comm _ _ _).trans (src_out_orth p c _ _),out_ne p c _ _ hn,
        neg_zero,add_zero,mul_zero,neg_zero,add_zero]

theorem round_lane_fixed (w : Child (r248Arity (gR).arity)) (j : TreeN) :
    round p c.toPorts b (mode p gR w j) = mode p gR w j := by
    unfold round CNNA.PaperFO6Concurrent.run
    rw [source_first_fixes]
    have hb : B p (cl104U p g c.k) (mode p gR w j) = 𝟘 := lane_orth p c c.k w o j
    have ho : B p (ffLateralOut p g o) (mode p gR w j) = 𝟘 := lane_orth p c (g).out w o j
    have ht : B p (ffLateralOut p hsite o) (mode p gR w j) = 𝟘 := lane_orth p c c.g.secondOut w o j
    have ha : B p (cl104U p hsite c.k) (mode p gR w j) = 𝟘 := lane_orth p c c.k w o j
    change ewBridgeOutletStep p hsite c.k b (ewBridgeOutletStep p g c.k b (mode p gR w j)) = _
    unfold ewBridgeOutletStep
    rw [cl104_rot_spectator p g c.k b _ hb ho,source_first_fixes,
        cl104_rot_spectator p hsite c.k b _ ha ht,source_second_fixes]

theorem radiative_lane_read (w : Child (r248Arity (gR).arity)) (j : TreeN) (x : V p) :
    B p (mode p gR w j) (G x) = B p (mode p gR w j) x := by
    have h := round_pair p c.toPorts b (mode p gR w j) (Radiative.contact p c x)
    rw [round_lane_fixed] at h
    unfold Radiative.step
    rw [h]
    unfold Radiative.contact
    exact Radiative.untouched p c _ _
        ((omegaHaarCompletion_pair_comm _ _ _).trans (lane_orth p c c.l w o j))
        ((omegaHaarCompletion_pair_comm _ _ _).trans (lane_orth p c c.k w o j)) _ (turn_unit _)

def next (x : V p) := ffLateralLimit p gR false (write p c (G x))

def run (x : V p) (j : TreeN) := UnaryPath.iterate (next p c b) j x

def recordCut : OmegaHaarAnchorIndex := ffBufferRead (gR).node (gR).arity (gR).out

theorem regional_mode (j : TreeN) : P p (recordCut c) (R j) = R j :=
    ff_buffer_read_same p (gR).node (gR).arity (gR).out j

theorem next_energy (x : V p) : E p (next p c b x) = E p x := by
    unfold next
    rw [ff_lateral_limit_energy,← omegaHaarCompletion_pair_self,write_pair,omegaHaarCompletion_pair_self,Radiative.energy]

theorem next_fresh_record (x : V p) : B p (R (s o)) (next p c b x) = I (G x) := by
    unfold next
    have h := ff_lateral_limit_pair p gR false (R o) (write p c (G x))
    rw [(ff_lateral_limit_arrows p gR o).2.1,write_read] at h
    exact h

theorem next_protected (x : V p) (j : TreeN) : B p (R (s (s j))) (next p c b x) = B p (R (s j)) x := by
    unfold next
    have h := ff_lateral_limit_pair p gR false (R (s j)) (write p c (G x))
    rw [(ff_lateral_limit_arrows p gR (s j)).2.1,writer_old] at h
    exact h.trans (radiative_lane_read p c b (gR).out (s j) x)

theorem run_succ (x : V p) (n : TreeN) : run p c b x (s n) = next p c b (run p c b x n) := rfl

theorem permanent (x : V p) (n j : TreeN) :
    B p (R (s j)) (P p (recordCut c) (run p c b x (s n+j))) = I (G (run p c b x n)) := by
    rw [← omegaHaarCompletion_reminimize_selfAdjoint,regional_mode]
    induction j with
    | nil =>
        change B p (R (s o)) (run p c b x (s n+o)) = _
        rw [TreeN.add_zero,run_succ,next_fresh_record]
    | cons h j ih =>
        cases h
        change B p (R (s (s j))) (run p c b x (s n+s j)) = _
        rw [TreeN.add_succ,run_succ,next_protected,ih]

theorem regional_energy_lower (x : V p) (n j : TreeN) :
    I (G (run p c b x n))*I (G (run p c b x n)) ≤ E p (P p (recordCut c) (run p c b x (s n+j))) := by
    have h := r61C_haarPair_cauchySchwarz p (R (s j)) (P p (recordCut c) (run p c b x (s n+j)))
    rw [permanent,out_unit,one_mul,omegaHaarCompletion_pair_self] at h
    exact h

theorem run_energy (x : V p) (n : TreeN) : E p (run p c b x n) = E p x := by
    induction n with
    | nil => rfl
    | cons h n ih =>
        cases h
        change E p (run p c b x (s n)) = _
        rw [run_succ,next_energy,ih]

end CNNA.Radiative.SiblingCapture
