import Phase3_0154.SharedRecordProtection

open CSR CRing TField TreeR ListOps
namespace LocalStar.Rootless
open Energy FTree Ground

local notation "N" => OmegaNode TreeN.zero
local notation "oZ" => (fun z : TreeZ => (OmegaNode.spine z : N))
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "lch" => p3daBinaryChild
local notation "rch" => cnnaBinaryOne
local notation "W" => R248Word TreeN.zero
local notation "e" => p3daBinaryMode
local notation "r" => p3csEmitted
local notation "L" => p3csStep
local notation "four" => TreeN.two
local notation "six" => TreeN.succ (TreeN.succ four)
local notation "emit" => ([lch,lch] : W)
local notation "Q" => (fun o d w => r249Deep o TreeN.zero d w)

def ffDualSideWord (k : TreeN) : W := rch :: p3ppSpine k emit

def ffDualSide (z : TreeZ) (k : TreeN) : H (oZ z) := e (oZ z) (ffDualSideWord k)

private theorem ff_dual_spine_ne (j k : TreeN) :
    ffDualSideWord j ≠ p3ppSpine k emit := by
    intro h
    have hn : rch ≠ lch := by intro h; cases congrArg Child.idx h
    cases k with
    | nil => exact hn (List.cons.inj h).1
    | cons a k =>
        cases a
        change ffDualSideWord j = p3ppSpine (TreeN.succ k) emit at h
        rw [p3cs_spine_succ] at h
        exact hn (List.cons.inj h).1

private theorem ff_dual_spine_injective (j k : TreeN)
    (h : p3ppSpine j emit = p3ppSpine k emit) : j = k := by
    induction j generalizing k with
    | nil =>
        cases k with
        | nil => rfl
        | cons a k =>
            cases a
            exact (p3cs_spine_ne k emit h).elim
    | cons a j ih =>
        cases a
        cases k with
        | nil => exact (p3cs_spine_ne j emit h.symm).elim
        | cons b k =>
            cases b
            change p3ppSpine (TreeN.succ j) emit = p3ppSpine (TreeN.succ k) emit at h
            rw [p3cs_spine_succ,p3cs_spine_succ] at h
            exact congrArg TreeN.succ (ih k (List.cons.inj h).2)

theorem ff_dual_converter_passes_binary (o : N) (w v : W) (hn : v ≠ w) :
    p3cvT o w (e o v) = e o v := by
    apply p3cv_word_passes
    · rw [omegaHaarCompletion_pair_comm]
      exact ff_label_packet_shadow_orth o four v w hn _ (p3pp_axis_A o w)
    · rw [omegaHaarCompletion_pair_comm]
      exact ff_label_packet_shadow_orth o four v w hn _ (p3pp_axis_B o w)

theorem ff_dual_side_in_cut (z : TreeZ) (k d : TreeN) :
    OmegaHaarAnchorLE (Q (oZ z) four (ffDualSideWord k))
      (Q (oZ z) (four+d) emit) := by
    apply omegaHaarAnchorLE_trans _ _ _
      (p3pf_child_le (oZ z) four (p3ppSpine k emit) rch)
    apply omegaHaarAnchorLE_trans _ _ _ (p3pp_spine_le (oZ z) four k emit)
    exact ⟨TreeN.le_add four d,.origin⟩

theorem ff_dual_side_translate (z : TreeZ) (k : TreeN) :
    p3selTransport (-TreeZ.oneZ) (oZ z) (ffDualSide z k) = ffDualSide z (TreeN.succ k) := by
    unfold ffDualSide ffDualSideWord
    apply p3cs_mode_transport
    apply p3cs_child_translate
    obtain ⟨m,hm⟩ := p3cs_spine_root (oZ z) k emit ((z+TreeZ.oneZ)+TreeZ.oneZ) rfl
    rw [neg_neg,p3cs_spine_succ,omegaSelectedWordNode_cons,hm]
    rfl

theorem ff_dual_side_shift (z : TreeZ) (k : TreeN) :
    L z (ffDualSide z k) = ffDualSide z (TreeN.succ k) := by
    unfold p3csStep
    have hw : p3csW (oZ z) emit (ffDualSide z k) = ffDualSide z k :=
        p3cs_W_packet (oZ z) emit (ffDualSideWord k) _ (p3pp_seed_packet (oZ z) four _)
            (ff_dual_side_in_cut z k four)
    rw [hw,ff_dual_side_translate]
    exact ff_dual_converter_passes_binary (oZ z) emit _ (ff_dual_spine_ne _ TreeN.zero)

theorem ff_dual_side_unit (z : TreeZ) (k : TreeN) : B (oZ z) (ffDualSide z k) (ffDualSide z k) = 𝟙 :=
    p3da_binary_mode_unit _ _

theorem ff_dual_side_orth (z : TreeZ) (j k : TreeN) (hn : j ≠ k) :
    B (oZ z) (ffDualSide z j) (ffDualSide z k) = 𝟘 := by
    apply p3da_binary_mode_orth
    intro h
    change rch::p3ppSpine j emit = rch::p3ppSpine k emit at h
    exact hn (ff_dual_spine_injective j k (List.cons.inj h).2)

theorem ff_dual_side_main_orth (z : TreeZ) (j k : TreeN) :
    B (oZ z) (ffDualSide z j) (r z k) = 𝟘 :=
    ff_label_packet_shadow_orth (oZ z) four _ _ (ff_dual_spine_ne j k) _ (p3pp_emission_packet (oZ z) _)

theorem ff_dual_side_protected (z : TreeZ) (j : TreeN) (k : TreeR QStar) :
    let q := Q (oZ z) four emit
    let v := P (oZ z) q (e (oZ z) [lch])
    p3outCorrected (oZ z) q v k (ffDualSide z j) = ffDualSide z j := by
    intro q v
    have hf := p3pp_seed_fixed (oZ z) four (ffDualSideWord j)
    change P (oZ z) (Q (oZ z) four (ffDualSideWord j)) (ffDualSide z j) = _ at hf
    have le := ff_dual_side_in_cut z j TreeN.zero
    change OmegaHaarAnchorLE (Q (oZ z) four (ffDualSideWord j)) q at le
    have hp : P (oZ z) q (ffDualSide z j) = ffDualSide z j := by
        calc
          _ = P (oZ z) q (P (oZ z) (Q (oZ z) four (ffDualSideWord j)) (ffDualSide z j)) :=
              congrArg (P (oZ z) q) hf.symm
          _ = _ := (omegaHaarCompletion_reminimize_nested_up _ _ _ le _).trans hf
    apply p3out_fixed _ _ _ _ _ hp
    change B (oZ z) (P (oZ z) q (e (oZ z) [lch])) (ffDualSide z j) = _
    rw [omegaHaarCompletion_reminimize_selfAdjoint,hp]
    apply p3da_binary_mode_orth
    intro h
    exact (by intro h; cases congrArg Child.idx h : lch ≠ rch) (List.cons.inj h).1

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_dual_side_shift
#print axioms LocalStar.Rootless.ff_dual_side_unit
#print axioms LocalStar.Rootless.ff_dual_side_orth
#print axioms LocalStar.Rootless.ff_dual_side_main_orth
#print axioms LocalStar.Rootless.ff_dual_side_protected
