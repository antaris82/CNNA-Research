import Phase3_0266.CommonExecution

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.SixArm (Site)
open CNNA.PaperFO6Concurrent (mode)
open CNNA.ClosedReturn

namespace CNNA.IntrinsicContact

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "A" => omegaHaarCompletion_add
local notation "B" => omegaHaarCompletion_pair
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "E" => omegaHaarCompletion_energy
local notation "Z" => omegaHaarCompletion_zero
local notation "P" => omegaHaarCompletion_reminimize
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable (p : N) (c : Site)
local notation "L" => mode p c.g.first c.l
local notation "J" => ffLateralOut p c.g.second o
local notation "K" => cl104U p c.g.first c.k
local notation "H" => ClosedReturn.bank p c.toPorts
local notation "g" => c.g.first

def bankCut : OmegaHaarAnchorIndex := ffBufferRead c.g.first.node c.g.first.arity c.k
local notation "Q" => P p (bankCut c)

theorem bankCut_mode : Q K = K := ff_buffer_read_same p c.g.first.node c.g.first.arity c.k o

theorem bankCut_arrived (r u t : F) : Q (Radiative.arrived p c r u t) = Z p := by
    have hl (j : TreeN) : Q (L j) = Z p := ff_buffer_read_cross p c.g.first.node c.g.first.arity c.k c.l c.sep j
    have hj : Q J = Z p := ff_buffer_read_cross p c.g.first.node c.g.first.arity c.k c.g.secondOut c.lo o
    unfold Radiative.arrived LoadedContact.loaded
    rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_add,
      omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_reminimize_scale,
      omegaHaarCompletion_reminimize_scale,hl,hl,hj]
    simp only [omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_zero_add]

theorem bankCut_prepared (q : V p) (r u t : F) :
    Q (prepared p c q r u t) = Q q := by
    rw [prepared,omegaHaarCompletion_reminimize_add,bankCut_arrived,omegaHaarCompletion_zero_add]

theorem bankCut_commute (w : List OmegaHaarAnchorIndex)
    (hw : ∀ a, ListOps.InL a w → a.b = c.g.first.arity) (x : V p) :
    Q (r181ResponseEval p (p3dkPrimitiveWordExpr w) x) =
      r181ResponseEval p (p3dkPrimitiveWordExpr w) (Q x) := by
    apply p3cz_arity_expr_sector_commute
    apply p3dk_primitive_word_local
    exact hw

theorem bankCut_preserved (w : List OmegaHaarAnchorIndex)
    (hw : ∀ a, ListOps.InL a w → a.b = c.g.first.arity) (x : V p) :
    E p (Q (r181ResponseEval p (p3dkPrimitiveWordExpr w) x)) = E p (Q x) := by
    rw [bankCut_commute p c w hw]
    exact common_energy p _ (primitive_eval p w) (Q x)

theorem bank_probe_bound (x : V p) : H x * H x ≤ E p (Q x) := by
    have he : B p K (Q x) = B p K x := by
        rw [← omegaHaarCompletion_reminimize_selfAdjoint,bankCut_mode]
    have hb := r61C_haarPair_cauchySchwarz p K (Q x)
    rw [he,cl104_gUU,one_mul,omegaHaarCompletion_pair_self] at hb
    exact hb

theorem state_word_bound (q : V p) (r u t : F) (w : List OmegaHaarAnchorIndex)
    (hw : ∀ a, ListOps.InL a w → a.b = c.g.first.arity) :
    let x := prepared p c q r u t
    let y := r181ResponseEval p (p3dkPrimitiveWordExpr w) x
    H y * H y ≤ E p (Q q) := by
    dsimp only
    have h := bank_probe_bound p c (r181ResponseEval p (p3dkPrimitiveWordExpr w) (prepared p c q r u t))
    rw [bankCut_preserved p c w hw,bankCut_prepared] at h
    exact h

theorem state_word_dark (q : V p) (hq : Q q = Z p) (r u t : F) (w : List OmegaHaarAnchorIndex)
    (hw : ∀ a, ListOps.InL a w → a.b = c.g.first.arity) :
    H (r181ResponseEval p (p3dkPrimitiveWordExpr w) (prepared p c q r u t)) = 𝟘 := by
    have h := state_word_bound p c q r u t w hw
    dsimp only at h
    rw [hq,show E p (Z p) = 𝟘 from (omegaHaarCompletion_energy_zero_iff p _).mpr (omegaHaarCompletion_zero_pinned p)] at h
    exact (omegaReal_square_eq_zero_iff _).1 (TreeR.le_antisymm h (omegaReal_square_nonneg _))

theorem state_word_no_contact (q : V p) (hq : Exterior p c q) (r u t : F) (ht : u*t = 𝟙)
    (hs : E p (Q q) < r*r) (choose : V p → List OmegaHaarAnchorIndex)
    (hc : ∀ x a, ListOps.InL a (choose x) → a.b = c.g.first.arity) :
    let x := prepared p c q r u t
    r181ResponseEval p (p3dkPrimitiveWordExpr (choose x)) x ≠ Radiative.contact p c x := by
    dsimp only
    intro eq
    have h := state_word_bound p c q r u t (choose (prepared p c q r u t)) (hc _)
    dsimp only at h
    rw [eq] at h
    have hr := congrArg Prod.snd (signed_read p c q hq r u t ht).1
    dsimp only at hr
    rw [hr] at h
    exact TreeR.lt_irrefl _ (TreeR.lt_of_le_of_lt h hs)

theorem state_word_limit_dark (q : V p) (hq : Q q = Z p) (r u t : F)
    (w : TreeN → List OmegaHaarAnchorIndex) (hw : ∀ n a, ListOps.InL a (w n) → a.b = c.g.first.arity)
    (y : V p) (hy : OmegaHaarCompletionConverges p
      (fun n => r181ResponseEval p (p3dkPrimitiveWordExpr (w n)) (prepared p c q r u t)) y) :
    H y = 𝟘 := by
    exact p3g_pair_eventually_constant p _ y K hy 𝟘 o
        (fun n _ => state_word_dark p c q hq r u t (w n) (hw n))

end CNNA.IntrinsicContact
