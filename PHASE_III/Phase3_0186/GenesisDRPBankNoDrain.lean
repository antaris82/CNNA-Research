import Phase3_0185.GenesisDRPMetastability
import Phase3_0184.GenesisDRPProtectedBridge
open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless

local notation "drpN0" => TreeN.zero
local notation "drpN1" => TreeN.one
open Energy

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "R" => TreeR QStar
local notation "P" => omegaHaarCompletion_reminimize
local notation "E" => omegaHaarCompletion_energy
local notation "A" => omegaHaarCompletion_add
local notation "B" => omegaHaarCompletion_pair
local notation "Z" => omegaHaarCompletion_zero
local notation "W" => ffDRPProtectedRounds
local notation "C" => ffDRPRegisterCut

def ffDRPBankProject (p : N) (g : FFLateralSite) (x : H p) : H p :=
    A p (P p (C g false) x) (P p (C g true) x)

private theorem drp_bank_cuts_disjoint (g : FFLateralSite) : R251EdgeDisjoint (C g false) (C g true) := by
    let r := ffDRPRegisterSite g
    exact ff_tail_arms_disjoint r.first.node r.first.arity r.first.arity r.first.out r.secondOut r.outOut o o

private theorem drp_bank_proj_left (p : N) (g : FFLateralSite) (x : H p) :
    P p (C g false) (ffDRPBankProject p g x) = P p (C g false) x := by
    unfold ffDRPBankProject
    rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_idem,
        omegaHaarCompletion_reminimize_disjoint_zero p _ _ x (drp_bank_cuts_disjoint g),
        omegaHaarCompletion_add_zero]

theorem ff_drp_bank_project_add (p : N) (g : FFLateralSite) (x y : H p) :
    ffDRPBankProject p g (A p x y) = A p (ffDRPBankProject p g x) (ffDRPBankProject p g y) := by
    unfold ffDRPBankProject
    simp only [omegaHaarCompletion_reminimize_add]
    apply omegaHaarCompletion_pair_ext p
    intro z
    simp only [omegaHaarCompletion_pair_add_right,add_assoc,add_left_comm]

theorem ff_drp_bank_project_selfAdjoint (p : N) (g : FFLateralSite) (x y : H p) :
    B p (ffDRPBankProject p g x) y = B p x (ffDRPBankProject p g y) := by
    unfold ffDRPBankProject
    rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarCompletion_reminimize_selfAdjoint]

theorem ff_drp_bank_project_stored (p : N) (g : FFLateralSite) (a b : R) (j : TreeN) :
    ffDRPBankProject p g (ffDRPStored p g a b j) = ffDRPStored p g a b j := by
    obtain ⟨hl,hr⟩ := ff_drp_fixed_register_reads p g a b j
    unfold ffDRPBankProject
    rw [hl,hr]
    rfl

theorem ff_drp_bank_rounds_pair (p : N) (g : FFLateralSite) (hg : g.arity = o)
    (f : TreeN) (x y : H p) (n : TreeN) :
    B p (W p g f x n) (W p g f y n) = B p x y := by
    induction n with
    | nil => rfl
    | cons drpUnit n ih =>
        cases drpUnit
        change B p (ffDRPProtectedRound p g f (W p g f x n))
            (ffDRPProtectedRound p g f (W p g f y n)) = B p x y
        rw [ff_drp_protected_round_isometry p g hg,ih]

theorem ff_drp_bank_rounds_add (p : N) (g : FFLateralSite) (f : TreeN) (x y : H p) (n : TreeN) :
    W p g f (A p x y) n = A p (W p g f x n) (W p g f y n) := by
    exact ff_drp_protected_rounds_add p g f x y n

private theorem drp_bank_orthogonal_energy (p : N) (x y : H p) (h : B p x y = 𝟘) :
    E p (A p x y) = E p x+E p y := by
    have hh : B p y x = 𝟘 := by rw [omegaHaarCompletion_pair_comm,h]
    rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_add_left,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,h,hh,add_zero,zero_add,
        omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self]

theorem ff_drp_bank_retained_no_drain (p : N) (g : FFLateralSite) (hg : g.arity = o)
    (f : TreeN) (r u : H p) (n : TreeN)
    (horth : B p r u = 𝟘)
    (hold : ffDRPBankProject p g (W p g f r n) = W p g f r n) :
    E p (ffDRPBankProject p g (W p g f (A p r u) n)) =
        E p r + E p (ffDRPBankProject p g (W p g f u n)) := by
    rw [ff_drp_bank_rounds_add,ff_drp_bank_project_add,hold]
    have hmix : B p (W p g f r n) (ffDRPBankProject p g (W p g f u n)) = 𝟘 := by
        rw [← ff_drp_bank_project_selfAdjoint,hold,ff_drp_bank_rounds_pair p g hg,horth]
    rw [drp_bank_orthogonal_energy p _ _ hmix,ff_drp_protected_rounds_energy p g hg]

def ffDRPOldBank (p : N) (g : FFLateralSite) (j : TreeN) : List (R × R) → H p
    | [] => Z p
    | (a,b) :: ps => A p (ffDRPStored p g a b (s (s j))) (ffDRPOldBank p g (s (s j)) ps)

private theorem drp_bank_round_zero (p : N) (g : FFLateralSite) (f : TreeN) :
    ffDRPProtectedRound p g f (Z p) = Z p := by
    have ha := ff_drp_protected_round_add p g f (Z p) (Z p)
    rw [omegaHaarCompletion_add_zero] at ha
    apply omegaHaarCompletion_pair_ext p
    intro z
    have h := congrArg (B p z) ha
    rw [omegaHaarCompletion_pair_add_right] at h
    have hh := congrArg (fun x : R => x + -(B p z (ffDRPProtectedRound p g f (Z p)))) h
    change B p z (ffDRPProtectedRound p g f (Z p)) + -(B p z (ffDRPProtectedRound p g f (Z p))) =
        (B p z (ffDRPProtectedRound p g f (Z p))+ B p z (ffDRPProtectedRound p g f (Z p))) +
            -(B p z (ffDRPProtectedRound p g f (Z p))) at hh
    rw [add_neg_cancel,add_assoc,add_neg_cancel,add_zero] at hh
    rw [omegaHaarCompletion_pair_zero_right]
    exact hh.symm

theorem ff_drp_bank_old_step (p : N) (g : FFLateralSite) (hg : g.arity = o)
    (f : TreeN) (j : TreeN) (ps : List (R × R)) :
    ffDRPProtectedRound p g f (ffDRPOldBank p g j ps) = ffDRPOldBank p g (s (s j)) ps := by
    induction ps generalizing j with
    | nil => exact drp_bank_round_zero p g f
    | cons ab ps ih =>
        rcases ab with ⟨a,b⟩
        rw [ffDRPOldBank,ffDRPOldBank,ff_drp_protected_round_add,
            ff_drp_protected_retains p g hg,ih]

def ffDRPBankAge (j : TreeN) : TreeN → TreeN
    | [] => j
    | _ :: n => s (s (ffDRPBankAge j n))

theorem ff_drp_bank_old_rounds (p : N) (g : FFLateralSite) (hg : g.arity = o)
    (f : TreeN) (j : TreeN) (ps : List (R × R)) (n : TreeN) :
    W p g f (ffDRPOldBank p g j ps) n = ffDRPOldBank p g (ffDRPBankAge j n) ps := by
    induction n with
    | nil => rfl
    | cons drpUnit n ih =>
        cases drpUnit
        change ffDRPProtectedRound p g f (W p g f (ffDRPOldBank p g j ps) n) =
            ffDRPOldBank p g (s (s (ffDRPBankAge j n))) ps
        rw [ih,ff_drp_bank_old_step p g hg]

theorem ff_drp_bank_old_project (p : N) (g : FFLateralSite) (j : TreeN) (ps : List (R × R)) :
    ffDRPBankProject p g (ffDRPOldBank p g j ps) = ffDRPOldBank p g j ps := by
    induction ps generalizing j with
    | nil =>
        unfold ffDRPOldBank ffDRPBankProject
        rw [omegaHaarCompletion_reminimize_zero,omegaHaarCompletion_reminimize_zero,omegaHaarCompletion_add_zero]
    | cons ab ps ih =>
        rcases ab with ⟨a,b⟩
        rw [ffDRPOldBank,ff_drp_bank_project_add,ff_drp_bank_project_stored,ih]

theorem ff_drp_bank_old_no_drain (p : N) (g : FFLateralSite) (hg : g.arity = o)
    (f : TreeN) (j : TreeN) (ps : List (R × R)) (u : H p) (n : TreeN)
    (hd : ffDRPBankProject p g u = Z p) :
    let r := ffDRPOldBank p g j ps
    E p (ffDRPBankProject p g (W p g f (A p r u) n)) =
        E p r + E p (ffDRPBankProject p g (W p g f u n)) := by
    dsimp only
    apply ff_drp_bank_retained_no_drain p g hg
    · rw [← ff_drp_bank_old_project p g j ps,ff_drp_bank_project_selfAdjoint,hd,
        omegaHaarCompletion_pair_zero_right]
    · rw [ff_drp_bank_old_rounds p g hg,ff_drp_bank_old_project]

theorem ff_drp_bank_older_coordinate_exact (p : N) (g : FFLateralSite) (hg : g.arity = o)
    (f : TreeN) (x : H p) (n j : TreeN) (b : Bool) :
    ffDRPRecordCoordinates p g (W p g f x n) b (j+n) =
        ffDRPRecordCoordinates p g x b j := by
    induction n with
    | nil =>
        exact congrArg (ffDRPRecordCoordinates p g x b) (TreeN.add_zero j)
    | cons drpUnit n ih =>
        cases drpUnit
        change ffDRPRecordCoordinates p g (ffDRPProtectedRound p g f (W p g f x n)) b (j + s n) = _
        rw [TreeN.add_succ,ff_drp_exact_regional_update p g hg]
        exact ih

theorem ff_drp_bank_can_charge (p : N) (g : FFLateralSite) (hg : g.arity = o)
    (f : TreeN) :
    ∃ u : H p, ffDRPBankProject p g u = Z p ∧
        ffDRPBankProject p g (W p g f u drpN1) ≠ Z p := by
    obtain ⟨u,hu,hs,_⟩ := ff_drp_dark_full_register_arbitrary_boundary p g hg 𝟙 𝟘
    refine ⟨u,?_,?_⟩
    · unfold ffDRPBankProject
      rw [hu,hu,omegaHaarCompletion_add_zero]
    · intro he
      have hp := drp_bank_proj_left p g (W p g f u drpN1)
      rw [he,omegaHaarCompletion_reminimize_zero] at hp
      have hk := ff_drp_record_coords_regional p g (W p g f u drpN1) false drpN0
      rw [← hp] at hk
      have hzero : ffDRPRecordCoordinates p g (Z p) false drpN0 = 𝟘 := by
          unfold ffDRPRecordCoordinates
          rw [omegaHaarCompletion_pair_zero_right,mul_zero]
      rw [hzero] at hk
      change 𝟘 = ffDRPRecordCoordinates p g (ffDRPProtectedRound p g f u) false drpN0 at hk
      rw [ff_drp_exact_regional_update p g hg] at hk
      change 𝟘 = ffDRPSourceCoordinate p g u false at hk
      rw [hs] at hk
      have hlt : (𝟘 : R) < 𝟙 := TreeR.zero_lt_one
      rw [← hk] at hlt
      exact TreeR.lt_irrefl _ hlt

#print axioms LocalStar.Rootless.ff_drp_bank_project_add
#print axioms LocalStar.Rootless.ff_drp_bank_project_selfAdjoint
#print axioms LocalStar.Rootless.ff_drp_bank_project_stored
#print axioms LocalStar.Rootless.ff_drp_bank_rounds_pair
#print axioms LocalStar.Rootless.ff_drp_bank_rounds_add
#print axioms LocalStar.Rootless.ff_drp_bank_retained_no_drain
#print axioms LocalStar.Rootless.ff_drp_bank_old_step
#print axioms LocalStar.Rootless.ff_drp_bank_old_rounds
#print axioms LocalStar.Rootless.ff_drp_bank_old_project
#print axioms LocalStar.Rootless.ff_drp_bank_old_no_drain
#print axioms LocalStar.Rootless.ff_drp_bank_older_coordinate_exact
#print axioms LocalStar.Rootless.ff_drp_bank_can_charge


private theorem drp_bank_proj_right (p : N) (g : FFLateralSite) (x : H p) :
    P p (C g true) (ffDRPBankProject p g x) = P p (C g true) x := by
    have hd : R251EdgeDisjoint (C g true) (C g false) := by
        intro e
        exact (drp_bank_cuts_disjoint g e).symm
    unfold ffDRPBankProject
    rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_idem,
        omegaHaarCompletion_reminimize_disjoint_zero p _ _ x hd,omegaHaarCompletion_zero_add]

theorem ff_drp_bank_project_idem (p : N) (g : FFLateralSite) (x : H p) :
    ffDRPBankProject p g (ffDRPBankProject p g x) = ffDRPBankProject p g x := by
    change A p (P p (C g false) (ffDRPBankProject p g x))
        (P p (C g true) (ffDRPBankProject p g x)) = _
    rw [drp_bank_proj_left,drp_bank_proj_right]
    rfl

theorem ff_drp_bank_project_energy (p : N) (g : FFLateralSite) (x : H p) :
    E p (ffDRPBankProject p g x) = E p (P p (C g false) x)+ E p (P p (C g true) x) := by
    unfold ffDRPBankProject
    apply drp_bank_orthogonal_energy
    rw [omegaHaarCompletion_reminimize_selfAdjoint,
        omegaHaarCompletion_reminimize_disjoint_zero p _ _ x (drp_bank_cuts_disjoint g),
        omegaHaarCompletion_pair_zero_right]

theorem ff_drp_bank_old_energy_never_decreases (p : N) (g : FFLateralSite) (hg : g.arity = o)
    (f : TreeN) (j : TreeN) (ps : List (R × R)) (u : H p) (n : TreeN)
    (hd : ffDRPBankProject p g u = Z p) :
    let r := ffDRPOldBank p g j ps
    E p r ≤ E p (ffDRPBankProject p g (W p g f (A p r u) n)) := by
    dsimp only
    rw [ff_drp_bank_old_no_drain p g hg f j ps u n hd]
    have h := TreeR.add_le_add_left (E p (ffDRPOldBank p g j ps))
        (omegaHaarCompletion_energy_nonneg p (ffDRPBankProject p g (W p g f u n)))
    rw [add_zero] at h
    exact h

theorem ff_drp_bank_exterior_fresh_only (p : N) (g : FFLateralSite) (hg : g.arity = o)
    (f : TreeN) (u : H p) (n j : TreeN) (b : Bool)
    (hd : ffDRPBankProject p g u = Z p) :
    ffDRPRecordCoordinates p g (W p g f u n) b (j+n) = 𝟘 := by
    rw [ff_drp_bank_older_coordinate_exact p g hg]
    have hc : P p (C g b) u = Z p := by
        cases b
        · rw [← drp_bank_proj_left,hd,omegaHaarCompletion_reminimize_zero]
        · rw [← drp_bank_proj_right,hd,omegaHaarCompletion_reminimize_zero]
    rw [← ff_drp_record_coords_regional p g u b j,hc]
    unfold ffDRPRecordCoordinates
    rw [omegaHaarCompletion_pair_zero_right,mul_zero]

#print axioms LocalStar.Rootless.ff_drp_bank_project_idem
#print axioms LocalStar.Rootless.ff_drp_bank_project_energy
#print axioms LocalStar.Rootless.ff_drp_bank_old_energy_never_decreases
#print axioms LocalStar.Rootless.ff_drp_bank_exterior_fresh_only

end LocalStar.Rootless
