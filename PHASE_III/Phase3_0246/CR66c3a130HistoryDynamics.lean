import Phase3_0246.CR66c3a130DynamicsCore
import Rootless_Global.G717HaarRegionalDynamics

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.ResponseDynamics
open Energy

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
local notation "A" => omegaHaarCompletion_add
local notation "Z" => omegaHaarCompletion_zero
local notation "E" => omegaHaarCompletion_energy
local notation "W" => List (OmegaHaarAnchorIndex × OmegaHaarAnchorIndex)
local notation "V" => r181ResponseEval

def orderedWord (parent left right : OmegaHaarAnchorIndex) : W :=
    [(right,parent),(right,parent),(left,parent),(left,parent)]

def aggregate : List W → R181ResponseExpr
    | [] => .unit
    | w :: ws => .sum (r186HistoryExpr w) (aggregate ws)

def generator (p : N) (ws : List W) := responseSkew p (aggregate ws)

theorem generator_skew (p : N) (ws : List W) : OmegaHaarSkewOperator p (generator p ws) :=
    response_skew p _

theorem generator_cons (p : N) (w : W) (ws : List W) (x : H p) :
    generator p (w :: ws) x =
        A p (responseSkew p (r186HistoryExpr w) x) (generator p ws x) := by
    apply omegaHaarCompletion_pair_ext p
    intro y
    simp only [generator,aggregate,responseSkew,r181ResponseEval,r181ResponseStar,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_add_right]
    rw [neg_add,← left_distrib,add_assoc,add_assoc,add_left_comm _ (-_)]

theorem single_fixed (p : N) (w : W) (x : H p)
    (hx : V p (r186HistoryExpr w) x = x) :
    responseSkew p (r186HistoryExpr w) x = Z p := by
    have hs := r186History_star_left p w x
    rw [hx] at hs
    unfold responseSkew
    rw [hx,hs,(omegaHaarCompletion_difference_zero_iff p x x).mpr rfl,
        omegaHaarCompletion_scale_zeroVector]

theorem aggregate_fixed (p : N) (ws : List W) (x : H p)
    (hx : ∀ w, InL w ws → V p (r186HistoryExpr w) x = x) :
    generator p ws x = Z p := by
    induction ws with
    | nil =>
        simp only [generator,aggregate,responseSkew,r181ResponseEval,r181ResponseStar,id]
        rw [(omegaHaarCompletion_difference_zero_iff p x x).mpr rfl,omegaHaarCompletion_scale_zeroVector]
    | cons w ws ih =>
        rw [generator_cons,single_fixed p w x (hx w (Or.inl rfl)),
            ih (fun v hv => hx v (Or.inr hv)),omegaHaarCompletion_add_zero]

theorem omitted_read (p : N) (R : R185Region) (ws : List W)
    (hw : ∀ w, InL w ws → r186HistoryAllowed R w) (e : OmegaOrientedEdge TreeN.zero)
    (he : ∀ a, R a → r185OmitRegion e a) (h : F) (x y : H p)
    (s : midpoint p (generator p ws) h x y) :
    B p (r163EdgeUnit p e) y = B p (r163EdgeUnit p e) x :=
    midpoint_protected p _ (generator_skew p ws) h x y _ s
        (aggregate_fixed p ws _ (fun w hmem => r186History_omitted_fixed p R w (hw w hmem) e he))

inductive Evolves (p : N) (allowed : W → Prop) : H p → H p → Prop where
    | start (x : H p) : Evolves p allowed x x
    | word {x y : H p} (w : W) (h : allowed w) (pre : Evolves p allowed x y) :
        Evolves p allowed x (V p (r186HistoryExpr w) y)
    | step {x y z : H p} (ws : List W) (h : F) (hw : ∀ w, InL w ws → allowed w)
        (s : midpoint p (generator p ws) h y z) (pre : Evolves p allowed x y) :
        Evolves p allowed x z

theorem energy_constant (p : N) (allowed : W → Prop) (x y : H p)
    (s : Evolves p allowed x y) : E p y = E p x := by
    induction s with
    | start => rfl
    | word w _ _ ih => exact (r186History_energy p w _).trans ih
    | step ws h _ step _ ih => exact (midpoint_energy p _ (generator_skew p ws) h _ _ step).1.trans ih

theorem fixed_read (p : N) (allowed : W → Prop) (z : H p)
    (hz : ∀ w, allowed w → V p (r186HistoryExpr w) z = z)
    (x y : H p) (s : Evolves p allowed x y) : B p z y = B p z x := by
    induction s with
    | start => rfl
    | @word y w hw _ ih =>
        have hp := r186History_pair p w z y
        rw [hz w hw] at hp
        exact hp.trans ih
    | step ws h hw sm _ ih =>
        exact (midpoint_protected p _ (generator_skew p ws) h _ _ z sm
            (aggregate_fixed p ws z (fun w hmem => hz w (hw w hmem)))).trans ih

def sees (p : N) (proj : R165Endo p) (z : H p) : Prop :=
    ∀ x, B p z (proj x) = B p z x

theorem two_persistent_regions (p : N) (allowed : W → Prop) (x y : H p)
    (s : Evolves p allowed x y) (P Q : R165Endo p) (u v : H p)
    (hu : ∀ w, allowed w → V p (r186HistoryExpr w) u = u)
    (hv : ∀ w, allowed w → V p (r186HistoryExpr w) v = v)
    (pu : sees p P u) (qv : sees p Q v) (ux : B p u x ≠ 𝟘) (vx : B p v x ≠ 𝟘) :
    E p (P y) ≠ 𝟘 ∧ E p (Q y) ≠ 𝟘 := by
    have aux (T : R165Endo p) (z : H p) (ht : sees p T z)
        (hz : ∀ w, allowed w → V p (r186HistoryExpr w) z = z)
        (hx : B p z x ≠ 𝟘) : E p (T y) ≠ 𝟘 := by
        intro he
        rw [← omegaHaarCompletion_pair_self] at he
        have h := (omegaHaarCompletion_pair_definite p _).mp he
        apply hx
        rw [← fixed_read p allowed z hz x y s,← ht y,h,omegaHaarCompletion_pair_zero_right]
    exact ⟨aux P u pu hu ux,aux Q v qv hv vx⟩

theorem unchanged_frame (p : N) (allowed : W → Prop) (z : H p)
    (hz : ∀ w, allowed w → V p (r186HistoryExpr w) z = z)
    (x y : H p) (s : Evolves p allowed x y) (hx : B p z x = 𝟘) :
    B p z y = 𝟘 := (fixed_read p allowed z hz x y s).trans hx

end LocalStar.Rootless.ResponseDynamics
