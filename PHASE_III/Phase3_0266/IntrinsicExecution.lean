import Phase3_0266.RankContact

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.CNNA27 CNNA.ClosedReturn
open CNNA.SixArm (Site)
open CNNA.PaperFO6Concurrent (mode)
open CNNA.ContactTreeN (turn turn_zero turn_one turn_unit denominator recip recip_spec)
open CNNA.LoadedContact (pilot)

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
local notation "two" => (𝟙+𝟙 : F)
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable (p : N) (c : Site)
local notation "L" => mode p c.g.first c.l
local notation "P" => L (s (s o))
local notation "J" => ffLateralOut p c.g.second o
local notation "K" => cl104U p c.g.first c.k
local notation "I" => slot p c.toPorts
local notation "H" => ClosedReturn.bank p c.toPorts
local notation "C" => Radiative.contact p c
local notation "R" => r174AmbientRotation p (L o) K
local notation "Q" => ffOutletRankReflection p

def reverseRankWord (v : F) (x : V p) := Q two (L o) (Q (two*recip v) (rankNormal p c v) x)

theorem ordered_pair_inverse (v : F) (x : V p) :
    reverseRankWord p c v (rankWord p c v x) = x ∧ rankWord p c v (reverseRankWord p c v x) = x := by
    have hb : (two*recip v) * B p (rankNormal p c v) (rankNormal p c v) = two := by
        rw [rank_normal_norm,mul_assoc,mul_comm (recip v),recip_spec,mul_one]
    have hl : two * B p (L o) (L o) = two := by rw [CNNA.LoadedContact.same,mul_one]
    unfold reverseRankWord rankWord
    constructor
    · rw [ff_outlet_rank_involutive p _ _ _ hb,ff_outlet_rank_involutive p _ _ _ hl]
    · rw [ff_outlet_rank_involutive p _ _ _ hl,ff_outlet_rank_involutive p _ _ _ hb]

theorem reversed_order_intertwine (v : F) (x : V p) :
    reverseRankWord p c v x = R (r173RotationInv (turn v)) x := by
    have h := (ordered_pair_inverse p c v x).2
    rw [rank_intertwine] at h
    have h' := congrArg (R (r173RotationInv (turn v))) h
    rw [r174AmbientRotation_inverse p _ _ _ (Radiative.frame p c) _ (turn_unit _)] at h'
    exact h'

def selectedReverse (x : V p) := reverseRankWord p c (LoadedContact.control p c x) x

theorem selected_reverse_intertwine (x : V p) : selectedReverse p c x = Radiative.undoContact p c x :=
    reversed_order_intertwine p c _ x

theorem both_orders_inverse (x : V p) :
    selectedReverse p c (selectedRankContact p c x) = x ∧
      selectedRankContact p c (selectedReverse p c x) = x := by
    rw [selected_rank_intertwine,selected_reverse_intertwine,selected_reverse_intertwine,selected_rank_intertwine]
    exact Radiative.contact_inverse p c x

theorem both_orders_same_energy (x : V p) :
    E p (selectedRankContact p c x) = E p x ∧ E p (selectedReverse p c x) = E p x := by
    constructor
    · unfold selectedRankContact
      exact common_energy p _ (rank_word_common p c _) x
    · rw [selected_reverse_intertwine]
      exact reverse_energy p c x

theorem both_orders_silent (x : V p) (h : I x = 𝟘) :
    selectedRankContact p c x = x ∧ selectedReverse p c x = x := by
    rw [selected_rank_intertwine,selected_reverse_intertwine]
    refine ⟨?_,reverse_silent p c x h⟩
    rw [Radiative.contact,LoadedContact.control,h,mul_zero,turn_zero,r174AmbientRotation_one]

theorem both_orders_inequivalent (q : V p) (hq : Exterior p c q) (r u t : F)
    (ht : u*t = 𝟙) (hr : 𝟘 < r) :
    let x := prepared p c q r u t
    H (selectedRankContact p c x) = r ∧ H (selectedReverse p c x) = -r ∧
      selectedRankContact p c x ≠ selectedReverse p c x := by
    dsimp only
    rw [selected_rank_intertwine,selected_reverse_intertwine]
    exact ⟨congrArg Prod.snd (signed_read p c q hq r u t ht).1,
      congrArg Prod.snd (reverse_read p c q hq r u t ht),orientation_ambiguity p c q hq r u t ht hr⟩

theorem common_pair_limit_impossible (q : V p) (hq : Exterior p c q) (r u t : F) (ht : u*t = 𝟙)
    (hr : 𝟘 < (r+r)*(r+r)) (U : TreeN → V p → V p) (hu : ∀ n, Common p (U n)) :
    let x := prepared p c q r u t
    let y := prepared p c q r u (-t)
    ¬ (OmegaHaarCompletionConverges p (fun n => U n x) (C x) ∧
       OmegaHaarCompletionConverges p (fun n => U n y) (C y)) := by
    dsimp only
    intro h
    let x := prepared p c q r u t
    let y := prepared p c q r u (-t)
    obtain ⟨ha,hb⟩ := signed_distances p c q hq r u t ht
    have hh := CompletionDynamics.distance_limit p (fun n => U n x) (fun n => U n y) (C x) (C y) h.1 h.2
    have he : (fun n => r73HaarSqDist p (U n x) (U n y)) = fun _ => r73HaarSqDist p x y := by
        funext n
        exact IsometricLimit.distance p (U n) (hu n) x y
    rw [he] at hh
    have hd := TreeR.limit_unique hh (omegaRealConverges_constant _)
    unfold r73HaarSqDist at hd
    change E p (D p (C x) (C y)) = E p (D p x y) at hd
    rw [ha,hb] at hd
    have hp := TreeR.add_lt_add_right ((t+t)*(t+t)) hr
    rw [zero_add,add_comm ((r+r)*(r+r)) ((t+t)*(t+t)),hd] at hp
    exact TreeR.lt_irrefl _ hp

theorem common_dark_exclusion (b : TreeN) (r u t : F) (ht : u*t = 𝟙) (hr : 𝟘 < r*r) (d : TreeN)
    (w : TreeN → List OmegaHaarAnchorIndex) (j : TreeN → TreeN)
    (hy : ConvergesTo (fun n => Radiative.occupation p c (p3exRunCuts p (w n) (LoadedContact.loaded p c r u)) (j n)) 𝟘) :
    let x := LoadedContact.pulse p c r u t d
    ConvergesTo (fun n => Radiative.occupation p c (Radiative.orbit p c b x (s (s d)+n)) (s n)) (r*r+t*t) ∧
      ¬ ConvergesTo (fun n => Radiative.occupation p c (p3exRunCuts p (w n) x) (j n)) (r*r+t*t) :=
    VanishingDark.no_reproduction p c b r u t ht hr d _ j (fun n => primitive_word p (w n)) hy

theorem common_cut_exclusion (q : V p) (hq : Exterior p c q) (r u t : F) (ht : u*t = 𝟙)
    (δ : F) (hδ : 𝟘 < δ) (e : F) (he : e+δ ≤ (r+r)*(r+r)) :
    let x := prepared p c q r u t
    let y := prepared p c q r u (-t)
    ∃ m, ∀ l, TreeN.PathLE m l → E p (InfiniteBlocks.trim p c (D p x y) l) ≤ (t+t)*(t+t) →
      ∀ (U : V p → V p), Common p U → ∀ z,
      E p (D p (omegaHaarCompletion_reminimize p z (U x)) (omegaHaarCompletion_reminimize p z (U y)))+e <
      E p (D p (C x) (C y)) := by
    dsimp only
    obtain ⟨_,hb⟩ := signed_distances p c q hq r u t ht
    obtain ⟨m,hm⟩ := PairBudget.fixed_pair p c δ (t+t) hδ (prepared p c q r u t) (prepared p c q r u (-t))
    refine ⟨m,fun l hl hi U hu z => ?_⟩
    rw [hb]
    have h := TreeR.add_lt_add_right e (hm l hl hi U hu z)
    rw [add_assoc,add_comm δ e] at h
    exact TreeR.lt_of_lt_of_le h (TreeR.add_le_add_left _ he)

end CNNA.IntrinsicContact
