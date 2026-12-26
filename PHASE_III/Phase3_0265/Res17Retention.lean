import Phase3_0265.Res17Infinite
import Phase3_0265.Res17Neighbourhood
import Phase3_0265.SingleWorld

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent (mode)
open CNNA.SixArm (Site)
open CNNA.ClosedReturn
open CNNA.LoadedContact (control feed stationary)
open CNNA.ContactTreeN (turn_unit)

namespace CNNA.Radiative

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
set_option maxHeartbeats 320000
set_option maxRecDepth 4096
variable (p : N) (c : Site) (b : TreeN)
local notation "L" => mode p c.g.first c.l o
local notation "Y" => ffLateralOut p c.g.second
local notation "T" => round p c.toPorts b
local notation "U" => UnaryPath.iterate T
local notation "X" => activeEnergy p c.toPorts
local notation "I" => slot p c.toPorts
local notation "H" => bank p c.toPorts
local notation "O" => orbit p c b
local notation "P" => contact p c
local notation "G" => step p c b
local notation "R" => fresh p c.toPorts
local notation "J" => occupation p c
local notation "W" => ffLateralIn p c.g.second
local notation "Q" => LoadedContact.pulse p c
local notation "A" => omegaHaarCompletion_add
local notation "M" => omegaHaarCompletion_reminimize
local notation "D" => FullReturn.inletCut c.toPorts
local notation "Z" => omegaHaarCompletion_zero
local infix:50 " ≤ₚ " => TreeN.PathLE
local infix:50 " <ₚ " => TreeN.PathLT

local notation "E" => omegaHaarCompletion_energy
local notation "Y₊" => extend p c
local notation "g" => ClockInlet.inlet c.g.second
local notation "𝓛" => ClockCharge.levelSum p g
local notation "𝓦" => ClockCharge.occupation p g
local notation "C" => record p c.toPorts
local notation "𝓘" => TailLedger.incoming p c.toPorts b

theorem pulse_init (r u t : F) (z : V p) (d l : TreeN) :
    let x := Y₊ (Q r u t d) z l
    stock p c x = r*r ∧ I x = 𝟘 := by
    obtain ⟨hl,hh,hc⟩ := (extend_before p c (Q r u t d) z l).1
    have hu : B p (cl104U p c.g.first c.k) (W d) = 𝟘 :=
        cl104_gUW p c.g.second c.k c.li d
    have hr : B p (ffLateralOut p c.g.first (s o)) (W d) = 𝟘 :=
        ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.g.first.out c.g.secondIn
            (fun h => c.g.outIn (congrArg Child.idx h)) (s o) d
    obtain ⟨hb,hy,_⟩ := RadiativeBound.at_rest p c r u
    have hi := LoadedContact.initialized p c r u t d
    have hd : B p L (Q r u t d) = r := congrArg Prod.fst hi.1
    intro x
    refine ⟨?_,?_⟩
    · unfold x stock activeEnergy
      rw [hl,hh,hc,hd]
      unfold bank at hb ⊢
      unfold record at hy ⊢
      rw [LoadedContact.pulse,omegaHaarCompletion_pair_add_right,
          omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
          omegaHaarCompletion_pair_scale_right,hu,hr,hb,hy,mul_zero,
          add_zero,zero_mul,add_zero,add_zero]
    · exact ((extend_before p c (Q r u t d) z l).2.2 o
          (TreeN.lt_succ_of_le (TreeN.zero_le _))).trans hi.2.2

theorem live_budget (r u t : F) (z : V p) (d l : TreeN) (hd : d <ₚ l) (n : TreeN) :
    let x := Y₊ (Q r u t d) z l
    stock p c (O x n) + J (O x n) n ≤ r*r+t*t+E p (M p (D l) z) := by
    intro x
    let v := Y₊ (Q 𝟘 𝟘 t d) z l
    have hv : E p v = t*t+E p (M p (D l) z) := by
        have hh := extended_energy p c b 𝟘 𝟘 t z d l hd o
        rw [zero_mul,zero_add,zero_add] at hh
        exact hh
    have he : x = A p (LoadedContact.loaded p c r u) v := by
        apply omegaHaarCompletion_pair_ext p
        intro w
        simp only [x,v,extend,LoadedContact.pulse,LoadedContact.loaded,omegaHaarCompletion_scale_zero,
            omegaHaarCompletion_zero_add,omegaHaarCompletion_pair_add_right,add_assoc]
    have hs : 𝓘 x n ≤ E p v := by
        rw [he,RadiativeBound.no_feed]
        cases n with
        | nil => exact omegaHaarCompletion_energy_nonneg p v
        | cons a m =>
            cases a
            have hi : I v = 𝟘 := (pulse_init p c 𝟘 𝟘 t z d l).2
            change 𝓘 v (s m) ≤ _
            rw [ClockInlet.supply,hi,zero_mul,zero_add]
            obtain ⟨ha,hb⟩ := ClockCharge.release_budget p g v m
            exact TreeR.le_trans ha hb
    have hx : stock p c x = r*r := (pulse_init p c r u t z d l).1
    rw [all_inputs,hx,add_assoc (r*r),← hv]
    exact TreeR.add_le_add_left _ hs

theorem balance_order (a y v q z e : F) (hy : y+q ≤ v+e) (ha : a+v ≤ q+z) :
    a+y ≤ z+e := by
    have hu := TreeR.add_le_add_right e ha
    have hv := TreeR.add_le_add_left a hy
    rw [← add_assoc a y q,← add_assoc a v e] at hv
    have hw := TreeR.le_trans hv hu
    rw [add_assoc q z e,add_comm q (z+e)] at hw
    have hm := TreeR.add_le_add_right (-q) hw
    rw [add_assoc (a+y) q (-q),add_assoc (z+e) q (-q),add_neg_cancel,add_zero,add_zero] at hm
    exact hm

theorem protected_balance (r u t : F) (z : V p) (d l : TreeN) (hd : d <ₚ l) (h j k : TreeN)
    (hs : let x := Y₊ (Q r u t d) z l
          J (O x (h+j)) j + (r*r+t*t) ≤ J (O x (h+j)) (h+j) + ofQ (eps k)) :
    let x := Y₊ (Q r u t d) z l
    stock p c (O x (h+j)) + J (O x (h+j)) j ≤ E p (M p (D l) z) + ofQ (eps k) := by
    intro x
    exact balance_order (stock p c (O x (h+j))) (J (O x (h+j)) j)
        (J (O x (h+j)) (h+j)) (r*r+t*t) (E p (M p (D l) z)) (ofQ (eps k))
        hs (live_budget p c b r u t z d l hd (h+j))

theorem retention (r u t : F) (hu : u*t = 𝟙) (d k : TreeN) :
    ∃ n : TreeN, ∀ z : V p, ∀ l : TreeN, d <ₚ l →
        let x := Y₊ (Q r u t d) z l
        let h := s (s d)+n
        equalPrefix p c x (Q r u t d) h → ∀ j,
        stock p c (O x (h+j)) + J (O x (h+j)) j ≤ E p (M p (D l) z) + ofQ (eps k) := by
    obtain ⟨n,hn⟩ := full_shield p c b r u t hu d k
    refine ⟨n,?_⟩
    intro z l hd x h he j
    exact protected_balance p c b r u t z d l hd h j k (hn x he j)

theorem infinite_retention (r u t : F) (hu : u*t = 𝟙) (d : TreeN) :
    ∃ z : V p, ∀ k : TreeN, ∃ n : TreeN, ∀ a : TreeN, ∃ l : TreeN, d <ₚ l ∧
        let x := Y₊ (Q r u t d) z l
        let h := s (s d)+n
        E p (M p (D l) z) ≤ ofQ (eps a) ∧
        (∀ i, E p (O x i) = r*r+u*u+t*t + E p (M p (D l) z)) ∧
        equalPrefix p c x (Q r u t d) h ∧
        (∀ j, l ≤ₚ j → I (O x (s j)) = B p (W j) z) ∧
        (∀ q : F, ∃ i, ∀ m, i ≤ₚ m → q < 𝓛 m x) ∧
        ∀ j, (J (O x (h+j)) j + (r*r+t*t) ≤ J (O x (h+j)) (h+j) + ofQ (eps k)) ∧
            stock p c (O x (h+j)) + J (O x (h+j)) j ≤ ofQ (eps a) + ofQ (eps k) := by
    obtain ⟨z,hz⟩ := infinite_discharge p c b r u t hu d
    refine ⟨z,?_⟩
    intro k
    obtain ⟨n,hn⟩ := hz k
    refine ⟨n,?_⟩
    intro a
    obtain ⟨l,hd,he,hb,hp,hi,hg,hs⟩ := hn a
    refine ⟨l,hd,he,hb,hp,hi,hg,?_⟩
    intro j
    exact ⟨hs j,TreeR.le_trans (protected_balance p c b r u t z d l hd _ j k (hs j))
        (TreeR.add_le_add_right _ he)⟩

end CNNA.Radiative
