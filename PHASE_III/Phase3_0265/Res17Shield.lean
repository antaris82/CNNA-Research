import Phase3_0265.Res17Prefix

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
local notation "Q" => LoadedContact.pulse p c
local infix:50 " ≤ₚ " => TreeN.PathLE

theorem protected_strip (x y : V p) (h : TreeN) (he : equalPrefix p c x y h) (j : TreeN) :
    J (O x (h+j)) (h+j) = J (O x (h+j)) j + J (O y h) h := by
    induction j with
    | nil =>
        change J (O x (h+o)) (h+o) = 𝟘 + J (O y h) h
        rw [TreeN.add_zero,zero_add,(prefix_agreement p c b x y h he).2]
    | cons a j ih =>
        cases a
        change J (O x (h+s j)) (h+s j) = J (O x (h+s j)) (s j) + J (O y h) h
        rw [TreeN.add_succ,orbit_succ,write,write,ih,add_right_comm]

theorem longer_strip (x : V p) {n m : TreeN} (hn : n ≤ₚ m) : J x n ≤ J x m := by
    obtain ⟨i,rfl⟩ := TreeN.exists_of_le hn
    clear hn
    induction i with
    | nil =>
        change J x n ≤ J x (n+o)
        rw [TreeN.add_zero]
        exact TreeR.le_refl _
    | cons a i ih =>
        cases a
        change J x n ≤ J x (n+s i)
        rw [TreeN.add_succ]
        change J x n ≤ J x (n+i) + B p (Y (s (n+i))) x * B p (Y (s (n+i))) x
        have hh := TreeR.add_le_add_left (J x (n+i)) (c109_mul_self_nonneg (B p (Y (s (n+i))) x))
        rw [add_zero] at hh
        exact TreeR.le_trans ih hh

theorem tail_shield (r u t : F) (d k : TreeN) :
    let a := r173RotationMul (ContactTreeN.turn (u*t)) (r,𝟘)
    ∃ n : TreeN, ∀ x : V p, let h := s (s d)+n
        equalPrefix p c x (Q r u t d) h → ∀ j : TreeN,
        J (O x (h+j)) j + (a.2*a.2+t*t) ≤ J (O x (h+j)) (h+j) + ofQ (eps k) := by
    obtain ⟨n,hn⟩ := emitted_limit p c b r u t d k
    refine ⟨n,?_⟩
    intro x h he j
    rw [protected_strip p c b x _ h he j,add_assoc (J (O x (h+j)) j)]
    have hm : s n ≤ₚ s (s d)+n := by
        rw [TreeN.succ_add,← TreeN.add_succ]
        exact TreeN.le_add_left _ _
    have hw := longer_strip p c (O (Q r u t d) h) hm
    exact TreeR.add_le_add_left _ (TreeR.le_trans (hn n (TreeN.le_refl _)).2
        (TreeR.add_le_add_right _ hw))

theorem full_shield (r u t : F) (hu : u*t = 𝟙) (d k : TreeN) :
    ∃ n : TreeN, ∀ x : V p, let h := s (s d)+n
        equalPrefix p c x (Q r u t d) h → ∀ j : TreeN,
        J (O x (h+j)) j + (r*r+t*t) ≤ J (O x (h+j)) (h+j) + ofQ (eps k) := by
    have ha : r173RotationMul (ContactTreeN.turn (u*t)) (r,𝟘) = (𝟘,r) := by
        rw [hu,ContactTreeN.turn_one]
        change (𝟘*r + -(𝟙*𝟘),𝟙*r+𝟘*𝟘) = _
        rw [zero_mul,one_mul,one_mul,zero_mul,neg_zero,add_zero,add_zero]
    have hh := tail_shield p c b r u t d k
    dsimp only at hh
    rwa [ha] at hh

end CNNA.Radiative
