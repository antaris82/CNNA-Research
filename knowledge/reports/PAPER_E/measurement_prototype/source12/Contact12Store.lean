import FiniteBench

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEFront (travel)
open CNNA.PaperEWindow CNNA.PaperEActivation
namespace CNNA.PaperETrigger
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "E" => omegaHaarCompletion_energy
local notation "B" => omegaHaarCompletion_pair
local notation "V" => ffDRPPhaseReady
local notation "R" => ffDRPPhaseRecord
local notation "L" => TreeN.PathLE
local notation "num" => (TreeR.natR : TreeN → F)
set_option maxHeartbeats 420000
set_option maxRecDepth 8192

structure Monitor (p : N) (X : Type) where
  data : X
  past : List (H p)
  free : List (H p)

variable {p : N} {X : Type} (g : FFLateralSite) (U : X → X) (y : X → F) (K : F)

def load (p : N) (g : FFLateralSite) : TreeN → List (H p)
  | [] => []
  | _::r => V p g :: load p g r

def fire (m : Monitor p X) : Monitor p X :=
  match m.free with
  | [] => ⟨U m.data,m.past,[]⟩
  | v::xs => ⟨U m.data,contact p g K (y m.data) v :: shift p g m.past,xs⟩

def watch (p : N) (g : FFLateralSite) (U : X → X) (y : X → F) (K : F)
    (x : X) (h : TreeN) := travel (fire (p:=p) g U y K) ⟨x,[],load p g h⟩

def balance (m : Monitor p X) := cost p m.past + cost p m.free

theorem charge (m : Monitor p X) :
    balance (fire g U y K m) = balance m := by
  rcases m with ⟨x,xs,_|⟨v,vs⟩⟩
  · rfl
  · simp only [balance,fire,cost,shift_cost,← omegaHaarCompletion_pair_self,contact_pair]
    rw [add_assoc,add_left_comm]

theorem stored_cost (p : N) (x : X) (h t : TreeN) :
    balance (watch p g U y K x h t) = num h*(𝟙+𝟙) := by
  induction t with
  | nil =>
    change 𝟘 + cost p (load p g h) = _
    rw [zero_add]
    induction h with
    | nil => exact (zero_mul _).symm
    | cons j h ih =>
      cases j
      change E p (V p g) + cost p (load p g h) = num (s h)*(𝟙+𝟙)
      rw [ready_energy,ih,← TreeN.add_one,TreeR.natR_add,TreeR.natR_one,right_distrib,one_mul,add_comm]
  | cons j t ih =>
    cases j
    exact (charge g U y K _).trans ih

theorem unaltered (p : N) (x : X) (h t : TreeN) :
    (watch p g U y K x h t).data = travel U x t := by
  induction t with
  | nil => rfl
  | cons j t ih =>
    cases j
    change (fire g U y K (watch p g U y K x h t)).data = U (travel U x t)
    rw [← ih]
    generalize watch p g U y K x h t = m
    cases m with
    | mk x a b => cases b <;> rfl

theorem remains (p : N) (x : X) (t r : TreeN) :
    (watch p g U y K x (t+r) t).free = load p g r := by
  induction t generalizing r with
  | nil => rfl
  | cons j t ih =>
    cases j
    change (fire g U y K (watch p g U y K x (s t+r) t)).free = _
    rw [TreeN.succ_add,← TreeN.add_succ,fire,ih]
    rfl

def atAge (p : N) (g : FFLateralSite) : List (H p) → TreeN → H p
  | [],_ => V p g
  | x::_,[] => x
  | _::xs,_::k => atAge p g xs k

theorem move (xs : List (H p)) (a : TreeN) :
    atAge p g (shift p g xs) a = ffDRPPhaseReleaseRound p g (atAge p g xs a) := by
  induction xs generalizing a with
  | nil => exact (ff_drp_phase_release_round_ready p g).symm
  | cons z zs ih =>
    cases a with
    | nil => rfl
    | cons _ a => exact ih a

def sample (p : N) (g : FFLateralSite) (U : X → X) (y : X → F) (K : F)
    (x : X) (h t a : TreeN) := atAge p g (watch p g U y K x h (s t+a)).past a

theorem memory (p : N) (x : X) {h t a : TreeN} (ht : L (s t + a) h) :
    sample p g U y K x h t a = travel (ffDRPPhaseReleaseRound p g)
      (contact p g K (y (travel U x t)) (V p g)) a := by
  induction a with
  | nil =>
    obtain ⟨r,hr⟩ := TreeN.exists_of_le ht
    change h = s t + o + r at hr
    rw [TreeN.add_zero,TreeN.succ_add,← TreeN.add_succ] at hr
    change sample p g U y K x h t o = _
    unfold sample
    rw [hr,TreeN.add_zero]
    change atAge p g (fire g U y K (watch p g U y K x (t+s r) t)).past o = _
    rw [fire,remains,unaltered]
    rfl
  | cons j a ih =>
    cases j
    change L (s t+s a) h at ht
    rw [TreeN.add_succ] at ht
    have le := TreeN.le_trans (TreeN.le_succ _) ht
    have eq := ih le
    change sample p g U y K x h t (s a) = _
    unfold sample at eq ⊢
    rw [TreeN.add_succ]
    obtain ⟨r,hr⟩ := TreeN.exists_of_le ht
    rw [TreeN.succ_add,← TreeN.add_succ] at hr
    rw [hr] at eq ⊢
    change atAge p g (fire g U y K (watch p g U y K x (s t+a+s r) (s t+a))).past (s a) = _
    rw [fire,remains]
    exact (move g _ a).trans (congrArg (ffDRPPhaseReleaseRound p g) eq)

theorem bright (p : N) (x : X) {h t a : TreeN} (ht : L (s t+a) h)
    (hit : 𝟙 ≤ K*y (travel U x t)) :
    sample p g U y K x h t a = R p g (s a) := by
  rw [memory g U y K p x ht,contact_fire p g K _ hit]
  clear ht
  induction a with
  | nil => rfl
  | cons j a ih =>
    cases j
    exact (congrArg (ffDRPPhaseReleaseRound p g) ih).trans (ff_drp_phase_release_round_old p g _)

theorem dark (p : N) (x : X) {h t a : TreeN} (ht : L (s t+a) h)
    (off : K*y (travel U x t) ≤ 𝟘) :
    sample p g U y K x h t a = V p g := by
  rw [memory g U y K p x ht,contact_ready p g K _ off]
  clear ht
  induction a with
  | nil => rfl
  | cons j a ih =>
    cases j
    exact (congrArg (ffDRPPhaseReleaseRound p g) ih).trans (ff_drp_phase_release_round_ready p g)

theorem cross_defect (p : N) (x z : X) (on₁ : 𝟙 ≤ K*y x) (off₁ : K*y z ≤ 𝟘) :
    B p (V p g) (V p g) = 𝟙+𝟙 ∧
    B p (contact p g K (y z) (V p g)) (contact p g K (y x) (V p g)) = 𝟘 := by
  rw [contact_ready p g K _ off₁,contact_fire p g K _ on₁]
  exact ⟨ready_norm p g,ready_record p g _⟩

end CNNA.PaperETrigger
