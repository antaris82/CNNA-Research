import Phase3_0271.WindowRelease
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEWindow
namespace CNNA.PaperEActivation
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "E" => omegaHaarCompletion_energy
local notation "B" => omegaHaarCompletion_pair
local notation "Ready" => ffDRPPhaseReady
local notation "Rec" => ffDRPPhaseRecord
local notation "Roll" => ffDRPPhaseReleaseRound
local notation "num" => (TreeR.natR : TreeN → F)
local notation "L" => TreeN.PathLE
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable (p : N) (g : FFLateralSite)

def mass : List (H p) → F
  | [] => 𝟘
  | v::xs => lamp p g v + mass xs

def cost : List (H p) → F
  | [] => 𝟘
  | v::xs => E p v + cost xs

def settledTape : List (H p) → Prop
  | [] => True
  | v::xs => (v = Ready p g ∨ ∃ a, v = Rec p g (s a)) ∧ settledTape xs

def shift (xs : List (H p)) := xs.map (Roll p g)

def fresh (P K Y : F) (xs : List (H p)) :=
  contact p g K (Y + -((mass p g xs+𝟙)*P)) (Ready p g)

def push (P K Y : F) (xs : List (H p)) :=
  fresh p g P K Y xs :: shift p g xs

def walk (P K : F) (Y : TreeN → F) : TreeN → List (H p)
  | [] => []
  | _::t => push p g P K (Y (s t)) (walk P K Y t)

def output (P K : F) (Y : TreeN → F) (t : TreeN) :=
  fresh p g P K (Y (s t)) (walk p g P K Y t)

def symbol (b : TreeN) : H p :=
  match b with
  | [] => Ready p g
  | _::_ => Rec p g u

theorem shift_cost (xs : List (H p)) : cost p (shift p g xs) = cost p xs := by
  induction xs with
  | nil => rfl
  | cons v xs ih =>
    change E p (Roll p g v) + cost p (shift p g xs) = E p v + cost p xs
    rw [ih,← omegaHaarCompletion_pair_self,ff_drp_phase_release_round_pair,
      omegaHaarCompletion_pair_self]

theorem fresh_cost (P K Y : F) (xs : List (H p)) :
    E p (fresh p g P K Y xs) = 𝟙+𝟙 := by
  rw [fresh,← omegaHaarCompletion_pair_self,contact_pair,ready_norm]

theorem tape_cost (P K : F) (Y : TreeN → F) (t : TreeN) :
    cost p (walk p g P K Y t) = num t * (𝟙+𝟙) := by
  induction t with
  | nil => exact (zero_mul _).symm
  | cons d t ih =>
    cases d
    change cost p (push p g P K (Y (s t)) (walk p g P K Y t)) = num (s t) * _
    rw [push,cost,shift_cost,ih,fresh_cost,← TreeN.add_one,TreeR.natR_add,
      TreeR.natR_one,right_distrib,one_mul,add_comm]

theorem advance {xs : List (H p)} (h : settledTape p g xs) :
    settledTape p g (shift p g xs) ∧ mass p g (shift p g xs) = mass p g xs := by
  induction xs with
  | nil => exact ⟨trivial,rfl⟩
  | cons v xs ih =>
    rw [settledTape] at h
    obtain ⟨hs,hm⟩ := ih h.2
    change settledTape p g (Roll p g v :: shift p g xs) ∧
      lamp p g (Roll p g v) + mass p g (shift p g xs) = lamp p g v + mass p g xs
    rw [hm,settledTape]
    rcases h.1 with h|⟨a,h⟩
    · rw [h,ff_drp_phase_release_round_ready]
      exact ⟨⟨Or.inl rfl,hs⟩,rfl⟩
    · rw [h,ff_drp_phase_release_round_old,lamp_record,lamp_record]
      exact ⟨⟨Or.inr ⟨s a,rfl⟩,hs⟩,rfl⟩

def At (P K : F) (Y : TreeN → F) (t m : TreeN) :=
  settledTape p g (walk p g P K Y t) ∧
  mass p g (walk p g P K Y t) = num m ∧ Y t ≤ (num m+𝟙)*P

variable {p g} {P K : F} {Y : TreeN → F} {t m b : TreeN}

theorem dark (hk : 𝟘 ≤ K) (h : At p g P K Y t m)
    (hy : Y (s t) ≤ (num m + 𝟙)*P) :
    output p g P K Y t = Ready p g ∧ At p g P K Y (s t) m := by
  have he : output p g P K Y t = Ready p g := by
    rw [output,fresh,h.2.1]
    apply contact_ready
    have hu := TreeR.add_le_add_right (-((num m+𝟙)*P)) hy
    rw [add_neg_cancel] at hu
    have hw := TreeR.mul_le_mul_of_nonneg_left hk hu
    rwa [mul_zero] at hw
  obtain ⟨hs,hm⟩ := advance p g h.1
  refine ⟨he,?_,?_,hy⟩
  · change settledTape p g (output p g P K Y t :: shift p g (walk p g P K Y t))
    rw [he,settledTape]
    exact ⟨Or.inl rfl,hs⟩
  · change lamp p g (output p g P K Y t) + mass p g (shift p g (walk p g P K Y t)) = _
    rw [he,lamp_ready,zero_add,hm,h.2.1]

theorem respond (hk : 𝟘 ≤ K) (h : At p g P K Y t m) (hb : b=o ∨ b=u)
    {r : F} (hy : Y (s t) = num (m+b)*P+r) (hr : r < P) (ha : 𝟙 ≤ K*r) :
    output p g P K Y t = symbol p g b ∧ At p g P K Y (s t) (m+b) := by
  have hu : Y (s t) ≤ (num (m+b)+𝟙)*P := by
    rw [hy,right_distrib,one_mul]
    exact TreeR.add_le_add_left _ (TreeR.le_of_lt hr)
  rcases hb with hb|hb
  · rw [hb,TreeN.add_zero] at hu ⊢
    exact dark hk h hu
  · rw [hb] at hy hu ⊢
    have he : output p g P K Y t = Rec p g u := by
      rw [output,fresh,h.2.1,hy,TreeR.natR_add,TreeR.natR_one,add_right_comm,
        add_neg_cancel,zero_add]
      exact contact_fire p g _ _ ha
    obtain ⟨hs,hm⟩ := advance p g h.1
    refine ⟨he,?_,?_,hu⟩
    · change settledTape p g (output p g P K Y t :: shift p g (walk p g P K Y t))
      rw [he,settledTape]
      exact ⟨Or.inr ⟨o,rfl⟩,hs⟩
    · change lamp p g (output p g P K Y t) + mass p g (shift p g (walk p g P K Y t)) = _
      rw [he,lamp_record,hm,h.2.1,TreeR.natR_add,TreeR.natR_one,add_comm]

end CNNA.PaperEActivation
