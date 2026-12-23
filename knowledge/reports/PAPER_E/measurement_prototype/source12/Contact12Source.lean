import Contact12Store
import Rot12Source

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEFront (travel)
open CNNA.PaperEWindow CNNA.PaperEPrototype CNNA.PaperESource
open CNNA.SixArm (inlet tape Site)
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
local notation "lt" => TreeN.PathLT
local notation "C" => r173RotationCoord
local notation "S" => r179ComplexScale
local notation "D" => r173RotationNorm
set_option maxHeartbeats 420000
set_option maxRecDepth 8192

variable {p : N} {c : Site} (r : Machine p c) (g : FFLateralSite) (K : F) (q : C) (n : TreeN)

def sense (p : N) (c : Site) (x : H p) := capacity (inlet p c x o)

def history (h : TreeN) := watch p g (step r) (sense p c) K (start r q n) h

theorem iterates (k : TreeN) : travel (step r) (start r q n) k = run r q n k := by
  induction k with
  | nil => rfl
  | cons j k ih => exact congrArg (step r) ih

theorem source_state (h k : TreeN) : (history r g K q n h k).data = run r q n k :=
  (unaltered g (step r) (sense p c) K p (start r q n) h k).trans (iterates r q n k)

theorem closed_cost (h k : TreeN) :
    E p (history r g K q n h k).data + CNNA.PaperETrigger.balance (history r g K q n h k) =
    E p (start r q n) + TreeR.natR h*(𝟙+𝟙) := by
  have e : E p (run r q n k) = E p (start r q n) := by
    induction k with
    | nil => rfl
    | cons j k ih =>
      change E p (step r (run r q n k)) = _
      rw [← omegaHaarCompletion_pair_self,step_pair,omegaHaarCompletion_pair_self,ih]
  rw [source_state,e,history,stored_cost]

theorem driven {k : TreeN} (hk : lt k n) :
    sense p c (travel (step r) (start r q n) k) = capacity q := by
  rw [iterates,sense,present r q hk]
  change c109Half*((-(turn q k).1)*(-(turn q k).1)+(-(turn q k).2)*(-(turn q k).2)) = _
  rw [neg_mul,mul_neg,neg_neg,neg_mul,mul_neg,neg_neg]
  exact congrArg (fun z => c109Half*z) (turn_norm q k)

theorem spent {k : TreeN} (hk : L n k) :
    sense p c (travel (step r) (start r q n) k) = 𝟘 := by
  rw [iterates,sense,absent r q hk]
  change c109Half*(𝟘*𝟘+𝟘*𝟘) = 𝟘
  rw [zero_mul,zero_add,mul_zero]

def light (h k a : TreeN) :=
  lamp p g (atAge p g (history r g K q n h (s k+a)).past a)

theorem registered (hi : 𝟙 ≤ K*capacity q) {h k a : TreeN} (ht : L (s k+a) h) (hk : lt k n) :
    atAge p g (history r g K q n h (s k+a)).past a = R p g (s a) ∧
    light r g K q n h k a = 𝟙 := by
  have hh := bright g (step r) (sense p c) K p (start r q n) ht (by rwa [driven r q n hk])
  exact ⟨hh,(congrArg (lamp p g) hh).trans (lamp_record p g _)⟩

theorem quiet {h k a : TreeN} (ht : L (s k+a) h) (hk : L n k) :
    atAge p g (history r g K q n h (s k+a)).past a = V p g ∧
    light r g K q n h k a = 𝟘 := by
  have hh := dark g (step r) (sense p c) K p (start r q n) ht
    (by rw [spent r q n hk,mul_zero]; exact TreeR.le_refl _)
  exact ⟨hh,(congrArg (lamp p g) hh).trans (lamp_ready p g)⟩

theorem signal_iff (hi : 𝟙 ≤ K*capacity q) {h k a : TreeN} (ht : L (s k+a) h) :
    light r g K q n h k a = 𝟙 ↔ lt k n := by
  refine ⟨fun on => ?_,fun hk => (registered r g K q n hi ht hk).2⟩
  rcases TreeN.le_or_lt n k with he|he
  · rw [(quiet r g K q n ht he).2] at on
    exact False.elim (TreeR.lt_irrefl _ (on ▸ (TreeR.zero_lt_one (K:=QStar))))
  exact he

theorem delayed_row (k a : TreeN) :
    tape p c (run r q n (s k+a)) a = pulse r q n k := by
  induction a with
  | nil =>
    change tape p c (run r q n (s k+o)) o = _
    rw [TreeN.add_zero]; rfl
  | cons j a ih =>
    cases j
    change tape p c (run r q n (s k+s a)) (s a) = _
    rw [TreeN.add_succ,run_succ,kept,ih]

def forward (p : N) (c : Site) (g : FFLateralSite) (x : Monitor p (H p)) (a : TreeN) :=
  S (lamp p g (atAge p g x.past a)) (tape p c x.data a)

def dump (p : N) (c : Site) (g : FFLateralSite) (x : Monitor p (H p)) (a : TreeN) :=
  S (𝟙 + -lamp p g (atAge p g x.past a)) (tape p c x.data a)

theorem split_rows (hi : 𝟙 ≤ K*capacity q) {h k a : TreeN} (ht : L (s k+a) h) :
    let x := history r g K q n h (s k+a)
    (lt k n ∧ forward p c g x a = turn q k ∧ dump p c g x a = (𝟘,𝟘)) ∨
    (L n k ∧ forward p c g x a = (𝟘,𝟘) ∧ dump p c g x a = pulse r q n k) := by
  dsimp only [forward,dump]
  rw [source_state,delayed_row]
  rcases TreeN.le_or_lt n k with he|he
  · right
    rw [(quiet r g K q n ht he).1,lamp_ready,neg_zero,add_zero]
    exact ⟨he,Prod.ext (zero_mul _) (zero_mul _),Prod.ext (one_mul _) (one_mul _)⟩
  left
  rw [(registered r g K q n hi ht he).1,lamp_record,add_neg_cancel,emitted r q he]
  exact ⟨he,Prod.ext (one_mul _) (one_mul _),Prod.ext (zero_mul _) (zero_mul _)⟩

theorem routed_cost (hi : 𝟙 ≤ K*capacity q) {h k a : TreeN} (ht : L (s k+a) h) :
    let x := history r g K q n h (s k+a)
    D (forward p c g x a) + D (dump p c g x a) = D (tape p c x.data a) := by
  have hz : D (𝟘,𝟘) = 𝟘 := by change 𝟘*𝟘+𝟘*𝟘=𝟘; rw [zero_mul,zero_add]
  dsimp only
  rw [source_state,delayed_row]
  rcases split_rows r g K q n hi ht with ⟨he,hf,hd⟩|⟨_,hf,hd⟩
  · rw [hf,hd,hz,add_zero,emitted r q he]
  rw [hf,hd,hz,zero_add]

end CNNA.PaperETrigger
