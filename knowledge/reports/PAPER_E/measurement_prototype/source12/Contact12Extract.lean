import Contact12Budget
import Contact12Read
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEFront (travel)
open CNNA.PaperEWindow CNNA.PaperEPrototype CNNA.PaperESource
open CNNA.SixArm (inlet tape bank Site)
open CNNA.PaperESync (prior prior_succ)
namespace CNNA.PaperETrigger.Live
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "V" => ffDRPPhaseReady
local notation "R" => ffDRPPhaseRecord
local notation "L" => TreeN.PathLE
local notation "lt" => TreeN.PathLT
local notation "C" => r173RotationCoord
local notation "S" => r179ComplexScale
local notation "D" => r173RotationNorm
local notation "M" => r173RotationMul
local notation "O" => ffFoilAdjacentCoord o
local notation "A" => omegaHaarCompletion_add
local notation "W" => omegaHaarCompletion_scale
local notation "num" => (TreeR.natR : TreeN → F)
set_option maxHeartbeats 480000
set_option maxRecDepth 8192

variable {p : N} {c : Site} (m : Machine p c) (g : FFLateralSite) (K : F)

variable (q : C) (b : TreeN → Bool) (n : TreeN)

open CNNA.PaperETrain
local notation "X" => Monitor p (H p)

def flagAt (x : X) (j : TreeN) := lamp p g (atAge p g x.past j)
def clean (x : X) : TreeN → TreeN → Prop
  | [],_ => True
  | _::k,a => IsFlag (flagAt g x a) ∧ clean x k (s a)

def extract (c : Site) (x : X) : (k a : TreeN) → clean g x k a → List C
  | [],_,_ => []
  | _::k,a,h =>
    let zs := extract c x k (s a) h.2
    if (readFlag (flagAt g x a) h.1).1 then zs ++ rows p (tape p c x.data a) else zs

theorem readable (hc : 𝟙 ≤ K*capacity q) {k a : TreeN} (ht : L (k+a) n) :
    clean g (actual m g K q b n (k+a)) k a := by
  induction k generalizing a with
  | nil => exact True.intro
  | cons j k ih =>
    cases j
    change L (s k+a) n at ht
    change IsFlag (lamp p g (atAge p g (actual m g K q b n (s k+a)).past a)) ∧
      clean g (actual m g K q b n (s k+a)) k (s a)
    constructor
    · rw [(tracks m g K q b n hc ht).1]
      cases b k
      · exact Or.inl rfl
      exact Or.inr rfl
    rw [TreeN.succ_add,← TreeN.add_succ] at ht ⊢
    exact ih ht

theorem restore (hc : 𝟙 ≤ K*capacity q) {k a : TreeN} (ht : L (k+a) n)
    (h : clean g (actual m g K q b n (k+a)) k a) :
    extract g c (actual m g K q b n (k+a)) k a h = program p q (prior b k) := by
  induction k generalizing a with
  | nil => rfl
  | cons j k ih =>
    cases j
    change L (s k+a) n at ht
    let x := actual m g K q b n (s k+a)
    have hbit := forced _ (readFlag (flagAt g x a) h.1).2 (b k) (tracks m g K q b n hc ht).1
    have old : ∀ h' : clean g (actual m g K q b n (s k+a)) k (s a),
          extract g c (actual m g K q b n (s k+a)) k (s a) h' = program p q (prior b k) := by
      rw [TreeN.succ_add,← TreeN.add_succ] at ht ⊢
      exact ih ht
    change (if (readFlag (flagAt g x a) h.1).1 then
        extract g c x k (s a) h.2 ++ rows p (tape p c x.data a)
      else extract g c x k (s a) h.2) = program p q (prior b (s k))
    have hh := old h.2
    have hz : tape p c x.data a = if b k then turn q (prior b k) else (𝟘,𝟘) :=
      (tracks m g K q b n hc ht).2
    change extract g c x k (s a) h.2 = _ at hh
    rw [hbit,hz,hh,prior_succ]
    cases b k <;> rfl

theorem complete (hc : 𝟙 ≤ K*capacity q) :
    let x := actual m g K q b n n
    ∃ h : clean g x n o, extract g c x n o h = program p q (prior b n) := by
  have hh : L (n+o) n := by rw [TreeN.add_zero]; exact TreeN.le_refl _
  have aux : ∃ h : clean g (actual m g K q b n (n+o)) n o,
      extract g c (actual m g K q b n (n+o)) n o h = program p q (prior b n) :=
    ⟨readable m g K q b n hc hh,restore m g K q b n hc hh _⟩
  rwa [TreeN.add_zero] at aux

end CNNA.PaperETrigger.Live
