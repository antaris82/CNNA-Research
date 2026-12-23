import WindowBooks
import WindowSpan

/-!
One fixed product-state update. Each detector sees only its local running
score of the CL-288 stream. The scores account for emissions already stored
in the collision register. They are bookkeeping coordinates, not two extra
energy stores. Current output depends on the score before the tick. The
new pulse becomes eligible on the following tick.
-/
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeSampling CNNA.PaperFNativeBinary CNNA.PaperFOutletLimit
open CNNA.PaperFSibling CNNA.PaperFEventWindow CNNA.OmegaTerminalDecision
open CNNA.JointStep
namespace CNNA.PaperEWindow
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "E" => omegaHaarCompletion_energy
local notation "J" => c109Half
local notation "U" => r173RotationOne
local notation "C" => r173RotationCoord
local notation "D" => r173RotationNorm
local notation "Ready" => ffDRPPhaseReady

structure Apparatus (p : N) where
  stream : JointStep.State
  L : F
  R : F
  bankL : H p
  bankR : H p

structure Setting where
  g : FFLateralSite
  i : FFLateralSite
  a : F
  d : F
  k : F
  j : F

/-- Two copies of the bank. The sites need not distinguish the copies. -/
def start (p : N) (t : Setting) : Apparatus p :=
  ⟨prepare U,𝟘,𝟘,Ready p t.g,Ready p t.i⟩

def tick (p : N) (t : Setting) (b : TreeN) (u : C) (v : Apparatus p) : Apparatus p :=
  let w := JointStep.step b u v.stream
  ⟨w,plus (w.stored o) + v.L,minus (w.stored o) + v.R,
   contact p t.g t.k (v.L + -t.a) v.bankL,
   contact p t.i t.j (v.R + -t.d) v.bankR⟩

def drive (p : N) (t : Setting) (b : TreeN) (u : C) : TreeN → Apparatus p
  | [] => start p t
  | _::n => tick p t b u (drive p t b u n)

theorem stream_book (p : N) (t : Setting) (b : TreeN) (u : C) (n : TreeN) :
    (drive p t b u n).stream = JointStep.run b u (prepare U) n ∧
    (drive p t b u n).L = book plus b u (prepare U) n ∧
    (drive p t b u n).R = book minus b u (prepare U) n := by
  induction n with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons h n ih =>
    cases h
    obtain ⟨hs,hl,hr⟩ := ih
    change JointStep.step b u (drive p t b u n).stream = _ ∧
      plus ((JointStep.step b u (drive p t b u n).stream).stored o) + (drive p t b u n).L = _ ∧
      minus ((JointStep.step b u (drive p t b u n).stream).stored o) + (drive p t b u n).R = _
    rw [hs,hl,hr]
    exact ⟨rfl,rfl,rfl⟩

theorem contact_energy (p : N) (g : FFLateralSite) (k x : F) (v : H p) :
    E p (contact p g k x v) = E p v := by
  rw [← omegaHaarCompletion_pair_self,contact_pair,omegaHaarCompletion_pair_self]

def totalWeight (p : N) (v : Apparatus p) :=
  D v.stream.x + (v.L + v.R) + (E p v.bankL + E p v.bankR)

/-- Weight in the incoming head is the only external term in a tick. -/
theorem tick_balance (p : N) (t : Setting) (b : TreeN) (u : C) (hu : r173RotationUnit u)
    (v : Apparatus p) :
    totalWeight p (tick p t b u v) = totalWeight p v + D (v.stream.inlet o) := by
  unfold totalWeight
  dsimp only [tick]
  rw [contact_energy,contact_energy,add_add_add_comm (plus _) v.L (minus _) v.R,
      JointStep.split,← add_assoc (D _) (D _) (v.L + v.R),one_tick_balance b u hu,
      add_right_comm _ (D (v.stream.inlet o)),add_right_comm _ (D (v.stream.inlet o))]

theorem drive_balance (p : N) (t : Setting) (b : TreeN) (u : C) (hu : r173RotationUnit u)
    (n : TreeN) :
    totalWeight p (drive p t b u n) = 𝟙 + ((𝟙+𝟙)+(𝟙+𝟙)) := by
  induction n with
  | nil =>
    change D U + (𝟘+𝟘) + (E p (Ready p t.g) + E p (Ready p t.i)) = _
    rw [show D U = 𝟙 from r173Rotation_one_unit,zero_add,add_zero,ready_energy,ready_energy]
  | cons h n ih =>
    cases h
    change totalWeight p (tick p t b u (drive p t b u n)) = _
    rw [tick_balance p t b u hu,ih,(stream_book p t b u n).1,
      quiet_run b u _ (quiet_prepare U) n o]
    change _ + (𝟘*𝟘 + (𝟘 : F)*𝟘) = _
    rw [zero_mul,zero_add,add_zero]

def series (p : N) (g : FFLateralSite) (a k : F) (f : TreeN → F) : TreeN → H p
  | [] => Ready p g
  | _::n => contact p g k (f n + -a) (series p g a k f n)

theorem series_step (p : N) (g : FFLateralSite) (a k : F) (f : TreeN → F) (n : TreeN) :
    series p g a k f (s n) = contact p g k (f n + -a) (series p g a k f n) := rfl

theorem series_model (p : N) (t : Setting) (b : TreeN) (u : C) (n : TreeN) :
    (drive p t b u n).bankL = series p t.g t.a t.k (book plus b u (prepare U)) n ∧
    (drive p t b u n).bankR = series p t.i t.d t.j (book minus b u (prepare U)) n := by
  induction n with
  | nil => exact ⟨rfl,rfl⟩
  | cons h n ih =>
    cases h
    change (tick p t b u (drive p t b u n)).bankL = _ ∧
      (tick p t b u (drive p t b u n)).bankR = _
    dsimp only [tick]
    rw [(stream_book p t b u n).2.1,(stream_book p t b u n).2.2,ih.1,ih.2]
    exact ⟨rfl,rfl⟩

end CNNA.PaperEWindow
