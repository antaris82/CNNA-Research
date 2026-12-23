import Link13Divider
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEFront (travel)
open CNNA.PaperEWindow CNNA.PaperEPrototype CNNA.PaperESource CNNA.PaperETrigger
open CNNA.PaperETemporal LocalStar.Rootless.PortBridge CNNA.PaperELimit
open CNNA.SixArm (inlet tape bank Site)
open CNNA.PaperESync (prior prior_succ)
open CNNA.PaperELagCoding (cut)
namespace CNNA.PaperELink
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
local notation "D" => r173RotationNorm
local notation "A" => omegaHaarCompletion_add
local notation "W" => omegaHaarCompletion_scale
local notation "X" => ffBufferRead apparatus.node apparatus.arity apparatus.out
local notation "Y" => ffRecordForeign apparatus u
local notation "U" => r173RotationOne
local notation "num" => (TreeR.natR : TreeN → F)
set_option maxHeartbeats 480000
set_option maxRecDepth 8192

open CNNA.PaperEPilot
open CNNA.PaperETrigger.Live (readFlag forced clean flagAt IsFlag bench identity_run)
open CNNA.PaperESync (Accepted)
open CNNA.PaperEClock (Setup period span span_eq paced adjust fixed_span coverage Scheduled)
open CNNA.PaperEHerald (lead distance ordinal aligned)
open CNNA.PaperEPadding (gaps)
local notation "four" => s (s (s u))
local notation "fiveN" => CNNA.PaperEPrototype.five
local notation "Mx" => TreeN.maxN

section
variable {α : Type} (f : α → α) (z : α) (d : TreeN)

def shiftOnce (x : TreeN → α) : TreeN → α
  | [] => f (x d)
  | _::j => if L (s j) d then x j else z

def single (v : α) (i j : TreeN) := if j = i then v else z

theorem transit (hz : f z = z) (v : α) {j : TreeN} (hj : lt j d) :
    shiftOnce f z d (single z v j) = single z v (s j) := by
  funext a
  cases a with
  | nil =>
    have hne : d ≠ j := fun e => TreeN.lt_irrefl _ (e ▸ hj)
    change f (if d = j then v else z) = z
    rw [ite_eq_right hne,hz]
  | cons h a =>
    cases h
    change (if L (s a) d then single z v j a else z) = (if s a = s j then v else z)
    by_cases h : a = j
    · rw [h,ite_eq_left (TreeN.succ_le_of_lt hj),single,ite_eq_left rfl,ite_eq_left rfl]
    have ne : s a ≠ s j := fun e => h (List.cons.inj e).2
    rw [ite_eq_right ne,single,ite_eq_right h,ite_self]

theorem passage (v : α) :
    shiftOnce f z d (single z v d) = single z (f v) o := by
  funext a
  cases a with
  | nil =>
    change f (single z v d d) = single z (f v) o o
    rw [single,single,ite_eq_left rfl,ite_eq_left rfl]
  | cons h a =>
    cases h
    change (if L (s a) d then single z v d a else z) = z
    split
    · rename_i h
      rw [single,ite_eq_right (fun e : a = d => TreeN.not_lt_of_le (show L d a from e ▸ TreeN.le_refl _) (TreeN.lt_of_succ_le h))]
    rfl

theorem plus (v : α) (i j : TreeN) :
    travel f v (i+j) = travel f (travel f v i) j := by
  induction j with
  | nil => change travel f v (i+o) = _; rw [TreeN.add_zero]; rfl
  | cons h j ih =>
    cases h
    change travel f v (i+s j) = _
    rw [TreeN.add_succ]
    exact congrArg f ih

theorem part (hz : f z = z) (v : α) {j : TreeN} (hj : L j d) :
    travel (shiftOnce f z d) (single z v o) j = single z v j := by
  induction j with
  | nil => rfl
  | cons h j ih =>
    cases h
    exact (congrArg (shiftOnce f z d) (ih (TreeN.le_trans (TreeN.le_succ _) hj))).trans
      (transit f z d hz v (TreeN.lt_of_succ_le hj))

theorem cycle_steps (hz : f z = z) (v : α) (k : TreeN) :
    travel (shiftOnce f z d) (single z v o) (s d*k) = single z (travel f v k) o := by
  induction k with
  | nil =>
    change travel _ _ (s d*o) = _
    rw [TreeN.mul_zero]
    rfl
  | cons h k ih =>
    cases h
    change travel _ _ (s d*s k) = _
    rw [TreeN.mul_succ,TreeN.add_comm,plus,ih]
    exact (congrArg (shiftOnce f z d) (part f z d hz _ (TreeN.le_refl d))).trans
      (passage f z d _)

end

variable {p : N} {c : Site} (m : Machine p c) (g : FFLateralSite) (K : F)
variable (q : C) (n b : TreeN)
def idle (p : N) : Coupled p :=
  (⟨omegaHaarCompletion_zero p,[],[]⟩,omegaHaarCompletion_zero p)

def circuit := travel (shiftOnce (tick m g K) (idle p) (extra b))
    (single (idle p) (system m g K q n o) o)

theorem states (k j : TreeN) (hj : L j (extra b)) :
    circuit m g K q n b (divider b * k+j) = single (idle p) (system m g K q n k) j := by
  rw [circuit,plus,divider,cycle_steps _ _ _ (by rfl)]
  exact part _ _ _ (by rfl) _ hj

theorem gate (k : TreeN) :
    circuit m g K q n b (divider b*k) o = system m g K q n k := by
  have hh := states m g K q n b k o (TreeN.zero_le _)
  rw [TreeN.add_zero] at hh
  rw [hh,single,ite_eq_left rfl]

end CNNA.PaperELink
