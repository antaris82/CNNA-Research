import Phase3_0264.RadiativeContact
import Phase3_0264.TailCoherence
import Phase3_0264.OutletLimit

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent (mode)
open CNNA.SixArm (Site)
open CNNA.ClosedReturn
open CNNA.LoadedContact (pulse loaded initialized pulse_zero feed feed_read pilot control
    same apart inlet_orth slot_orth round_fixes stationary input_pair)
open CNNA.ContactTreeN (turn turn_one)

namespace CNNA.Radiative

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "A" => omegaHaarCompletion_add
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "E" => omegaHaarCompletion_energy
local infix:50 " ≤ₚ " => TreeN.PathLE
set_option maxHeartbeats 155000
set_option maxRecDepth 4096

variable (p : N) (c : Site) (b : TreeN)
local notation "g" => c.g.first
local notation "h" => c.g.second
local notation "L" => mode p g c.l
local notation "W" => ffLateralIn p h
local notation "J" => ffLateralOut p h o
local notation "K" => cl104U p g c.k
local notation "T" => round p c.toPorts b
local notation "U" => UnaryPath.iterate T
local notation "X" => activeEnergy p c.toPorts
local notation "I" => slot p c.toPorts
local notation "H" => bank p c.toPorts
local notation "Y" => record p c.toPorts
local notation "O" => orbit p c b
local notation "R" => loaded p c
local notation "P" => pulse p c

def arrived (r u t : F) := A p (R r u) (S p t J)
def sent (r u t : F) := contact p c (arrived p c r u t)

theorem at_slot (r u t : F) :
    let z := arrived p c r u t
    B p (L o) z = r ∧ pilot p c z = u ∧ I z = t ∧ H z = 𝟘 ∧ Y z = 𝟘 ∧
        ∀ j, B p (W j) z = 𝟘 := by
    have hu := bank_orth p c
    have hv (j : TreeN) : B p (ffLateralOut p g (s o)) (L j) = 𝟘 :=
        ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.g.first.out c.l
            (fun e => c.fo (congrArg Child.idx e.symm)) (s o) j
    have hw : B p (ffLateralOut p g (s o)) J = 𝟘 :=
        ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.g.first.out c.g.secondOut
            (fun e => c.g.outOut (congrArg Child.idx e)) (s o) o
    have hj : B p K J = 𝟘 := cl104_gUV p h c.k c.lo o
    have hl (j : TreeN) : B p (L j) J = 𝟘 :=
        (omegaHaarCompletion_pair_comm _ _ _).trans (slot_orth p c j)
    have hm (j : TreeN) : B p (W j) J = 𝟘 :=
        (omegaHaarCompletion_pair_comm _ _ _).trans (cl104_gVW p h o j)
    simp only [arrived,loaded,pilot,slot,bank,record,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_right,hu,hv,hw,hj,hl,hm,slot_orth,inlet_orth,
        same,apart p c (show o ≠ s (s o) by decide +kernel),
        apart p c (show s (s o) ≠ o by decide +kernel),cl104_gVV,mul_zero,
        add_zero,zero_add,mul_one,true_and,implies_true]

theorem discharge (r u t : F) :
    let z := sent p c r u t
    let a := r173RotationMul (turn (u*t)) (r,𝟘)
    B p (L o) z = a.1 ∧ H z = a.2 ∧ X z = a.2*a.2 ∧ I z = t ∧
        ∀ j, B p (W j) z = 𝟘 := by
    obtain ⟨hl,hp,hi,hb,hr,hw⟩ := at_slot p c r u t
    obtain ⟨hy,hj,hk⟩ := preserve p c (arrived p c r u t)
    have hh := read p c (arrived p c r u t)
    rw [LoadedContact.control,hp,hi,hl,hb] at hh
    dsimp only [sent]
    refine ⟨congrArg Prod.fst hh,congrArg Prod.snd hh,?_,hj.trans hi,fun j => (hk j).trans (hw j)⟩
    have he := congrArg Prod.snd hh
    dsimp only at he
    rw [activeEnergy,he,hy,hr,zero_mul,add_zero]

theorem ready (r u : F) (n : TreeN) : O (R r u) n = R r u := by
    have hi : I (R r u) = 𝟘 := by
        rw [← pulse_zero p c r u o]
        exact (initialized p c r u 𝟘 o).2.2
    induction n with
    | nil => rfl
    | cons v n ih =>
        change step p c b (O (R r u) n) = _
        rw [ih,quiet p c b _ hi,round_fixes]

theorem wait_phase (r u t : F) (d n : TreeN) (hn : n ≤ₚ s d) :
    O (P r u t d) n = U n (P r u t d) := by
    induction n with
    | nil => rfl
    | cons i n ih =>
        cases i
        have hn' := TreeN.le_of_lt_succ (TreeN.lt_of_succ_le hn)
        have hi : I (O (P r u t d) n) = 𝟘 := by
            rw [arrival]
            cases n with
            | nil => exact (initialized p c r u t d).2.2
            | cons q n =>
                cases q
                have he := TreeN.ne_of_lt (TreeN.lt_of_succ_le hn')
                change feed p c _ (s n) = _
                rw [feed_read,cl104_gWWne p c.g.second n d he,mul_zero]
        change step p c b (O (P r u t d) n) = T (U n _)
        rw [quiet p c b _ hi,ih (TreeN.le_trans (TreeN.le_succ n) hn)]

theorem trigger (r u t : F) (d : TreeN) :
    O (P r u t d) (s d) = arrived p c r u t := by
    have hh (n : TreeN) : U n (R r u) = R r u := by
        induction n with
        | nil => rfl
        | cons i n ih =>
            change T (U n (R r u)) = _
            rw [ih,round_fixes]
    rw [wait_phase p c b _ _ _ _ _ (TreeN.le_refl _),pulse,FullReturn.orbit_add,hh,
        TailCoherence.signal_arrives]
    rfl

theorem radiating (r u t : F) (d n : TreeN) :
    O (P r u t d) (s (s d)+n) = U (s n) (sent p c r u t) := by
    induction n with
    | nil =>
        change O _ (s (s d)+o) = _
        rw [TreeN.add_zero]
        change step p c b (O _ (s d)) = _
        rw [trigger]
        rfl
    | cons j n ih =>
        cases j
        have hz : I (O (P r u t d) (s (s d)+n)) = 𝟘 := by
            rw [ih,TailLedger.slot_read,(discharge p c r u t).2.2.2.2]
        change O _ (s (s d)+s n) = _
        rw [TreeN.add_succ]
        change step p c b (O _ (s (s d)+n)) = T (U (s n) _)
        rw [quiet p c b _ hz,ih]

theorem emitted_limit (r u t : F) (d : TreeN) :
    let a := r173RotationMul (turn (u*t)) (r,𝟘)
    ConvergesTo (fun n => occupation p c (O (P r u t d) (s (s d)+n)) (s n))
        (a.2*a.2+t*t) := by
    obtain ⟨_,_,hx,hi,hw⟩ := discharge p c r u t
    have hh := occupation_limit p c b (sent p c r u t) hw
    rw [hx,hi] at hh
    simp only [radiating]
    exact hh

theorem isolate (r u t : F) (d n : TreeN) :
    B p (L o) (O (P r u t d) (s (s d)+n)) =
        (r173RotationMul (turn (u*t)) (r,𝟘)).1 := by
    have hh (j : TreeN) : B p (L o) (U j (sent p c r u t)) = B p (L o) (sent p c r u t) := by
        induction j with
        | nil => rfl
        | cons i j ih =>
            change B p (L o) (T (U j _)) = _
            rw [stationary,ih]
    rw [radiating,hh]
    exact (discharge p c r u t).1

theorem silent (r u : F) (n m : TreeN) :
    occupation p c (O (R r u) n) m = 𝟘 := by
    rw [ready]
    induction m with
    | nil => rfl
    | cons j m ih =>
        have hy (i : TreeN) : B p (ffLateralOut p h (s m)) (L i) = 𝟘 :=
            ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.g.secondOut c.l
                (fun e => c.so (congrArg Child.idx e.symm)) (s m) i
        rw [occupation,ih]
        simp only [loaded,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
            hy,mul_zero,add_zero]

theorem autonomous_release (r u t : F) (ht : u*t = 𝟙) (d : TreeN) :
    (∀ n, O (R r u) n = R r u ∧ E p (O (R r u) n) = r*r+u*u ∧
        ∀ m, occupation p c (O (R r u) n) m = 𝟘) ∧
    (∀ n, E p (O (P r u t d) n) = r*r+u*u+t*t) ∧
    (∀ n, n ≤ₚ s d → O (P r u t d) n = U n (P r u t d)) ∧
    (∀ n, B p (L o) (O (P r u t d) (s (s d)+n)) = 𝟘) ∧
    ConvergesTo (fun n => occupation p c (O (P r u t d) (s (s d)+n)) (s n)) (r*r+t*t) ∧
    B p (R r u) (P r u t d) = r*r+u*u ∧
    ∀ n, B p (O (R r u) (s (s d)+n)) (O (P r u t d) (s (s d)+n)) = u*u := by
    have ha : r173RotationMul (turn (u*t)) (r,𝟘) = (𝟘,r) := by
        rw [ht,turn_one]
        change (𝟘*r + -(𝟙*𝟘),𝟙*r+𝟘*𝟘) = _
        rw [zero_mul,one_mul,one_mul,zero_mul,neg_zero,add_zero,add_zero]
    have hz (n : TreeN) : B p (L o) (O (P r u t d) (s (s d)+n)) = 𝟘 := by
        rw [isolate,ha]
    have he (v : F) (n : TreeN) : E p (O (P r u v d) n) = r*r+u*u+v*v := by
        rw [orbit_energy,← omegaHaarCompletion_pair_self,input_pair]
    refine ⟨?_,he t,wait_phase p c b r u t d,hz,?_,?_,?_⟩
    · intro n
      have hh := he 𝟘 n
      rw [pulse_zero,zero_mul,add_zero] at hh
      exact ⟨ready p c b r u n,hh,silent p c b r u n⟩
    · have hh := emitted_limit p c b r u t d
      dsimp only at hh
      rwa [ha] at hh
    · have hh := input_pair p c r u 𝟘 t d
      rwa [pulse_zero,zero_mul,add_zero] at hh
    · intro n
      have hh : B p (L (s (s o))) (O (P r u t d) (s (s d)+n)) = u :=
          (pilot_orbit p c b _ _).trans (initialized p c r u t d).2.1
      rw [ready,loaded,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
          omegaHaarCompletion_pair_scale_left,hz,hh,mul_zero,zero_add]

end CNNA.Radiative
