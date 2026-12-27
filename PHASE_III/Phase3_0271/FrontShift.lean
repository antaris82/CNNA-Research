import Phase3_0271.FrontDistance
import Phase3_0271.FrontTrain

/-!
Realise arbitrary translated preparations on one autonomous two-arm transport.
Both launch configurations use the same CL-291 operator on the same carrier.
-/

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId Energy
open CNNA.PaperFO6Concurrent CNNA.SixArm CNNA.TreeCellCoordinates CNNA.OmegaCellTreeN
open CNNA.PaperFNativeSampling
namespace CNNA.PaperEFront

local notation "C" => r173RotationCoord
local notation "U" => r173RotationOne
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "N" => OmegaNode TreeN.zero
local notation "B" => omegaHaarCompletion_pair
local notation "rad" => TreeZ.absN
local notation "Zₙ" => TreeZ.ofN
local infix:50 " ≤ₚ " => TreeN.PathLE
local infix:50 " <ₚ " => TreeN.PathLT
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable (p : N) (c : Site)

def shiftProfile (j : TreeZ) (f : Profile) : Profile := fun i => f (-j+i)

def shifted (j : TreeZ) (J : TreeN) (q : TreeN → C) : H p :=
    inject p c (shiftProfile j (feed q)) ((window J).map (fun i => j+i))

private theorem shift_at (j : TreeZ) (f : Profile) (i : TreeZ) :
    shiftProfile j f (j+i) = f i := by
    unfold shiftProfile
    rw [← add_assoc,neg_add_cancel,zero_add]

theorem shifted_read (j : TreeZ) (J : TreeN) (q : TreeN → C) (i : TreeZ) :
    cell p c (shifted p c j J q) (j+i) = cell p c (train p c J q) i := by
    unfold shifted
    rcases TreeN.le_or_lt (rad i) J with he | he
    · have hmem : j+i ∈ (window J).map (fun k => j+k) :=
        List.mem_map.mpr ⟨i,mem_window.mpr he,rfl⟩
      have hnd : ((window J).map (fun k => j+k)).Nodup := by
        unfold List.Nodup
        rw [List.pairwise_map]
        exact List.Pairwise.imp (fun h e => h (CRing.add_left_cancel e)) (nodup J)
      rw [inject_seen p c _ _ hnd _ hmem,shift_at,train_at p c q i he]
    · have hmem : j+i ∉ (window J).map (fun k => j+k) := by
        intro h
        obtain ⟨k,hk,hki⟩ := List.mem_map.mp h
        have h' : k = i := CRing.add_left_cancel hki
        rw [h'] at hk
        exact TreeN.not_lt_of_le (mem_window.mp hk) he
      rw [inject_away p c _ _ _ hmem,train_out p c q i he]

variable {p c} {T R : H p → H p} (hh : Native p c U U T R)
include hh

theorem shift_read (j : TreeZ) (J : TreeN) (q : TreeN → C) (n : TreeN) (i : TreeZ) :
    cell p c (travel T (shifted p c j J q) n) (j+i) = cell p c (travel T (train p c J q) n) i :=
    (translated hh _ _ j (fun k => (shifted_read p c j J q k).symm) n i).symm

theorem shift_deliver (j : TreeZ) {J n : TreeN} (q : TreeN → C) (a d : TreeN) (hn : n ≤ₚ J) :
    ((cell p c (travel T (shifted p c j J q) (a+n)) (j+Zₙ a)).1,
     (cell p c (travel T (shifted p c j J q) (d+n)) (j+ -Zₙ d)).2) = q n := by
    rw [shift_read hh,shift_read hh,deliver hh q a d hn]

theorem shift_delivered_out (j : TreeZ) {J n : TreeN} (q : TreeN → C) (a d : TreeN) (hn : J <ₚ n) :
    ((cell p c (travel T (shifted p c j J q) (a+n)) (j+Zₙ a)).1,
     (cell p c (travel T (shifted p c j J q) (d+n)) (j+ -Zₙ d)).2) = czero := by
    rw [shift_read hh,shift_read hh,delivered_out hh q a d hn]

theorem shift_early (j : TreeZ) (J : TreeN) (q : TreeN → C) {a n : TreeN} (hn : n <ₚ a) :
    (cell p c (travel T (shifted p c j J q) n) (j+Zₙ a)).1 = 𝟘 ∧
    (cell p c (travel T (shifted p c j J q) n) (j+ -Zₙ a)).2 = 𝟘 := by
    rw [shift_read hh,shift_read hh]
    exact early hh J q hn

omit hh
variable (p c)

private theorem pair_shift (j : TreeZ) (J : TreeN) (q r : TreeN → C) (L : List TreeZ) :
    pairing (shiftProfile j (feed q)) (cell p c (shifted p c j J r)) (L.map (fun i => j+i)) =
    pairing (feed q) (cell p c (train p c J r)) L := by
    induction L with
    | nil => rfl
    | cons hd t ih =>
      rw [List.map_cons,pairing,pairing,shift_at,shifted_read,ih]

theorem shift_pair (j : TreeZ) (J : TreeN) (q r : TreeN → C) :
    B p (shifted p c j J q) (shifted p c j J r) = cost q r J := by
    refine (inject_test p c (shiftProfile j (feed q)) ((window J).map (fun i => j+i))
      (shifted p c j J r)).trans ?_
    rw [pair_shift,← inject_test]
    exact train_pair p c J q r

end CNNA.PaperEFront
