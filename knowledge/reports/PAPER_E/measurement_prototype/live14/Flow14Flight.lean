import Flow14Wire

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeSampling
open CNNA.PaperEFront CNNA.SixArm CNNA.OmegaCellTreeN CNNA.DotDetectorPairTap
open CNNA.PaperEClock CNNA.PaperESpace CNNA.PaperEPadding
open CNNA.PaperERadar
namespace CNNA.PaperELive

local notation "F" => TreeR QStar
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "N" => OmegaNode TreeN.zero
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "C" => r173RotationCoord
local notation "U" => r173RotationOne
local notation "num" => (TreeR.natR : TreeN → F)
local notation "V" => R175Coordinates
local notation "L" => TreeN.PathLE
local notation "lt" => TreeN.PathLT
local notation "Z" => TreeZ.ofN
local notation "portAt" => CNNA.PaperESpace.port
local notation "side" => CNNA.PaperEPadding.mode

set_option maxHeartbeats 600000
set_option maxRecDepth 8192
variable {p : N} (r : Setup p)

variable (f : TreeN → C)

private theorem off (x : H p) (a : C) (i : Bool) {j : TreeZ} (h : j ≠ r.z) :
    side (cell p r.c (inject r x a) j) i = side (cell p r.c x (portAt j (!i) u)) i := by
    rw [inject,read_add,atom_off _ _ _ _ _ h,add_zero_c]
    exact read_field r x j i u

private theorem behind (i : Bool) (t d : TreeN) :
    side (cell p r.c (beam r f t) (portAt r.z (!i) (s d))) i = 𝟘 := by
    induction t generalizing d with
    | nil =>
        rw [beam,read_zero]
        cases i <;> rfl
    | cons h t ih =>
        cases h
        have hn : portAt r.z (!i) (s d) ≠ r.z :=
            fun he => nomatch (here r.z (!i) (s d)).mp he
        rw [beam,off r _ _ i hn,address,TreeN.add_one]
        exact ih (s d)

theorem clear (t : TreeN) : cell p r.c (r.T (beam r f t)) r.z = czero := by
    have hc (i : Bool) : side (cell p r.c (r.T (beam r f t)) r.z) i = 𝟘 :=
        (read_field r (beam r f t) r.z i u).trans (behind r f i t o)
    change cell p r.c (r.T (beam r f t)) r.z = (𝟘,𝟘)
    exact Prod.ext (hc true) (hc false)

theorem emitted_now (t : TreeN) : cell p r.c (beam r f (s t)) r.z = f t := by
    rw [beam_step,inject,read_add,clear,atom_same,zero_add_c]

private theorem ahead (i : Bool) (t d : TreeN) :
    side (cell p r.c (beam r f (s t)) (portAt r.z i (s d))) i =
      side (cell p r.c (beam r f t) (portAt r.z i d)) i := by
    have hn : portAt r.z i (s d) ≠ r.z := fun he => nomatch (here r.z i _).mp he
    rw [beam_step,off r _ _ i hn,← TreeN.add_one,← address,CNNA.PaperERadar.undo]

private theorem delivered (i : Bool) (t d : TreeN) :
    side (cell p r.c (beam r f (s (d+t))) (portAt r.z i d)) i = side (f t) i := by
    induction d with
    | nil =>
        rw [(here r.z i []).mpr rfl,show []+t = t from TreeN.zero_add _,emitted_now]
    | cons h d ih =>
        cases h
        change side (cell p r.c (beam r f (s (s d+t))) (portAt r.z i (s d))) i = side (f t) i
        rw [TreeN.succ_add,ahead,ih]

private theorem empty_before (i : Bool) {t d : TreeN} (ht : L t d) :
    side (cell p r.c (beam r f t) (portAt r.z i d)) i = 𝟘 := by
    obtain ⟨k,rfl⟩ := TreeN.exists_of_le ht
    induction t with
    | nil =>
        rw [beam,read_zero]
        cases i <;> rfl
    | cons h t ih =>
        cases h
        change side (cell p r.c (beam r f (s t)) (portAt r.z i (s t+k))) i = 𝟘
        rw [TreeN.succ_add,ahead]
        exact ih (TreeN.le_add _ _)

theorem flown (i : Bool) (t : TreeN) :
    arrival r (beam r f (s (distance r i+t))) i = side (f t) i :=
    delivered r f i t (distance r i)

theorem dark_before (i : Bool) {t : TreeN} (ht : L t (distance r i)) :
    arrival r (beam r f t) i = 𝟘 :=
    empty_before r f i ht

end CNNA.PaperELive
