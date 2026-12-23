import ChannelSplit
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open CNNA.PaperELimit LocalStar.Rootless.PortBridge CNNA.PaperEPrototype
open CNNA.PaperECalibration CNNA.LocalGate CNNA.PaperELag CNNA.PaperEGrid
namespace CNNA.PaperEChannels

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "Lt" => TreeN.PathLT
local notation "num" => (TreeR.natR : TreeN → F)
local notation "cn" => (natCast : TreeN → QStar)
local notation "R" => CNNA.PaperFNativeBinary.run
local notation "Word" => TreeN → Quad
set_option maxHeartbeats 600000

def tn (f : TreeN → TreeN) : TreeN → TreeN
  | [] => o
  | _::n => tn f n + f n

theorem tn_num (f : TreeN → TreeN) (n : TreeN) :
    total (fun j => num (f j)) n = num (tn f n) := by
  induction n with
  | nil => exact TreeR.natR_zero.symm
  | cons d n ih =>
    cases d
    change total (fun j => num (f j)) n + num (f n) = num (tn f n + f n)
    rw [TreeR.natR_add,ih]

theorem split_count {p : QStar} {w : Word} (hp : Valid p) (hw : boundedWord w)
    {n : TreeN} (hn : Lt o n) (k : TreeN) :
    total (fun j => count (splitSeed p n j) (splitDose w n) k) n = count p w k := by
  have h := hermite hn (mesh_law hn).1 (mesh_law hn).2 (split_cells hp hw hn k)
  rw [mul_left_comm (num n),(mesh_law hn).2,mul_one,tn_num] at h
  have hs : Cell 𝟙 (ofQ p+eval (weightPrefix w k)) (tn (sc p w n k) n) := by
    unfold Cell
    rw [mul_one,mul_one,next_num]
    exact h
  have ht := count_cell hp hw k
  have e := (CNNA.LocalGate.unique TreeR.zero_lt_one
    ((cell_iff _ _ _).mp hs) ((cell_iff _ _ _).mp ht)).1
  change total (fun j => num (sc p w n k j)) n = num (R p w k).1
  rw [tn_num,e]

theorem split_mark {p : QStar} {w : Word} (hp : Valid p) (hw : boundedWord w)
    {n : TreeN} (hn : Lt o n) (k : TreeN) :
    total (fun j => mark (splitSeed p n j) (splitDose w n) k) n = mark p w k := by
  have h := split_count hp hw hn (s k)
  have e : (fun j => count (splitSeed p n j) (splitDose w n) (s k)) =
      (fun j => count (splitSeed p n j) (splitDose w n) k +
          mark (splitSeed p n j) (splitDose w n) k) := funext (fun j => increment _ _ _)
  rw [e,total_add,split_count hp hw hn k,increment] at h
  exact add_left_cancel h

theorem rotating_exclusive {n : TreeN} (hn : Lt o n) (k : TreeN) :
    total (fun j => mark (splitSeed (seed false u o) n j) (splitDose weight n) k) n +
      mark (seed true u o) counterWeight k = 𝟙 := by
  have h : Lt o u := TreeN.lt_succ_self o
  have hp : Valid (seed false u o) :=
    ⟨TOField.le_of_lt (shift_range h).1,(shift_range h).2⟩
  have hw : boundedWord weight := port_word false
  rw [split_mark hp hw hn k]
  change pairedHit false u k o + pairedHit true u k o = 𝟙
  rcases paired_exclusive h k with a|a
  · rw [a.1,a.2,add_zero]
  · rw [a.1,a.2,zero_add]

end CNNA.PaperEChannels
