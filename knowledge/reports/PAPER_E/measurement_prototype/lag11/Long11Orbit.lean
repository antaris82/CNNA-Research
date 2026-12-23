import Long11Masks

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEPrototype.ReturnStep
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open CNNA.PaperEPrototype CNNA.PaperELagCoding
open CNNA.PaperECarry CNNA.PaperEAngle
open LocalStar.Rootless.PortBridge
open CNNA.PaperELimit CNNA.PaperFOutletLimit
namespace CNNA.PaperELag.Long

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "H" => c109Half
local notation "p" => D u
local notation "num" => (TreeR.natR : TreeN → F)
set_option maxHeartbeats 450000
set_option maxRecDepth 2400

local notation "ma" => (fun k => num (pulse weight k))
local notation "mb" => (fun k => num (pulse counterWeight k))

theorem evenIndex (i j : TreeN) : i+i+(j+j)=i+j+(i+j) := by
  rw [TreeN.add_assoc,TreeN.add_left_comm i j,← TreeN.add_assoc]

theorem origL (i j : TreeN) : ma (x0 (j+j) i) =
    shape (prior lower (j+j) i) (prior upper (j+j) i) (cMask (j+j) i) := by
  unfold shape prior cMask center x0
  rw [TreeN.succ_add,evenIndex,even_pulse,add_sub_add_right,← dip_masks]

theorem origR (i j : TreeN) : mb (center (j+j) i) =
    shape (later lower (j+j) i) (later upper (j+j) i) (cMask (j+j) i) := by
  unfold shape later cMask center
  rw [TreeN.succ_add,evenIndex,odd_pulse,add_sub_add_left,← dip_masks,add_comm]

theorem complement (x y : F) (e : x+y=𝟙) : x = 𝟙 + -y := by
  rw [← e,add_assoc,add_neg_cancel,add_zero]

theorem evenMean (j : TreeN) {m : F} (h : Near (D (j+j))) (k : Clips (D (j+j)) gap m) :
    Mean (even (event (j+j))) (m + D (j+j)) := by
  have t := priorTail h.room o
  have v := priorTail h.room (j+j)
  rw [← shortWidth] at k
  have r := reverseMean (leftZones h) t v
    (lossMean (leftZones h) t v k (Or.inl ⟨h.far,rfl⟩))
  apply r.congr
  intro i
  have l := origL i o
  change ma (i+i+o) = shape (prior lower o i) (prior upper o i) (cMask o i) at l
  rw [TreeN.add_zero] at l
  rw [← l,← origL]
  have z : mb (i+i)+ma (i+i)=𝟙 := by rw [add_comm];exact pulse_sum _
  exact congrArg (fun t => t * ma (x0 (j+j) i)) (complement _ _ z).symm

theorem oddMean (j : TreeN) {m : F} (h : Near (D (j+j))) (k : Clips (D (j+j)) gap m) :
    Mean (odd (event (j+j))) (D (j+j) + m) := by
  have t := laterTail h.room o
  have v := laterTail h.room (j+j)
  have f := h.far
  rw [← longWidth] at f
  have r := lossMean (rightZones h) t v (Or.inl ⟨f,rfl⟩) k
  apply r.congr
  intro i
  have l := origR i o
  change mb (s (i+i)+o) = shape (later lower o i) (later upper o i) (cMask o i) at l
  rw [TreeN.add_zero] at l
  rw [loss,← l,← origR]
  exact congrArg (fun t => mb (s (i+i))*t) (complement _ _ (pulse_sum (center (j+j) i))).symm

theorem nearMean (j : TreeN) {m : F} (h : Near (D (j+j))) (k : Clips (D (j+j)) gap m) :
    Mean (event (j+j)) (D (j+j) + m) := by
  have hh := ((evenMean j h k).plus (oddMean j h k)).unpair (event_bdd (j+j))
  rwa [add_comm m,half_cancel] at hh

end CNNA.PaperELag.Long
