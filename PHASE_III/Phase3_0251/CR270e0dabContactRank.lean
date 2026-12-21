import Phase3_0251.CR270e0dabMobileFrame
import Phase3_0251.CR270e0dabHaarScreen

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent
namespace CNNA.PairedRadiation

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable (p : N) (c : Ports) (b : TreeN)
local notation "g" => c.g.first
local notation "h" => c.g.second
local notation "X" => ffLateralOut p g
local notation "Y" => ffLateralOut p h
local notation "U" => cl104U p g c.k
local notation "T" => run p c b

local notation "a" => cl104A b
local notation "q" => cl104Beta b

def seed (v : F × F) := ewBridgeOutletInv p g c.k b
    (ewBridgeOutletInv p h c.k b (write p c o v))

theorem birth (v : F × F) : T (seed p c b v) = write p c o v := by
    rw [run,seed,cl104_step_inv p g c.k c.ko,cl104_step_inv p h c.k c.lo]

theorem seed_energy (v w : F × F) :
    B p (seed p c b v) (seed p c b w) = v.1*w.1 + v.2*w.2 := by
    rw [← preserved_pair p c b,birth,birth,gram]

theorem seed_blank (v : F × F) (j : TreeN) :
    atOut p c (seed p c b v) j = (𝟘,𝟘) := by
    rw [← out_stream p c b,birth,read_other p c (TreeN.succ_ne_zero j)]

theorem seed_slots (v : F × F) :
    emptySlots p c (seed p c b v) → v.2 = a*v.1 := by
    intro he
    have hh := step p c b (seed p c b v)
    dsimp only at hh
    rw [birth,he.1,he.2,mul_zero,mul_zero,neg_zero,add_zero,add_zero,add_zero] at hh
    have hv := read_write p c o v
    have hu : atOut p c (write p c o v) o = (q * B p U (seed p c b v),q * (a * B p U (seed p c b v))) := Prod.ext hh.1 hh.2.1
    rw [hv] at hu
    rw [hu]
    exact mul_left_comm _ _ _

theorem clean_line (z : V p) (hz : clean p c z) (he : emptySlots p c z) (n : TreeN) :
    let v := atOut p c (path p c b z n) o
    v.2 = a*v.1 := by
    cases n with
    | nil =>
        have hh := step p c b z
        dsimp only at hh
        rw [he.1,he.2,mul_zero,mul_zero,neg_zero,add_zero,add_zero,add_zero] at hh
        exact hh.2.1.trans ((mul_left_comm _ _ _).trans (congrArg (fun w => a*w) hh.1.symm))
    | cons hd n =>
        cases hd
        have hh := fresh p c b z hz n
        exact hh.2.trans ((mul_left_comm _ _ _).trans (congrArg (fun w => a*w) hh.1.symm))

include p in
theorem no_rotation_of_line (x y : F) (hy : y = a*x) (hx : x = a*(-y)) :
    x = 𝟘 ∧ y = 𝟘 := by
    have he : x*x+y*y = 𝟘 := by
        have h1 := congrArg (fun t => t*x) hx
        have h2 := congrArg (fun t => t*y) hy
        change x*x = a*(-y)*x at h1
        change y*y = a*x*y at h2
        rw [h1,h2,mul_neg,neg_mul,mul_assoc,mul_assoc,mul_comm y x,neg_add_cancel]
    apply (HaarScreen.gram_zero p x y).mp
    rw [HaarScreen.gram,he]

theorem bright (z : V p) (he : emptySlots p c z) (hu : B p U z ≠ 𝟘) :
    (atOut p c (T z) o).1 ≠ 𝟘 := by
    have hh := (step p c b z).1
    rw [he.1,mul_zero,add_zero] at hh
    change B p (X (s o)) (T z) ≠ 𝟘
    rw [hh]
    exact TreeR.mul_ne_zero' (cl104_beta_ne_zero b) hu

theorem source_breaks_quarter (z w : V p) (hz : clean p c z) (hw : clean p c w)
    (ez : emptySlots p c z) (ew : emptySlots p c w) (hu : B p U z ≠ 𝟘) :
    let v := atOut p c (T z) o
    atOut p c (T w) o ≠ (-v.2,v.1) := by
    intro v hrot
    have hy : v.2 = a*v.1 := clean_line p c b z hz ez o
    have hx : (atOut p c (T w) o).2 = a*(atOut p c (T w) o).1 := clean_line p c b w hw ew o
    rw [hrot] at hx
    exact bright p c b z ez hu (no_rotation_of_line p b v.1 v.2 hy hx).1

theorem same_state_gap (i : TreeN) :
    let z := X (s (s i))
    T z = X (s (s (s i))) ∧ ClosedReturn.round p c b z = z ∧
        T z ≠ ClosedReturn.round p c b z := by
    intro z
    have h1 : T z = X (s (s (s i))) := by
        apply RetentionFeedback.unit_on_axis p _ _ (cl104_gVV p g _)
        · rw [preserved_pair]
          exact cl104_gVV p g _
        · exact (retained p c b z (s i)).1.trans (cl104_gVV p g _)
    have h2 : ClosedReturn.round p c b z = z := PersistentRecordFeedback.tail_fixed p c b i
    refine ⟨h1,h2,?_⟩
    rw [h1,h2]
    intro he
    have hh := cl104_gVVne p g _ _ (next_ne (s (s i)))
    rw [he] at hh
    exact TreeR.zero_ne_one (hh.symm.trans (cl104_gVV p g _))

end CNNA.PairedRadiation
