import PreloadedLimit

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEWindow CNNA.PaperEActivation CNNA.DotActiveDetector
open CNNA.PaperETemporal LocalStar.Rootless.PortBridge CNNA.PaperEPrototype
open CNNA.PaperETrain CNNA.PaperEFront CNNA.SixArm CNNA.TreeCellCoordinates CNNA.OmegaCellTreeN
open CNNA.PaperFNativeSampling CNNA.DotDetectorPairTap CNNA.PaperESpace CNNA.PaperECapture
open CNNA.PaperFOutletLimit CNNA.PaperELimit
open CNNA.PaperETracking CNNA.DotSameInstrumentMix
namespace CNNA.PaperEAncillary

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "two" => TreeN.two
local notation "N" => OmegaNode o
local notation "C" => r173RotationCoord
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => CNNA.PaperEActivation.price
local notation "L" => TreeN.PathLE
local notation "ideal" => CNNA.PaperEPrototype.ideal

set_option maxHeartbeats 600000
set_option maxRecDepth 8192
local notation "Z" => TreeZ.ofN
local notation "U" => r173RotationOne
local notation "Y" => CNNA.PaperEActivation.drive
local notation "num" => (TreeR.natR : TreeN → F)

variable {p : N} {c : Site} {W T R : H p → H p}
  {q : C} {n a b : TreeN} {z j k : TreeZ} {i : Bool} (g : FFLateralSite) {K : F}
local notation "J" => c109Half
open ListOps
local notation "Sum" => SComplex.sumRL

def Witnessed (p : N) (c : Site) (g : FFLateralSite) (W : H p → H p) (K : F)
    (q : C) (z : TreeZ) (xs : Bool → List (H p)) (count : Bool → TreeN → TreeN) : Prop :=
  ∀ i n, count i n ≠ o → ∃ t r : TreeN,
    𝟙 < lamp p g (face p g (observe p c g W K q n z xs (s t) r) i) + J*J

def qualified (p : N) (c : Site) (g : FFLateralSite) (W : H p → H p) (K : F)
    (q : C) (z : TreeZ) (xs : Bool → List (H p)) (a : Bool → TreeN) : Prop :=
  𝟘 ≤ K ∧ 𝟙 ≤ K*P ∧ Dim K q ∧
  ∀ i, liveTape p g (xs i) ∧ ∀ n, Captures p c q n W z i (a i)

local notation "V" => recordStep p c T j k

theorem qualified_switch (hh : Native p c U U T R)
    {xs : Bool → List (H p)} (hx : ∀ i, liveTape p g (xs i))
    (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P) (hd : Dim K q) (m d : TreeN) :
    let r := m+d
    let W := recordStep p c T (Z r) (-Z r)
    qualified p c g W K q 𝟘 xs (fun _ => r) ∧
    qualified p c g W K q (-Z d) xs (fun i => if i then r+d else m) := by
  constructor
  · refine ⟨hk,hg,hd,fun arm => ⟨hx arm,fun n => ?_⟩⟩
    obtain ⟨ha,hb,_⟩ := capture_switch hh q n m d
    cases arm
    · exact ha
    · exact hb
  · refine ⟨hk,hg,hd,fun arm => ⟨hx arm,fun n => ?_⟩⟩
    obtain ⟨_,_,ha,hb⟩ := capture_switch hh q n m d
    cases arm
    · exact ha
    · exact hb

theorem no_counts (hh : Native p c U U T R) {xs : Bool → List (H p)}
    {del : Bool → TreeN} {count : Bool → TreeN → TreeN}
    (h : qualified p c g V K q z xs del) (hw : Witnessed p c g V K q z xs count)
    (arm : Bool) (l : TreeN) : count arm l = o := by
  rcases h with ⟨hk,hg,hd,hc⟩
  have hn : count arm l ≠ o → False := by
    intro ne
    obtain ⟨t,r,he⟩ := hw arm l ne
    exact TreeR.not_lt_of_le (dim_preloaded g hh ((hc arm).2 l) (hc arm).1 hd hk hg t r) he
  cases hd : count arm l with
  | nil => rfl
  | cons u d =>
    cases u
    exact False.elim (hn (fun h₀ => TreeN.succ_ne_zero d (hd.symm.trans h₀)))

def mixtureCounts {I : Type} (l : List I) (w : I → F) (cnt : I → Bool → TreeN → TreeN)
    (n : TreeN) :=
  Sum l (fun h => w h * (num (cnt h false n) + num (cnt h true n)))

theorem drp_test {I : Type} (hh : Native p c U U T R)
    (l : List I) (w gain : I → F) (src : I → C) (pos : I → TreeZ)
    (tapes : I → Bool → List (H p)) (del : I → Bool → TreeN)
    (count : I → Bool → TreeN → TreeN)
    (hw : Sum l w = 𝟙)
    (h : ∀ b, InL b l → 𝟘 ≤ w b ∧
      qualified p c g V (gain b) (src b) (pos b) (tapes b) (del b) ∧
      Witnessed p c g V (gain b) (src b) (pos b) (tapes b) (count b)) :
    let target := mixtureCapacity l w src
    𝟘 < J*target ∧
    (∀ i, ConvergesTo (fun n => Sum l (fun b =>
        w b * normalized (newMass p c g V (gain b) (src b) (pos b) (tapes b) i (del b i)) n))
      (J*target)) ∧
    (∀ n, mixtureCounts l w count n = 𝟘) ∧
    (∀ η : F, 𝟘 < η →
      ¬ ConvergesTo (normalized (mixtureCounts l w count)) (η*target)) := by
  have hp := mixture_positive l w src (fun b hb => ⟨(h b hb).1,(h b hb).2.1.2.2.1.1⟩) hw
  have hz (n : TreeN) : mixtureCounts l w count n = 𝟘 := by
    apply SComplex.sumRL_eq_zero
    intro b hb
    obtain ⟨_,hd,hc⟩ := h b hb
    rw [no_counts g hh hd hc false n,no_counts g hh hd hc true n,
      TreeR.natR_zero,zero_add,mul_zero]
  refine ⟨TreeR.mul_pos c109_half_pos hp,?_,hz,?_⟩
  · intro arm
    have hu := finite_limit l (fun b n => w b *
        normalized (newMass p c g V (gain b) (src b) (pos b) (tapes b) arm (del b arm)) n)
      (fun b => w b*(J*capacity (src b))) (fun b hb => by
        obtain ⟨_,⟨hk,hg,hd,ha⟩,_⟩ := h b hb
        obtain ⟨hx,hc⟩ := ha arm
        exact TreeR.converges_mul (omegaRealConverges_constant (w b))
          (arm_limit g hh hc hx (dim_source hk hd.1 hd.2.1 hd.2.2).1 hk hg))
    dsimp only [mixtureCapacity]
    rw [← SComplex.sumRL_mul_left]
    have eq : Sum l (fun b => J*(w b*capacity (src b))) =
        Sum l (fun b => w b*(J*capacity (src b))) := SComplex.sumRL_congr l (fun b _ =>
          mul_left_comm J (w b) _)
    rw [eq]
    exact hu
  · intro η hη hc
    have he : normalized (mixtureCounts l w count) = (fun _ => 𝟘) := by
      funext n
      rw [normalized,hz,mul_zero]
    rw [he] at hc
    have hn := TreeR.limit_unique hc (omegaRealConverges_constant 𝟘)
    have hpos := TreeR.mul_pos hη hp
    rw [hn] at hpos
    exact TreeR.lt_irrefl _ hpos

end CNNA.PaperEAncillary
