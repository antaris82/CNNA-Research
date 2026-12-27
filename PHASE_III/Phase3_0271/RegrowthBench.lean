import Phase3_0271.RegrowthTape
import Phase3_0271.FiniteBench

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEWindow CNNA.PaperEActivation
namespace CNNA.PaperERegeneration
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "E" => omegaHaarCompletion_energy
local notation "Ready" => ffDRPPhaseReady
local notation "C" => r173RotationCoord
local notation "L" => TreeN.PathLE
open CNNA.PaperFO6Concurrent CNNA.SixArm CNNA.TreeCellCoordinates CNNA.OmegaCellTreeN
open CNNA.PaperEFront CNNA.PaperFNativeSampling CNNA.DotDetectorPairTap
open CNNA.PaperESpace CNNA.PaperECapture CNNA.PaperETrain
local notation "U" => r173RotationOne

variable (p : N) (c : Site) (g : FFLateralSite)

def machine (W : H p → H p) (κ K : F) (z : Bench p) : Bench p :=
  match z.spare with
  | [] => z
  | v::vs =>
    let x := W z.wire
    let next := fun i =>
      let xs := z.used i
      let Y := bank p c i x o (s (depth p xs))
      contact p g K (Y + -((mass p g xs+𝟙)*price)) (v i) :: recoat p g κ xs
    ⟨x,next,vs⟩

theorem arm_cost (W : H p → H p) (κ K : F) (z : Bench p) (i : Bool) :
    armEnergy p (machine p c g W κ K z) i = armEnergy p z i := by
    rcases z with ⟨x,xs,_|⟨v,vs⟩⟩
    · rfl
    · simp only [machine,armEnergy,PaperEActivation.cost,reserves,recoat_cost,← omegaHaarCompletion_pair_self,
        contact_pair]
      rw [add_assoc,add_left_comm]

theorem balance (W : H p → H p) (h : ∀ x, E p (W x) = E p x) (κ K : F) (z : Bench p) :
    energy p (machine p c g W κ K z) = energy p z := by
    rw [PaperEActivation.energy,arm_cost,arm_cost]
    rcases z with ⟨x,xs,_|⟨v,vs⟩⟩
    · rfl
    · exact congrArg (fun y => y +
        (armEnergy p ⟨x,xs,v::vs⟩ false + armEnergy p ⟨x,xs,v::vs⟩ true)) (h x)

theorem depth_tape (κ P K : F) (Y : TreeN → F) (t : TreeN) :
    depth p (tape p g κ P K Y t) = t := by
    have hm (xs : List (H p)) : depth p (recoat p g κ xs) = depth p xs := by
        induction xs with
        | nil => rfl
        | cons v xs ih => exact congrArg s ih
    induction t with
    | nil => rfl
    | cons d t ih =>
        cases d
        exact congrArg s ((hm _).trans ih)

theorem realized (W : H p → H p) (κ K : F) (x : H p) (t r : TreeN) :
    travel (machine p c g W κ K) (start p g x (t+r)) t =
    ⟨travel W x t, fun i => tape p g κ price K (drive p c W x i) t, supply p g r⟩ := by
    induction t generalizing r with
    | nil => rfl
    | cons d t ih =>
        cases d
        change machine p c g W κ K
          (travel (machine p c g W κ K) (start p g x (s t+r)) t) = _
        rw [TreeN.succ_add,← TreeN.add_succ,ih]
        simp only [machine,TreeN.succ,depth_tape]
        rfl

theorem bench_finished (W : H p → H p) {κ : F} (hk : 𝟙 < κ) (K : F)
    (x : H p) (i : Bool) (t : TreeN)
    (hl : 𝟘 < lamp p g (seed p g κ price K (drive p c W x i) t)) :
    ∃ n : TreeN, ∀ m r : TreeN,
        let a := n+m
        let z := travel (machine p c g W κ K) (start p g x (s t+a+r)) (s t+a)
        Stored p g (slot p g a (z.used i)) ∧ lamp p g (slot p g a (z.used i)) = 𝟙 := by
    obtain ⟨n,hs⟩ := tape_finished p g hk price K (drive p c W x i) t hl
    refine ⟨n,fun m r => ?_⟩
    dsimp only
    rw [realized]
    exact hs m

variable {p c} {T R : H p → H p}

theorem native_balance (hh : Native p c U U T R) (j k : TreeZ) (κ K : F)
    (x : H p) (l t : TreeN) :
    energy p (travel (machine p c g (recordStep p c T j k) κ K) (start p g x l) t) =
    E p x + (TreeR.natR l*(𝟙+𝟙) + TreeR.natR l*(𝟙+𝟙)) := by
    induction t with
    | nil => exact initial_energy p g x l
    | cons d t ih =>
        rw [travel,balance]
        · exact ih
        · exact fun y => conduction hh j k y u

end CNNA.PaperERegeneration
