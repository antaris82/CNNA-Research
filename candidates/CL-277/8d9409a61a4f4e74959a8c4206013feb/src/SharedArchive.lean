import SharedCost

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.SixArm (Site)
open CNNA.Radiative CNNA.Radiative.DonorReload

namespace CNNA.SharedRecordCost

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
variable (p : N) (c : Site) (b : TreeN)
local notation "R" => ffLateralOut p (ffDRPSiblingSideSite c.g.first.node)
local notation "U" => DonorReload.run p c b
set_option maxHeartbeats 320000

def recordModes (rs : List (TreeN × TreeN)) : List (V p) :=
    rs.map (fun r => R (s r.2))

def booked (x : V p) : List (TreeN × TreeN) → F
    | [] => 𝟘
    | r::rs => cost p c b x r.1 + booked x rs

def aligned (t : TreeN) (rs : List (TreeN × TreeN)) : Prop :=
    ∀ r, r ∈ rs → s r.1+r.2=t

def distinctAge (rs : List (TreeN × TreeN)) : Prop :=
    rs.Pairwise (fun r z => r.2 ≠ z.2)

theorem modes_orthogonal (rs : List (TreeN × TreeN)) (hr : distinctAge rs) :
    OrthoList p (recordModes p c rs) := by
    induction rs with
    | nil => exact True.intro
    | cons r rs ih =>
        obtain ⟨hd,hs⟩ := List.pairwise_cons.mp hr
        change OrthoList p (R (s r.2) :: recordModes p c rs)
        refine ⟨SiblingCapture.out_unit p c _,?_,ih hs⟩
        intro z hz
        obtain ⟨w,hw,he⟩ := List.mem_map.mp hz
        rw [← he]
        exact SiblingCapture.out_ne p c _ _ (fun h => hd w hw (TreeN.succ_injective h.symm))

theorem aligned_account (x : V p) (t : TreeN) (rs : List (TreeN × TreeN))
    (hr : aligned t rs) :
    account p (recordModes p c rs) (U x t) = booked p c b x rs := by
    induction rs with
    | nil => rfl
    | cons r rs ih =>
        have ht := hr r (List.Mem.head _)
        have hread : B p (R (s r.2)) (U x t) = read p c b x r.1 := by
            rw [← ht]
            exact read_direct p c b x r.1 r.2
        change B p (R (s r.2)) (U x t)*B p (R (s r.2)) (U x t) +
            account p (recordModes p c rs) (U x t) = _
        rw [hread,ih (fun z hz => hr z (List.Mem.tail _ hz))]
        rfl

theorem finite_archive_balance (x : V p) (t : TreeN) (rs : List (TreeN × TreeN))
    (ha : aligned t rs) (hd : distinctAge rs) :
    E p x = booked p c b x rs + E p (stripList p (recordModes p c rs) (U x t)) := by
    have h := strip_balance p (recordModes p c rs) (U x t) (modes_orthogonal p c rs hd)
    rw [DonorReload.run_energy,aligned_account p c b x t rs ha] at h
    exact h

theorem finite_archive_bound (x : V p) (t : TreeN) (rs : List (TreeN × TreeN))
    (ha : aligned t rs) (hd : distinctAge rs) : booked p c b x rs ≤ E p x := by
    have h := TreeR.add_le_add_left (booked p c b x rs)
        (omegaHaarCompletion_energy_nonneg p (stripList p (recordModes p c rs) (U x t)))
    rw [add_zero,← finite_archive_balance p c b x t rs ha hd] at h
    exact h


def later (d : TreeN) (rs : List (TreeN × TreeN)) : List (TreeN × TreeN) :=
    rs.map (fun r => (r.1,r.2+d))

theorem later_aligned (t d : TreeN) (rs : List (TreeN × TreeN)) (ha : aligned t rs) :
    aligned (t+d) (later d rs) := by
    intro w hw
    obtain ⟨r,hr,he⟩ := List.mem_map.mp hw
    rw [← he]
    change s r.1+(r.2+d)=t+d
    rw [← TreeN.add_assoc,ha r hr]

theorem later_distinct (d : TreeN) (rs : List (TreeN × TreeN)) (hd : distinctAge rs) :
    distinctAge (later d rs) := by
    induction rs with
    | nil => exact List.Pairwise.nil
    | cons r rs ih =>
        obtain ⟨ha,hb⟩ := List.pairwise_cons.mp hd
        apply List.pairwise_cons.mpr
        refine ⟨?_,ih hb⟩
        intro z hz h
        obtain ⟨w,hw,he⟩ := List.mem_map.mp hz
        rw [← he] at h
        exact ha w hw (TreeN.add_right_cancel h)

theorem later_booked (x : V p) (d : TreeN) (rs : List (TreeN × TreeN)) :
    booked p c b x (later d rs) = booked p c b x rs := by
    induction rs with
    | nil => rfl
    | cons r rs ih =>
        change cost p c b x r.1 + booked p c b x (later d rs) =
            cost p c b x r.1 + booked p c b x rs
        rw [ih]

theorem finite_archive_future (x : V p) (t d : TreeN) (rs : List (TreeN × TreeN))
    (ha : aligned t rs) (hd : distinctAge rs) :
    E p x = booked p c b x rs + E p (stripList p (recordModes p c (later d rs)) (U x (t+d))) := by
    have h := finite_archive_balance p c b x (t+d) (later d rs)
        (later_aligned t d rs ha) (later_distinct d rs hd)
    rwa [later_booked] at h

end CNNA.SharedRecordCost
