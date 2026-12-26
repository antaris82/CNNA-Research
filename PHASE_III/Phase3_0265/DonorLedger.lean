import Phase3_0265.CycleMargins

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent (mode)
open CNNA.SixArm (Site)
open CNNA.ClosedReturn

namespace CNNA.Radiative.DonorReload

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "P" => omegaHaarCompletion_reminimize
local notation "Z" => omegaHaarCompletion_zero
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
variable (p : N) (c : Site) (b : TreeN)
local notation "L" => mode p c.g.first c.l
local notation "M" => L (s (s (s o)))
local notation "A" => L o
local notation "J" => L (s (s o))
local notation "K" => cl104U p c.g.first c.k
local notation "Y" => ffLateralOut p c.g.first (s o)
local notation "W" => ffLateralIn p c.g.second
local notation "Y₂" => ffLateralOut p c.g.second
local notation "Q" => SiblingCapture.recordCut c
local notation "U" => run p c b
local notation "H" => next p c b
local notation "G" => Radiative.step p c b
local notation "I" => fresh p c.toPorts
local notation "q" => cl104Beta b
local notation "X" => twoInput p c b q
set_option maxHeartbeats 320000
set_option maxRecDepth 4096

def strip (v x : V p) : V p := D p x (S p (B p v x) v)

theorem strip_pair (v z x : V p) (hz : B p z v = 𝟘) : B p z (strip p v x) = B p z x := by
    unfold strip
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,hz,mul_zero,neg_zero,add_zero]

theorem strip_ledger (v x : V p) (hv : B p v v = 𝟙) :
    E p x = B p v x*B p v x + E p (strip p v x) := by
    rw [← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self]
    unfold strip
    rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
        hv,mul_one,add_neg_cancel,mul_zero,neg_zero,add_zero,
        omegaHaarCompletion_pair_comm p x v]
    rw [add_comm,add_assoc,neg_add_cancel,add_zero]

def stripList : List (V p) → V p → V p
    | [], x => x
    | v::vs, x => stripList vs (strip p v x)

def account : List (V p) → V p → F
    | [], _ => 𝟘
    | v::vs, x => B p v x*B p v x+account vs x

def OrthoList : List (V p) → Prop
    | [] => True
    | v::vs => B p v v = 𝟙 ∧ (∀ z, z ∈ vs → B p z v = 𝟘) ∧ OrthoList vs

theorem account_congr (vs : List (V p)) (x z : V p) (h : ∀ v, v ∈ vs → B p v x = B p v z) :
    account p vs x = account p vs z := by
    induction vs with
    | nil => rfl
    | cons v vs ih =>
        rw [account,account,h v (List.Mem.head _),ih (fun w hw => h w (List.Mem.tail _ hw))]

theorem strip_balance (vs : List (V p)) (x : V p) (hv : OrthoList p vs) :
    E p x = account p vs x + E p (stripList p vs x) := by
    induction vs generalizing x with
    | nil => rw [account,stripList,zero_add]
    | cons v vs ih =>
        obtain ⟨hu,ho,hr⟩ := hv
        rw [strip_ledger p v x hu,ih (strip p v x) hr,account,stripList,add_assoc]
        have he := account_congr p vs (strip p v x) x (fun z hz => strip_pair p v z x (ho z hz))
        rw [he]

theorem strip_region (v x : V p) (hv : P p Q v = Z p) : P p Q (strip p v x) = P p Q x := by
    unfold strip
    rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_scale,hv,
        omegaHaarCompletion_scale_zeroVector,p3gp_difference_zero_right]

theorem strip_list_region (vs : List (V p)) (x : V p) (hv : ∀ z, z ∈ vs → P p Q z = Z p) :
    P p Q (stripList p vs x) = P p Q x := by
    induction vs generalizing x with
    | nil => rfl
    | cons v vs ih =>
        rw [stripList,ih (strip p v x) (fun z hz => hv z (List.Mem.tail _ hz)),strip_region p c v x (hv v (List.Mem.head _))]

def probes : List (V p) := [M,A,J,K,Y]

theorem probe_orth : OrthoList p (probes p c) := by
    have hMA : B p A M = 𝟘 := LoadedContact.apart p c (by decide +kernel)
    have hMJ : B p J M = 𝟘 := LoadedContact.apart p c (by decide +kernel)
    have hAJ : B p J A = 𝟘 := LoadedContact.apart p c (by decide +kernel)
    have hK (j : TreeN) : B p K (L j) = 𝟘 := Radiative.bank_orth p c j
    have hY (j : TreeN) : B p Y (L j) = 𝟘 := other_arm p c c.g.first.out (s o) j (Ne.symm c.fo)
    have hYK : B p Y K = 𝟘 := cl104_gVU p c.g.first c.k c.ko (s o)
    unfold probes OrthoList
    refine ⟨LoadedContact.same p c _,?_,LoadedContact.same p c _,?_,LoadedContact.same p c _,?_,cl104_gUU p c.g.first c.k,?_,cl104_gVV p c.g.first _,?_,True.intro⟩
    · intro z hz
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with h|h|h|h
      · rw [h]; exact hMA
      · rw [h]; exact hMJ
      · rw [h]; exact hK _
      · rw [h]; exact hY _
    · intro z hz
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with h|h|h
      · rw [h]; exact hAJ
      · rw [h]; exact hK _
      · rw [h]; exact hY _
    · intro z hz
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with h|h
      · rw [h]; exact hK _
      · rw [h]; exact hY _
    · intro z hz
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rw [hz]; exact hYK
    · intro z hz
      exact (List.not_mem_nil hz).elim

theorem probes_region_dark (z : V p) (hz : z ∈ probes p c) : P p Q z = Z p := by
    unfold probes at hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with h|h|h|h|h
    · rw [h]; exact SiblingCapture.source_region_dark p c c.l _
    · rw [h]; exact SiblingCapture.source_region_dark p c c.l o
    · rw [h]; exact SiblingCapture.source_region_dark p c c.l _
    · rw [h]; exact SiblingCapture.source_region_dark p c c.k o
    · rw [h]; exact SiblingCapture.source_region_dark p c c.g.first.out (s o)

def remaining (x : V p) : V p := omegaHaarCompletion_residual p Q (stripList p (probes p c) x)

def accounted (x : V p) : F := B p A x*B p A x+(B p J x*B p J x+(B p K x*B p K x+(B p Y x*B p Y x+(E p (P p Q x)+E p (remaining p c x)))))

theorem complete_ledger (x : V p) : E p x = B p M x*B p M x+accounted p c x := by
    have h := strip_balance p (probes p c) x (probe_orth p c)
    have hr := omegaHaarCompletion_reminimize_pythagoras p Q (stripList p (probes p c) x)
    rw [strip_list_region p c _ _ (probes_region_dark p c)] at hr
    rw [hr] at h
    simp only [probes,account,add_zero,add_assoc] at h
    unfold accounted remaining
    exact h

theorem interval_ledger (x : V p) (n : TreeN) :
    B p M x*B p M x+accounted p c x = B p M (U x n)*B p M (U x n)+accounted p c (U x n) := by
    rw [← complete_ledger,← complete_ledger,run_energy]

theorem required_supply (x : V p) (n : TreeN) (available required : F)
    (ha : accounted p c x ≤ available) (hr : required ≤ accounted p c (U x n)) :
    required ≤ B p M x*B p M x+available := by
    have h₀ := TreeR.add_le_add_right (accounted p c (U x n)) (c109_mul_self_nonneg (B p M (U x n)))
    rw [zero_add,← interval_ledger p c b x n] at h₀
    exact TreeR.le_trans hr (TreeR.le_trans h₀ (TreeR.add_le_add_left _ ha))

theorem spent_exact (x : V p) (n : TreeN) :
    B p M x*B p M x + -(B p M (U x n)*B p M (U x n)) = accounted p c (U x n)+ -(accounted p c x) := by
    have h := congrArg (fun z => z + -(B p M (U x n)*B p M (U x n)) + -(accounted p c x)) (interval_ledger p c b x n)
    rw [add_right_comm (B p M x*B p M x) (accounted p c x),add_assoc (B p M x*B p M x + - (B p M (U x n)*B p M (U x n))),add_neg_cancel,add_zero,
        add_right_comm (B p M (U x n)*B p M (U x n)) (accounted p c (U x n)),add_neg_cancel,zero_add] at h
    exact h

end CNNA.Radiative.DonorReload
