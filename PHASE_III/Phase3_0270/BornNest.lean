import Phase3_0270.BornTail

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open LocalStar.SComplex CNNA.PaperFNativeSampling
open CNNA.JointStep CNNA.SixArmBudget CNNA.ReducedScores
open CNNA.BornEffect CNNA.BornTail CNNA.SixArmDecision
namespace CNNA.BornNest

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "W" => omegaHaarCompletion_energy
local notation "Z" => omegaHaarCompletion_zero
local notation "A" => omegaHaarCompletion_add
local notation "D" => r173RotationNorm
local notation "R" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local infix:50 " ≤ₚ " => TreeN.PathLE
local infix:50 " <ₚ " => TreeN.PathLT
set_option maxHeartbeats 400000
set_option maxRecDepth 8192

section Word
variable (p : N) (c : SixArm.Site) (b : TreeN) (u : C)
local notation "T" => SixArm.path p c b u
local notation "P" => effect p c b u
local notation "O" => slots p c
local notation "K" => SixArm.packet p c
local notation "E" => (fun k => (ofQ (eps k) : F))
local notation "Q" => r73HaarSqDist
local notation "score" => SixArm.score p c b u

theorem supported_vector (hu : r173RotationUnit u) (d : Bool) (n : TreeN) (x : V p) :
        let y := P d n x
        y = preparePrefix p c (SixArm.bank p c y) (SixArm.inlet p c y) n := by
    intro y
    have h := StreamSynthesis.projection_balance p c (SixArm.bank p c y)
        (SixArm.inlet p c y) y rfl rfl n
    rw [omegaHaarCompletion_pair_self,← support p c b u hu d n x] at h
    apply (omegaHaarCompletion_difference_zero_iff p _ _).1
    apply (omegaHaarCompletion_pair_definite p _).1
    rw [omegaHaarCompletion_pair_self]
    have hh := congrArg (fun z => z + -W p y) h
    change Q p y _ + W p y + -W p y = W p y + -W p y at hh
    rw [add_assoc,add_neg_cancel,add_zero] at hh
    exact hh

theorem clean (hu : r173RotationUnit u) (d : Bool) (n : TreeN) (x : V p) :
        SixArm.tape p c (P d n x) = fun _ => czero := by
    rw [supported_vector p c b u hu]
    exact (omega_prefix_realization p c _ _ n).2.1

theorem nested_add (hu : r173RotationUnit u) (d : Bool) (m n : TreeN) (x : V p) :
        P d m (P d (m+n) x) = P d m x := by
    have h : O d m (T (P d (m+n) x) m) = O d m (T x m) := by
        apply slots_agree
        intro j hj
        rw [shifted_vector p c b u hu,omegaHaarCompletion_pair_add_right,
            matching p c d m j _ hj,packet_axis,clean p c b u hu]
        have hz : axis d czero = 𝟘 := by
            cases d <;> simp only [axis,czero,neg_zero,add_zero,ite_self]
        rw [hz,zero_add]
    exact congrArg (pull p c b u m) h

theorem nested (hu : r173RotationUnit u) (d : Bool) (m n : TreeN) (x : V p) (h : m ≤ₚ n) :
        P d m (P d n x) = P d m x := by
    obtain ⟨k,rfl⟩ := TreeN.exists_of_le h
    exact nested_add p c b u hu d m k x

theorem distance (hu : r173RotationUnit u) (d : Bool) (m n : TreeN) (x : V p) (h : m ≤ₚ n) :
        Q p (P d n x) (P d m x) = score (weight d) x n + -score (weight d) x m := by
    have he := pythagoras p c b u hu d m (P d n x)
    rw [nested p c b u hu d m n x h,energy p c b u hu,energy p c b u hu] at he
    rw [← he,add_comm,← add_assoc,neg_add_cancel,zero_add]
    rfl

theorem balance (hu : r173RotationUnit u) (d : Bool) (n : TreeN) (x : V p) :
        score (weight d) x n + score (weight (!d)) x n +
            W p (R p (R p x (P (!d) n x)) (P d n x)) = W p x := by
    have h := pythagoras p c b u hu d n (R p x (P (!d) n x))
    have hz (v : V p) : R p v (Z p) = v := by
        apply omegaHaarCompletion_pair_ext p
        intro y
        rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,
            neg_zero,add_zero]
    rw [diff p c b u hu,cross p c b u hu,hz] at h
    rw [← energy p c b u hu,← energy p c b u hu,add_comm (W p (P d n x)),add_assoc,h,
        pythagoras p c b u hu]


theorem cauchy (hu : r173RotationUnit u) (d : Bool) (x : V p) (μ : TreeN → TreeN)
        (hc : RCauchyMod (score (weight d) x) μ) :
        OmegaPinnedRealEnergyCauchy (fun n => omegaHaarNamedEnergyCompletion_pinned p (P d n x)) μ := by
    apply (r73_haarCauchy_iff_sqDist p (fun n => P d n x) μ).2
    intro k n m hn hm
    have hb (i j : TreeN) (hi : μ k ≤ₚ i) (hj : μ k ≤ₚ j) :
            score (weight d) x i + -score (weight d) x j ≤ E k := by
        have hh := TreeR.add_le_add_right (-score (weight d) x j) (hc k i j hi hj)
        rw [add_comm (score (weight d) x j) _,add_assoc,add_neg_cancel,add_zero] at hh
        exact hh
    rcases TreeN.le_total m n with h|h
    · rw [distance p c b u hu d m n x h]
      exact hb n m hn hm
    · rw [p3g_sqdist_symm,distance p c b u hu d n m x h]
      exact hb m n hm hn

theorem modulus (hu : r173RotationUnit u) (d : Bool) (x : V p) :
        ∃ μ, RCauchyMod (score (weight d) x) μ := by
    induction x using Quotient.ind with
    | _ X =>
        let y := omegaHaarNamedEnergy_class p X
        obtain ⟨I,hIC,hI⟩ := inlet_total_exists p c y
        let l := omegaLedger p c b u hu y I hI
        obtain ⟨t,ht⟩ := TreeR.archimedean (D (SixArm.bank p c y) + I)
        have hbound := named_reserve_bound p c b u hu X I hI hIC t (TreeR.le_of_lt ht)
        obtain ⟨hL,hS⟩ := ledger_cauchy l (reserveMod p X b t) hbound
        refine ⟨reserveMod p X b t,?_⟩
        cases d
        · have e : score (weight false) y = l.left :=
            funext (fun n => ((omega_ledger_reads p c b u hu y I hI n).1).symm)
          exact e.symm ▸ hL
        · have e : score (weight true) y = l.right :=
            funext (fun n => ((omega_ledger_reads p c b u hu y I hI n).2.1).symm)
          exact e.symm ▸ hS

end Word
end CNNA.BornNest
