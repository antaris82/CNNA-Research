import BornOutcome
import ReducedScores

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.JointStep CNNA.SixArmBudget CNNA.SixArmDecision CNNA.FiniteGain
open CNNA.BornSparse CNNA.BornBounds
namespace CNNA.BornMixed

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "D" => r173RotationNorm
local notation "E" => (fun k => (ofQ (eps k) : F))
local infix:50 " ≤ₚ " => TreeN.PathLE

def output (b : TreeN) (u : C) (w : State) (α : F) (n : TreeN) : F :=
    α*(book plus b u w n + book minus b u w n)

def observed (p : N) (c : SixArm.Site) (x : V p) (b : TreeN) (u : C) (α : F) (n : TreeN) : F :=
    α*(SixArm.score p c b u plus x n + SixArm.score p c b u minus x n)

theorem observed_eq (p : N) (c : SixArm.Site) (x : V p) (b : TreeN) (u : C)
        (hu : r173RotationUnit u) (α : F) :
        observed p c x b u α = output b u (SixArm.read p c x) α := by
    apply funext
    intro n
    rw [observed,SixArm.score_eq p c b u hu,SixArm.score_eq p c b u hu,output]

theorem norm_cmp (x y : C) (t i : F) (hi : 𝟘 ≤ i) (hti : t*i = 𝟙) :
        D y ≤ D x + (t*D x+(𝟙+i)*D (c106Diff x y)) := by
    have h := TreeR.add_le_add (ReducedScores.scalar x.1 y.1 t i hi hti)
        (ReducedScores.scalar x.2 y.2 t i hi hti)
    rw [add_add_add_comm,add_add_add_comm (t*_),← left_distrib,← left_distrib] at h
    exact h

theorem bounded (b : TreeN) (u : C) (hu : r173RotationUnit u)
        (w : State) (B : F) (hB : ConvergesTo (inputPrefix w.inlet) B) (n : TreeN) :
        inputPrefix w.inlet n ≤ B ∧ inputPrefix w.inlet n ≤ D w.x + B ∧
        D w.x ≤ D w.x + B ∧ D (run b u w n).x ≤ D w.x + B := by
    have h := TreeR.lub_of_monotone_converges (f:=inputPrefix w.inlet)
        (fun _ _ h => prefix_mono _ h) hB
    have hn := h.1 _ ⟨n,rfl⟩
    have he := TreeR.add_le_add (norm_nonneg w.x) hn
    rw [zero_add] at he
    have hx := TreeR.add_le_add_left (D w.x) (TreeR.le_trans (input_nonneg _ _) hn)
    rw [add_zero] at hx
    exact ⟨hn,he,hx,TreeR.le_trans (active_budget b u hu w n) (TreeR.add_le_add_left _ hn)⟩

theorem front (b : TreeN) (u : C) (hu : r173RotationUnit u)
        (w : State) (B : F) (hB : ConvergesTo (inputPrefix w.inlet) B) (n : TreeN)
        (α : F) (ha : 𝟘 ≤ α) (hT : α*(D w.x+B) = 𝟙)
        (t i : F) (ht : 𝟘 ≤ t) (hi : 𝟘 ≤ i) (hti : t*i=𝟙) :
        output b u w α n ≤ α*B + (t + gain b n * ((𝟙+i)+𝟙)) := by
    let T := D w.x+B
    let g := gain b n
    let z := (run b u w n).x
    obtain ⟨h0,h1,h2,h3⟩ := bounded b u hu w B hB n
    have hg := gain_nonneg b n
    have hu1 := c109_add_nonneg (TreeR.le_of_lt TreeR.zero_lt_one) hi
    have hd := TreeR.le_trans (error_bound b u hu w n) (TreeR.mul_le_mul_of_nonneg_left hg h1)
    have h := TreeR.le_trans (norm_cmp z (coast b u w.x n) t i hi hti)
        (TreeR.add_le_add_left _ (TreeR.add_le_add (TreeR.mul_le_mul_of_nonneg_left ht h3)
            (TreeR.mul_le_mul_of_nonneg_left hu1 hd)))
    have hh := TreeR.add_le_add h (TreeR.mul_le_mul_of_nonneg_left hg h2)
    have hv : D (coast b u w.x n) + gain b n * D w.x = D w.x := by
        rw [coast,quiet_power b u hu,gain,right_distrib,one_mul,neg_mul,
            add_left_comm,add_neg_cancel,add_zero]
    rw [hv,add_assoc (D z),add_assoc (t*_),← mul_assoc (𝟙+i),← right_distrib,← right_distrib,
        mul_comm (𝟙+i)] at hh
    have hk : D w.x ≤ D z + (t+g*((𝟙+i)+𝟙))*T := by
        rw [left_distrib g,mul_one]
        exact hh
    have h4 := TreeR.add_le_add hk h0
    rw [← prefix_balance b u hu w n,add_comm (D _),add_assoc (D z),add_comm (D z),
        add_comm (_*T)] at h4
    have h5 := TreeR.mul_le_mul_of_nonneg_left ha (drop_right h4)
    rw [left_distrib α B,mul_comm _ T,← mul_assoc α T,hT,one_mul] at h5
    exact h5

theorem pulse_formula (b : TreeN) (u : C) (w : State) (n : TreeN) :
        pulse b u w n = cadd (scale (cl104Beta b) (run b u w n).x) (scale (cl104A b) (w.inlet n)) := by
    change (collision b u ((run b u w n).x,(run b u w n).inlet o)).2 = _
    rw [inlet_clock,TreeN.add_zero]
    rfl

theorem distribute {α x y z : F} (h : α*y ≤ z) (hx : 𝟘 ≤ x) :
        α*(x*y) ≤ x*z := by
    rw [← mul_assoc,mul_comm α,mul_assoc]
    exact TreeR.mul_le_mul_of_nonneg_left hx h

theorem pulse_bound (b : TreeN) (u : C) (hu : r173RotationUnit u)
        (w : State) (B : F) (hB : ConvergesTo (inputPrefix w.inlet) B) (n : TreeN)
        (α : F) (ha : 𝟘 ≤ α) (hT : α*(D w.x+B) = 𝟙) :
        α*D (pulse b u w n) ≤ (𝟙+𝟙)*(gain b (s o) + α*D (w.inlet n)) := by
    let x := scale (cl104Beta b) (run b u w n).x
    let y := scale (cl104A b) (w.inlet n)
    have h := TreeR.add_le_add_left (D (cadd x y)) (norm_nonneg (c106Diff x y))
    rw [add_zero,c106_parallelogram] at h
    have h0 := TreeR.mul_le_mul_of_nonneg_left ha h
    rw [← mul_assoc α (𝟙+𝟙),mul_comm α (𝟙+𝟙),mul_assoc (𝟙+𝟙),left_distrib α] at h0
    have h1 := TreeR.mul_le_mul_of_nonneg_left ha (bounded b u hu w B hB n).2.2.2
    rw [hT] at h1
    have hx : α*D x ≤ gain b (s o) := by
        have hh := distribute h1 (c109_mul_self_nonneg (cl104Beta b))
        rw [mul_one] at hh
        unfold x
        rw [BornOutcome.first,scale_norm]
        exact hh
    have hy : α*D y ≤ α*D (w.inlet n) := by
        have hh := mul_right (norm_nonneg (w.inlet n))
            (TreeR.le_of_lt (native_outlet_survival_interval b).2)
        rw [one_mul] at hh
        unfold y
        rw [scale_norm]
        exact TreeR.mul_le_mul_of_nonneg_left ha hh
    rw [pulse_formula]
    exact TreeR.le_trans h0 (TreeR.mul_le_mul_of_nonneg_left
        (add_nn (TreeR.le_of_lt TreeR.zero_lt_one) (TreeR.le_of_lt TreeR.zero_lt_one))
        (TreeR.add_le_add hx hy))

theorem late (b : TreeN) (u : C) (hu : r173RotationUnit u)
        (w : State) (B : F) (hB : ConvergesTo (inputPrefix w.inlet) B)
        (α : F) (ha : 𝟘 ≤ α) (hT : α*(D w.x+B) = 𝟙)
        (m : TreeN) (l : F) (hl : ∀ n, m ≤ₚ n → α*D (w.inlet n) ≤ l) :
        Tail (output b u w α) m ((gain b (s o) + l) + (gain b (s o) + l)) := by
    intro n hn
    have hh := pulse_bound b u hu w B hB n α ha hT
    rw [right_distrib,one_mul] at hh
    have h := TreeR.add_le_add_left (gain b (s o)) (hl n hn)
    rw [output,book_succ,book_succ,add_add_add_comm,split,left_distrib,add_comm]
    exact TreeR.add_le_add_left _ (TreeR.le_trans hh (TreeR.add_le_add h h))

theorem common_tail (p : N) (x : V p) (L : F) (j : TreeN) :
        ∃ m : TreeN, ∀ c : SixArm.Site, ∀ n, m ≤ₚ n →
        ∀ α, 𝟘 ≤ α → α ≤ L → α*D (SixArm.inlet p c x n) ≤ E j := by
    obtain ⟨l,hl⟩ := ReducedScores.dyadic L j
    obtain ⟨m,hm⟩ := FixedOmega.single_source p x l
    refine ⟨m,?_⟩
    intro c n hn α ha hL
    obtain ⟨k,hk⟩ := TreeN.exists_of_le hn
    have hh := (hm c).1 k (s o)
    change D (SixArm.inlet p c x (k+(m+o))) + 𝟘 ≤ E l at hh
    rw [TreeN.add_zero,TreeN.add_comm,← hk,add_zero] at hh
    exact TreeR.le_trans (TreeR.mul_le_mul_of_nonneg_left ha hh)
        (TreeR.le_trans (mul_right (by rw [← ofQ_zero]; exact ofQ_le_ofQ (eps_nonneg _)) hL) hl)

theorem common_front (m j : TreeN) :
        ∃ M : TreeN, ∀ b, M ≤ₚ b → ∀ u, r173RotationUnit u →
        ∀ (w : State) B, ConvergesTo (inputPrefix w.inlet) B →
        ∀ α, 𝟘 ≤ α → α*(D w.x+B) = 𝟙 → output b u w α m ≤ α*B + E j := by
    have hp : 𝟘 < E (s j) := by
        rw [← ofQ_zero]
        exact ofQ_lt_ofQ (eps_pos _)
    obtain ⟨i,hi⟩ := TreeR.exists_inv_of_apart (Or.inr hp)
    have hi0 : 𝟘 ≤ i := TreeR.le_of_lt (c109_pos_of_mul_pos hp
        (by rw [mul_comm,hi]; exact TreeR.zero_lt_one : 𝟘 < i*E (s j)))
    obtain ⟨M,hM⟩ := FixedOmega.uniform_gain m ((𝟙+i)+𝟙) (s j)
    refine ⟨M,?_⟩
    intro b hb u hu w B hB α ha hT
    have hg := (hM b hb).1
    rw [zero_add] at hg
    have hh := TreeR.add_le_add_left (E (s j)) hg
    rw [ReducedScores.half] at hh
    exact TreeR.le_trans (front b u hu w B hB m α ha hT _ i (TreeR.le_of_lt hp) hi0 hi)
        (TreeR.add_le_add_left _ hh)

theorem uniform (p : N) (x : V p) (L : F) (j : TreeN) :
        ∃ M : TreeN, ∀ b, M ≤ₚ b → ∀ (c : SixArm.Site) (u : C), r173RotationUnit u →
        ∀ B, ConvergesTo (inputPrefix (SixArm.inlet p c x)) B →
        ∀ α, 𝟘 ≤ α → α ≤ L → α*(D (SixArm.bank p c x)+B) = 𝟙 →
        ∀ k q d, Sparse q (s k) → 𝟘 ≤ d → Within (observed p c x b u α) q d →
        ∀ t, Admissible k (α*B) t → t ≤ d + E j := by
    obtain ⟨m,hm⟩ := common_tail p x L (s j)
    obtain ⟨M,hM⟩ := common_front m j
    obtain ⟨n,hn⟩ := FixedOmega.uniform_gain (s o) 𝟙 (s j)
    refine ⟨TreeN.maxN M n,?_⟩
    intro b hb c u hu B hB α ha hL hT k q d hs hd hw t ht
    have h1 := hM b (TreeN.le_trans (TreeN.le_maxN_left _ _) hb) u hu (SixArm.read p c x) B hB α ha hT
    have h2 := (hn b (TreeN.le_trans (TreeN.le_maxN_right _ _) hb)).1
    change gain b (s o) * 𝟙 ≤ _ at h2
    rw [zero_add,mul_one] at h2
    have h3 := TreeR.add_le_add_right (E (s j)) h2
    rw [ReducedScores.half] at h3
    have hp := late b u hu (SixArm.read p c x) B hB α ha hT m (E (s j))
        (fun i h => hm c i h α ha hL)
    rw [observed_eq p c x b u hu] at hw
    have hh : 𝟘 ≤ gain b (s o) + E (s j) := add_nn (gain_nonneg b _)
        (by rw [← ofQ_zero]; exact ofQ_le_ofQ (eps_nonneg _))
    exact lower_front hw hp hs hd (add_nn hh hh) (TreeR.add_le_add h3 h3) h1 ht

end CNNA.BornMixed
