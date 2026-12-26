import Phase3_0265.SparseSequence
import Phase3_0265.BoundedSynthesis
import Phase3_0265.SparsePrice

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent (mode)
open CNNA.SixArm (Site)
open CNNA.LoadedContact
open CNNA.InfiniteBlocks (offset mono grows trim small_error frozen preserved_prefix)

namespace CNNA.Sparse

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "A" => omegaHaarCompletion_add
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "D" => omegaHaarCompletion_difference
local notation "δ" => (eps : TreeN → QStar)
local infix:50 " ≤ₚ " => TreeN.PathLE
local infix:50 " <ₚ " => TreeN.PathLT
set_option maxHeartbeats 450000
set_option maxRecDepth 4096

variable (p : N) (c : Site) (b : TreeN)
local notation "W" => ffLateralIn p c.g.second
local notation "O" => orbit p c b
local notation "M₀" => meter p c
local notation "Y" => trim p c
local notation "I" => ClosedReturn.slot p c.toPorts
local notation "R" => loaded p c
local notation "Q" => ClockCharge.levelSum p (ClockInlet.inlet c.g.second)

theorem realize (r : F) :
    ∃ y : V p, let x := A p (R r 𝟙) y
        reads p c x ∧ M₀ x = (r,𝟘) ∧ pilot p c x = 𝟙 ∧ feed p c x o = 𝟘 ∧
        E p x = r*r+𝟙+E p y := by
    obtain ⟨y,hL,hI,hW⟩ := synthesis p c signal budget
        ⟨fun j => constSeq (value j),fun _ => rfl⟩
    let x := A p (R r 𝟙) y
    have hh := initialized p c r 𝟙 𝟘 o
    rw [pulse_zero] at hh
    have hm : M₀ x = (r,𝟘) ∧ pilot p c x = 𝟙 ∧ feed p c x o = 𝟘 := by
        change _ ∧ _ ∧ I x = _
        unfold meter pilot ClosedReturn.slot x
        simp only [omegaHaarCompletion_pair_add_right,hL,hI,add_zero]
        exact hh
    refine ⟨y,?_,hm.1,hm.2.1,hm.2.2,?_⟩
    · intro k i j hi hj
      simp only [loaded,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
          inlet_orth,mul_zero,zero_add,hW _ _ hj,chosen k i j hi hj]
    · have hxy : B p (R r 𝟙) y = 𝟘 := by
          simp only [loaded,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
              hL,mul_zero,zero_add]
      have hv := exact_budget p c o r 𝟙 𝟘 o o
      rw [pulse_zero,one_mul,zero_mul,add_zero] at hv
      have he : E p (R r 𝟙) = r*r + 𝟙 := hv
      rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_add_left,
          omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
          omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self,
          omegaHaarCompletion_pair_comm p y,hxy,add_zero,zero_add,he]

theorem fixed_finite_moment (r : F) :
    ∃ x : V p, reads p c x ∧ M₀ x = (r,𝟘) ∧ pilot p c x = 𝟙 ∧
        (∀ n, E p (O x n) = E p x) ∧
        ConvergesTo (fun n => ClosedReturn.activeEnergy p c.toPorts (O x n)) 𝟘 ∧
        (∀ m, joint p c x m ≤ ofQ (natCast (twoPow (s (s o))) : QStar)) ∧
        (∀ a m n, offset (offset (s (s a))) ≤ₚ m → m ≤ₚ n →
            Q m x ≤ Q n x ∧ Q n x ≤ Q m x + ofQ (δ a) ∧
            joint p c x n ≤ joint p c x m + ofQ (δ a)) ∧
        (∀ k, outlet p c (O x (time (k+k))) = 𝟘 ∧
            outlet p c (O x (time (s (k+k)))) = r*r) ∧
        ∀ a : TreeN, ∃ m, ∀ k, m ≤ₚ k →
            let l := offset (offset (k+k))
            let n := time (s (k+k))
            E p (D p x (Y x l)) ≤ ofQ (δ a) ∧
            (∀ i, i ≤ₚ s l → M₀ (O (Y x l) i) = M₀ (O x i)) ∧
            (∀ j, s l ≤ₚ j → outlet p c (O (Y x l) j) = 𝟘) ∧
            outlet p c (O x n) = r*r := by
    obtain ⟨y,hx,hr,hp,hf,_⟩ := realize p c r
    let x := A p (R r 𝟙) y
    have hh : M₀ (O x (s o)) = (r,𝟘) := (hold p c b x o hf).trans hr
    have hw := alternating p c b x hx hp r hh
    refine ⟨x,hx,hr,hp,orbit_energy p c b x,simultaneous_decay p c b x,
        both p c x hx,uniform_tail p c x hx,hw,?_⟩
    intro a
    obtain ⟨m,hm⟩ := small_error p c x a
    refine ⟨m,fun k hk => ?_⟩
    have hl := TreeN.le_trans hk (TreeN.le_trans (TreeN.le_add k k)
        (TreeN.le_trans (grows (k+k)) (grows (offset (k+k)))))
    refine ⟨hm _ hl,preserved_prefix p c b x _,?_,(hw k).2⟩
    intro j hj
    rw [outlet,frozen p c b x _ _ hj]
    exact (hw k).1

end CNNA.Sparse
