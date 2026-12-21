import Phase3_0253.CR5901637bMemoryHistory
import Phase3_0253.CR5901637bAncestorLink
import Phase3_0253.CR5901637bStrongProduct
import Phase3_0253.CR5901637bResidualGram

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent CNNA.PairedRadiation CNNA.EmissionBalance
open CNNA.FeedbackLaw CNNA.MemoryGeometry CNNA.WeightedPair

namespace CNNA.MemoryLaw

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "K" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
variable (p : N) (c : Ports) (b : TreeN) (t : K)
local notation "g" => c.g.first
local notation "h" => c.g.second
local notation "X" => ffLateralOut p g (s o)
local notation "Y" => ffLateralOut p h (s o)
local notation "U" => cl104U p g c.k
local notation "W" => spare p c
local notation "T" => run p c b
local notation "a" => cl104A b
local notation "q" => cl104Beta b
local notation "r" => (a*a)
local notation "D" => cl104Pow r
local notation "M" => ray p c b t
local notation "L" => leak p c b
local notation "J" => MemoryGeometry.flip p c b t

local notation "F" => drive p c b t
local notation "Seq" => TreeN → Bool
local notation "E" => evolve p c b t
local notation "η" => AncestorSynthesis.ancestor p c.g.first.node c.g.first.arity
local notation "κ" => (t*(a+a))
local notation "σ" => (t*(q*q))

theorem normalizer : ∃ t : K, (𝟙+r)*t=𝟙 := by
    have hh := DirectionWalk.positive b false
    rw [DirectionWalk.length_sq] at hh
    exact TreeR.exists_inv_of_apart (Or.inr hh)

theorem normalizer_unique (ht : (𝟙+r)*t=𝟙) (u : K) (hu : (𝟙+r)*u=𝟙) : t = u := by
    have hpos := DirectionWalk.positive b false
    rw [DirectionWalk.length_sq] at hpos
    exact TreeR.mul_left_cancel_of_apart (Or.inr hpos) (ht.trans hu.symm)

theorem corrected_finite (weak : Bool) :
    ∃ e : R181ResponseExpr, ∀ x, r181ResponseEval p e x = correct p c b t weak x := by
    cases weak
    · exact AncestorLink.leak_expr p c b
    · exact AncestorLink.combined_expr p c b t

theorem reach (ht : (𝟙+r)*t=𝟙) (weak : Bool) :
    (∃ e : TreeN → R181ResponseExpr, StrongProduct.Stages p e (F weak)) ∧
    (∀ e : R181ResponseExpr, F weak ≠ r181ResponseEval p e) ∧
    (∀ w : List OmegaHaarAnchorIndex, F weak ≠ p3psWord p w) := by
    obtain ⟨e,he⟩ := corrected_finite p c b t weak
    have hh := correct_pair p c b t ht weak
    exact ⟨StrongProduct.corrected p c b _ hh e he,
        StrongProduct.corrected_not_finite p c b _ hh e he,
        StrongProduct.corrected_not_word p c b _ hh e he⟩

theorem realizes (ht : (𝟙+r)*t=𝟙) (weak first : Bool) :
    ResidualGram.Realizes p c b (F weak) (fun i => M (orders weak first i)) (orders weak first) :=
    ⟨fun _ => ray_unit p c b t ht _,fun _ => ray_blank p c b t _ o,
        pair p c b t ht weak,fun i => on_ray p c b t ht weak (orders weak first i)⟩

theorem amplitude (ht : (𝟙+r)*t=𝟙) (weak first : Bool) (n : TreeN) :
    B p U (E weak first n) = D n * (if orders weak first n then κ else 𝟙) ∧
    B p W (E weak first n) = D n * (if orders weak first n then σ else 𝟘) := by
    rw [unrolled p c b t ht]
    have he := disjoint p c b (orders weak first) n o
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
        he.1,he.2,add_zero,add_zero]
    cases orders weak first n <;>
        simp only [ray,ite_true,Bool.false_eq_true,ite_false,omegaHaarCompletion_pair_add_right,
            omegaHaarCompletion_pair_scale_right,cl104_gUU,spare_bank,bank_spare,spare_unit,
            mul_one,mul_zero,add_zero,zero_add,and_self]

def regional (x : V p) : K := stock p c x + B p W x * B p W x

theorem regional_balance (ht : (𝟙+r)*t=𝟙) (weak first : Bool) (n : TreeN) :
    regional p c (E weak first n) = D n * D n := by
    have hh := DirectionWalk.is_turn b t ht false true
    rw [DirectionWalk.increment] at hh
    change κ*κ + σ*σ = 𝟙 at hh
    have hp := amplitude p c b t ht weak first n
    rw [regional,stock,hp.1,hp.2]
    cases orders weak first n
    · simp only [Bool.false_eq_true,ite_false,mul_one,mul_zero,add_zero]
    · simp only [ite_true]
      rw [square_factor (D n) κ,square_factor (D n) σ,← left_distrib,hh,mul_one]

theorem budget (ht : (𝟙+r)*t=𝟙) (weak first : Bool) (n : TreeN) :
    window n (slot p c (E weak first n)) + regional p c (E weak first n) = 𝟙 := by
    have ha := snapshot p c b (orders weak first) U (bank_clean p c) (bank_empty p c) n
    dsimp only at ha
    rw [power_stock p c b _ _ (bank_clean p c) (bank_empty p c),stock,cl104_gUU,mul_one,mul_one] at ha
    rw [regional_balance p c b t ht]
    have hs : slot p c (E weak first n) =
        slot p c (orbit p c b (orders weak first) U n) := by
        funext j
        rw [slot,slot,observed p c b t ht]
    rw [hs]
    exact ha

theorem ancestors (ht : (𝟙+r)*t=𝟙) (weak first : Bool) (n : TreeN) :
    let x := E weak first n
    let y := orbit p c b (orders weak first) U n
    (∀ e, e ≠ c.k → ∀ j, B p (η e j) x = B p (η e j) y) ∧
    B p (η c.k o) x = B p (η c.k o) y ∧
    (B p (η c.k (s o)) x = B p (η c.k (s o)) y ↔ orders weak first n = false) := by
    dsimp only
    rw [unrolled p c b t ht,reference]
    refine ⟨fun e he j => AncestorLink.arm_invariant p c b t e he j _ _ _,
        AncestorLink.bank_root_invariant p c b t _ _ _,?_⟩
    cases orders weak first n
    · exact ⟨fun _ => rfl,fun _ => rfl⟩
    · have hp := power_pos b n
      have hn : D n ≠ 𝟘 := by
        intro he
        rw [he] at hp
        exact TreeR.lt_irrefl _ hp
      exact ⟨fun he => False.elim (AncestorLink.bank_changed p c b t ht _ hn _ he),
          fun he => by cases he⟩

theorem choice_symmetry (ht : (𝟙+r)*t=𝟙) (weak : Bool) :
    IntrinsicOrder.reflect p c (F weak U) ≠ F weak (IntrinsicOrder.reflect p c U) := by
    rw [IntrinsicOrder.bank]
    intro he
    have hp := IntrinsicOrder.fixed_read p c _ he
    have hv : atOut p c (F weak U) o = (q,a*q) := by
        have h₀ := observed p c b t ht weak false (s o) o
        have h₁ := (forward p c b U (bank_empty p c)).1
        rw [cl104_gUU,mul_one] at h₁
        exact h₀.trans h₁
    rw [hv] at hp
    exact IntrinsicOrder.unequal_components b _ (cl104_beta_ne_zero b) hp

end CNNA.MemoryLaw
