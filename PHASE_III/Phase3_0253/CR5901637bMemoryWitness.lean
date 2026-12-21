import Phase3_0253.CR5901637bPortWitness
import Phase3_0252.CRbb48f6c0MarkArity
import Phase3_0253.CR5901637bMemoryIdentification
import Phase3_0253.CR5901637bMemorySpectrum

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

def compatible (weak : Bool) (x : K) : Prop :=
    ∃ (f f' : V p → V p) (e : TreeN → R181ResponseExpr),
      (∀ u v, B p (f u) (f v) = B p u v) ∧
      (∀ u, f' (f u) = u ∧ f (f' u) = u) ∧
      StrongProduct.Stages p e f ∧
      (∀ i j, atOut p c (cnnaMemory_iter p f i U) j =
          atOut p c (orbit p c b (orders weak false) U i) j) ∧
      B p U (f U) = x

theorem sharp (ht : (𝟙+r)*t=𝟙) (weak : Bool) (x : K) :
    compatible p c b weak x ↔ x = (if weak then r*κ else r) := by
    have reduce : D (s o) * (if orders weak false (s o) then κ else 𝟙) =
        (if weak then r*κ else r) := by
        cases weak
        · change (r*𝟙)*𝟙 = r
          rw [mul_one,mul_one]
        · change (r*𝟙)*κ = r*κ
          rw [mul_one]
    constructor
    · rintro ⟨f,_,_,hp,_,_,hr,hx⟩
      let z := fun n => cnnaMemory_iter p f n U
      have hh := ObservableGram.by_isometry p c b z f hp (cl104_gUU p g c.k)
          (fun _ => rfl) (ObservableGram.from_outputs p c b z _ hr)
      exact hx.symm.trans ((forced_projection p c b t ht weak z rfl hh.unit hh.shift hr (s o)).trans reduce)
    · intro hx
      obtain ⟨e,he,_⟩ := finite_horizon p c b t ht weak
      refine ⟨F weak,inverse p c b t weak,e,pair p c b t ht weak,reversible p c b t ht weak,he,?_,?_⟩
      · intro i j
        have hh : cnnaMemory_iter p (F weak) i U = E weak false i := iterate p c b t weak false i
        rw [hh,observed p c b t ht]
      · exact (amplitude p c b t ht weak false (s o)).1.trans (reduce.trans hx.symm)

include p c in
theorem alternating_below (ht : (𝟙+r)*t=𝟙) : r*κ < r :=
    (first_price p c b t ht (E true false) rfl (unit p c b t ht true false)
        (stationary p c b t ht true false) (observed p c b t ht true false)).2

theorem sharp_alternative :
    ∃ u : K, u < r ∧
      (∀ x, compatible p c b false x ↔ x = r) ∧
      (∀ x, compatible p c b true x ↔ x = u) ∧
      (𝟙 + -(r*r))*(r + -u) =
          r*(OrbitRigidity.contrast b * OrbitRigidity.contrast b) := by
    obtain ⟨t,ht⟩ := normalizer b
    refine ⟨r*(t*(a+a)),alternating_below p c b t ht,sharp p c b t ht false,sharp p c b t ht true,?_⟩
    rw [← ResidualGram.compensation b t ht,mul_left_comm r (𝟙 + -(r*r)),left_distrib r 𝟙,mul_neg r,mul_one]

theorem same_first_output (ht : (𝟙+r)*t=𝟙) :
    atOut p c (F false U) o = atOut p c (F true U) o ∧
    regional p c (F false U) = regional p c (F true U) ∧
    F false U ≠ F true U := by
    refine ⟨(BankPath.fresh p c b t ht false false).trans
        (BankPath.fresh p c b t ht true false).symm,
        (regional_balance p c b t ht false false (s o)).trans
        (regional_balance p c b t ht true false (s o)).symm,?_⟩
    intro he
    have hz : B p W (F false U) = r*𝟙*𝟘 := (amplitude p c b t ht false false (s o)).2
    have hw : B p W (F true U) = r*𝟙*σ := (amplitude p c b t ht true false (s o)).2
    rw [he,hw,mul_zero] at hz
    have hpos := power_pos b (s o)
    have hn : r*𝟙 ≠ 𝟘 := r171Positive_ne_zero _ hpos
    exact TreeR.mul_ne_zero' hn (BankPath.sine_ne b t ht) hz

theorem predicts_next (ht : (𝟙+r)*t=𝟙) (weak first : Bool) (n : TreeN) :
    B p W (E weak first n) = 𝟘 ↔ orders weak first n = false := by
    rw [(amplitude p c b t ht weak first n).2]
    cases orders weak first n
    · exact ⟨fun _ => rfl,fun _ => mul_zero _⟩
    · have hne := TreeR.mul_ne_zero' (r171Positive_ne_zero _ (power_pos b n)) (BankPath.sine_ne b t ht)
      exact ⟨fun he => False.elim (hne he),fun he => by cases he⟩

theorem same_star_excluded : ¬ MarkArity.twoAxes p c.g.first.arity := by
    intro he
    have hu := (MarkArity.two_axes_iff p _).mp he
    have hn := (PortWitness.exists_iff TreeN.one).mp ⟨c,hu⟩
    exact TreeN.ne_of_lt
        (TreeN.lt_of_lt_of_le (TreeN.lt_trans (TreeN.lt_succ_self (s o)) (TreeN.lt_succ_self (s (s o)))) hn)
        (by rfl)

theorem matched_site (hb : TreeN.PathLE (s (s (s o))) b) :
    ∃ c : Ports, c.g.first.arity = b ∧ ¬ MarkArity.twoAxes p b ∧
        ∃ x : K, x < r ∧ compatible p c b true x ∧ compatible p c b false r := by
    obtain ⟨c,hc⟩ := PortWitness.exists_at b hb
    obtain ⟨x,hx,h₁,h₂,_⟩ := sharp_alternative p c b
    exact ⟨c,hc,by rw [← hc]; exact same_star_excluded p c,x,hx,(h₂ _).mpr rfl,(h₁ _).mpr rfl⟩

end CNNA.MemoryLaw
