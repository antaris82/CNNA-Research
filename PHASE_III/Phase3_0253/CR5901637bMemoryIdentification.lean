import Phase3_0253.CR5901637bMemoryEvidence
import Phase3_0253.CR5901637bObservableGram
import Phase3_0253.CR5901637bWindowExact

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

theorem iterate (weak first : Bool) (n : TreeN) :
    cnnaMemory_iter p (F weak) n (M first) = E weak first n := by
    induction n with
    | nil => rfl
    | cons e n ih =>
        cases e
        change F weak (cnnaMemory_iter p (F weak) n (M first)) = F weak (E weak first n)
        rw [ih]

theorem finite_horizon (ht : (𝟙+r)*t=𝟙) (weak : Bool) :
    ∃ expr : TreeN → R181ResponseExpr, StrongProduct.Stages p expr (F weak) ∧
        ∀ m n, TreeN.PathLE m n → ∀ first,
        cnnaMemory_iter p (r181ResponseEval p (expr n)) m (M first) = E weak first m := by
    obtain ⟨e,he⟩ := corrected_finite p c b t weak
    refine ⟨fun n => .product e (StrongProduct.paired p c b n),?_,?_⟩
    · exact StrongProduct.compose p _ _ (correct p c b t weak) T
        (StrongProduct.fixed p _ (correct_pair p c b t ht weak) e he) (StrongProduct.paired_stages p c b)
    · intro m n hm first
      exact (WindowExact.horizon p c b t weak e he ht m n hm first).trans
          (iterate p c b t weak first m)

theorem complete (ht : (𝟙+r)*t=𝟙) (weak first : Bool) :
    ObservableGram.Complete p c b (E weak first) :=
    ⟨unit p c b t ht weak first,stationary p c b t ht weak first,
        ObservableGram.from_outputs p c b _ _ (observed p c b t ht weak first)⟩

theorem forced_projection (ht : (𝟙+r)*t=𝟙) (weak : Bool)
    (x : TreeN → V p) (h₀ : x o = U) (hu : ∀ i, B p (x i) (x i) = 𝟙)
    (hs : ∀ i j, B p (x (s i)) (x (s j)) = B p (x i) (x j))
    (he : ∀ i j, atOut p c (x i) j =
        atOut p c (orbit p c b (orders weak false) U i) j) (i : TreeN) :
    B p U (x i) = D i * (if orders weak false i then κ else 𝟙) := by
    have hc : ObservableGram.Complete p c b x :=
        ⟨hu,hs,ObservableGram.from_outputs p c b _ _ he⟩
    have h₁ := ObservableGram.unique p c p c b x (E weak false) hc
        (complete p c b t ht weak false)
        (fun m j => (he m j).trans (observed p c b t ht weak false m j).symm) o i
    rw [h₀] at h₁
    exact h₁.trans (amplitude p c b t ht weak false i).1

theorem first_price (ht : (𝟙+r)*t=𝟙)
    (x : TreeN → V p) (h₀ : x o = U) (hu : ∀ i, B p (x i) (x i) = 𝟙)
    (hs : ∀ i j, B p (x (s i)) (x (s j)) = B p (x i) (x j))
    (he : ∀ i j, atOut p c (x i) j =
        atOut p c (orbit p c b (orders true false) U i) j) :
    B p U (x (s o)) = r*κ ∧ r*κ < r := by
    have hp := forced_projection p c b t ht true x h₀ hu hs he (s o)
    change B p U (x (s o)) = r*𝟙*κ at hp
    rw [mul_one] at hp
    refine ⟨hp,?_⟩
    rw [← hp]
    exact ProbeRigidity.strict_shift p c b (orders true false) x h₀ hu (hs o)
        (fun i => he (s i) o) (s o) (by intro hne; cases hne)

theorem silent (d : Seq) (n : TreeN) (e : Bool) :
    B p (M e) (train p c b d n o) = 𝟘 := by
    have hh := disjoint p c b d n o
    cases e
    · exact hh.1
    · simp only [ray,ite_true,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
          hh.1,hh.2,mul_zero,add_zero]

theorem block_pair (d e : Seq) (i j : TreeN) (u v : Bool) :
    let x := train p c b d i o
    let y := train p c b e j o
    B p (A p (S p (D i) (M u)) x) (A p (S p (D j) (M v)) y) =
        (D i*D j)*B p (M u) (M v) + B p x y := by
    intro x y
    have hx : B p x (M v) = 𝟘 :=
        (omegaHaarCompletion_pair_comm _ _ _).trans (silent p c b t d i v)
    have hy : B p (M u) y = 𝟘 := silent p c b t e j u
    rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        hx,hy,mul_zero,add_zero,zero_add,mul_assoc]

theorem ray_gram (ht : (𝟙+r)*t=𝟙) (u v : Bool) :
    B p (M u) (M v) = if u = v then 𝟙 else κ := by
    have he : B p U (M true) = κ := by
        rw [ray,ite_eq_left (show true = true from rfl),omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
            omegaHaarCompletion_pair_scale_right,bank_spare,mul_zero,add_zero,cl104_gUU,mul_one]
    cases u <;> cases v
    · exact ray_unit p c b t ht _
    · exact he
    · exact (omegaHaarCompletion_pair_comm _ _ _).trans he
    · exact ray_unit p c b t ht _

theorem corrected_gram (ht : (𝟙+r)*t=𝟙) (weak first other second : Bool) (i j : TreeN) :
    let d := orders weak first
    let e := orders other second
    B p (E weak first i) (E other second j) +
        (D i*D j)*(𝟙 + -(if d i = e j then 𝟙 else κ)) =
        B p (orbit p c b d U i) (orbit p c b e U j) := by
    intro d e
    have he := block_pair p c b t d e i j false false
    have hn : M false = U := rfl
    rw [hn,cl104_gUU,mul_one] at he
    rw [reference,reference,he,unrolled p c b t ht,unrolled p c b t ht,block_pair,
        ray_gram p c b t ht]
    have balance (u v w : K) : u*v+w+u*(𝟙 + -v)=u+w := by
        rw [left_distrib,mul_one,mul_neg,add_right_comm,← add_assoc (u*v),add_right_comm (u*v),
            add_neg_cancel,zero_add]
    exact balance _ _ _

end CNNA.MemoryLaw
