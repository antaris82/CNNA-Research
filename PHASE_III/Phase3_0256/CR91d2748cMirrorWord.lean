import Phase3_0256.CR91d2748cCoherentTurns

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.MarkCoupling

namespace CNNA.MirrorWord

local notation "N" => OmegaNode TreeN.zero
local notation "K" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "M" => ffOutletRankReflection

inductive Word (p : N) : (V p → V p) → Prop where
    | identity : Word p id
    | mirror {u : V p} {a : K} : Mix p u → a * B p u u = 𝟙+𝟙 → Word p (M p a u)
    | compose {f g} : Word p f → Word p g → Word p (fun x => g (f x))

variable (p : N)

theorem pair {f} (h : Word p f) : MarkDynamics.isom p f := by
    induction h with
    | identity => exact fun _ _ => rfl
    | mirror _ ha => exact fun x y => ff_outlet_rank_pair p _ _ x y ha
    | compose _ _ hf hg => exact fun x y => (hg _ _).trans (hf x y)

theorem inverse {f} (h : Word p f) :
    ∃ g, Word p g ∧ (∀ x, g (f x) = x) ∧ (∀ x, f (g x) = x) := by
    induction h with
    | identity => exact ⟨_,.identity,fun _ => rfl,fun _ => rfl⟩
    | mirror hu ha =>
        exact ⟨_,.mirror hu ha,fun x => ff_outlet_rank_involutive p _ _ x ha,
            fun x => ff_outlet_rank_involutive p _ _ x ha⟩
    | compose _ _ hf hg =>
        obtain ⟨a,ha,hl,hr⟩ := hf
        obtain ⟨b,hb,kl,kr⟩ := hg
        exact ⟨_,.compose hb ha,fun x => (congrArg a (kl _)).trans (hl x),
            fun x => (congrArg _ (hr _)).trans (kr x)⟩

theorem maps_mix {f} (h : Word p f) {x} (hx : Mix p x) : Mix p (f x) := by
    induction h generalizing x with
    | identity => exact hx
    | mirror hu _ => exact .sub hx (.scale _ hu)
    | compose _ _ hf hg => exact hg (hf hx)

theorem pull {f} (h : Word p f) {u} (hu : Mix p u) :
    ∃ v, Mix p v ∧ ∀ x, B p (f x) u = B p x v := by
    obtain ⟨g,hg,_,hr⟩ := inverse p h
    exact ⟨g u,maps_mix p hg hu,fun x =>
        (congrArg (B p (f x)) (hr u).symm).trans (pair p h x (g u))⟩

theorem precompose {f g} (h : Word p f) (hg : Circuit p g) :
    ∃ d, Circuit p d ∧ ∀ x, g (f x) = d x := by
    induction hg with
    | zero => exact ⟨_,.zero,fun _ => rfl⟩
    | couple hu hv =>
        obtain ⟨v,hv',e⟩ := pull p h hu
        exact ⟨_,.couple hv' hv,fun x => by rw [rank,rank,e]⟩
    | add _ _ hr hs =>
        obtain ⟨r,hr,er⟩ := hr
        obtain ⟨s,hs,es⟩ := hs
        exact ⟨_,.add hr hs,fun x => by dsimp only; rw [er,es]⟩

theorem single (a : K) (u x : V p) :
    M p a u x = CoherentTurns.applyTo p (rank p u (S p (-a) u)) x := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [ffOutletRankReflection,CoherentTurns.applyTo,rank,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_comm p x u,← mul_assoc,mul_comm (B p u x) (-a),neg_mul,neg_mul]

theorem circuit {f} (h : Word p f) :
    ∃ g, Circuit p g ∧ ∀ x, f x = CoherentTurns.applyTo p g x := by
    induction h with
    | identity => exact ⟨_,.zero,fun x => (omegaHaarCompletion_add_zero p x).symm⟩
    | @mirror u a hu _ => exact ⟨_,.couple hu (.scale (-a) hu),single p a u⟩
    | compose hf _ hr hs =>
        obtain ⟨r,hr,er⟩ := hr
        obtain ⟨s,hs,es⟩ := hs
        obtain ⟨d,hd,ed⟩ := precompose p hf hs
        refine ⟨_,.add hr hd,fun x => ?_⟩
        dsimp only
        rw [es,CoherentTurns.applyTo,ed,er,CoherentTurns.applyTo,omegaHaarCompletion_add_assoc]
        rfl

theorem common {f} (h : Word p f) : NormBarrier.Common p f := by
    obtain ⟨g,hg,eg⟩ := circuit p h
    obtain ⟨l,hl⟩ := CoherentTurns.common p hg
    refine ⟨l,fun x e he => ?_⟩
    rw [eg]
    exact hl x e he

end CNNA.MirrorWord
