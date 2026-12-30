import PolarLimit
import Phase3_0163.ComplementInteraction

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
namespace CNNA.WordPolar.Shift

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "Y" => OmegaHaarNamedEnergyCauchy
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "F" => omegaHaarCompletion_neg
local notation "D" => omegaHaarCompletion_scale
local notation "q" => omegaHaarNamedEnergy_class
local notation "ε" => (fun n => (ofQ (eps n) : R))
variable {p : OmegaNode o}

namespace Width
local notation "N" => OmegaNode o

def Sym (T : H p → H p) := ∀ x y, B p (T x) y = B p x (T y)

def central {I : Type} (G : I → H p → H p) (S : H p → H p) :=
    ∀ i x, S (G i x) = G i (S x)

inductive Generated {I : Type} (G : I → H p → H p) : (H p → H p) → Prop
    | unit : Generated G (fun x => x)
    | basic (i : I) : Generated G (G i)
    | plus {U V} : Generated G U → Generated G V → Generated G (fun x => A p (U x) (V x))
    | scale (r : R) {U} : Generated G U → Generated G (fun x => D p r (U x))
    | comp {U V} : Generated G U → Generated G V → Generated G (fun x => U (V x))

theorem Sym.add {T : H p → H p} (h : Sym T) (x y : H p) :
        T (A p x y) = A p (T x) (T y) := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [← h,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,h,h]

theorem Sym.scale {T : H p → H p} (h : Sym T) (r : R) (x : H p) :
        T (D p r x) = D p r (T x) := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [← h,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,h]

variable {I : Type} {G : I → H p → H p} {T : H p → H p}

theorem passes (h : Generated G T) (S : H p → H p) (hs : Sym S) (hc : central G S) :
        ∀ x, S (T x) = T (S x) := by
    induction h with
    | unit => exact fun _ => rfl
    | basic i => exact hc i
    | plus _ _ hu hv =>
        intro x
        rw [hs.add,hu,hv]
    | scale r _ hu =>
        intro x
        rw [hs.scale,hu]
    | comp _ _ hu hv =>
        intro x
        rw [hu,hv]

theorem algebra_sym (hs : ∀ i, Sym (G i)) (hc : ∀ i, central G (G i))
        (h : Generated G T) : Sym T := by
    induction h with
    | unit => exact fun _ _ => rfl
    | basic i => exact hs i
    | plus _ _ hu hv =>
        intro x y
        change B p (A p _ _) y = B p x (A p _ _)
        rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,hu,hv]
    | scale r _ hu =>
        intro x y
        change B p (D p r _) y = B p x (D p r _)
        rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,hu]
    | @comp U V hU hV hu hv =>
        have hc' : central G U := fun i z => (passes hU (G i) (hs i) (hc i) z).symm
        intro x y
        change B p (U (V x)) y = B p x (U (V y))
        rw [hu,hv,passes hV U hu hc']

def TwoTests (G : I → H p → H p) (T : H p → H p) : Prop :=
    ∀ x y k, ∃ V, Generated G V ∧ B p (T x) y ≤ B p (V x) y + ε k ∧
        B p x (V y) ≤ B p x (T y) + ε k

theorem limit_sym (hs : ∀ i, Sym (G i)) (hc : ∀ i, central G (G i))
        (h : TwoTests G T) : Sym T := by
    have le (x y : H p) : B p (T x) y ≤ B p x (T y) := by
        apply TreeR.le_of_forall_le_add_eps
        intro k
        obtain ⟨V,hV,hu,hv⟩ := h x y (s k)
        rw [algebra_sym hs hc hV] at hu
        have hg := TreeR.le_trans hu (TreeR.add_le_add_right _ hv)
        rw [add_assoc,twice] at hg
        exact hg
    intro x y
    refine TreeR.le_antisymm (le x y) ?_
    rw [omegaHaarCompletion_pair_comm,omegaHaarCompletion_pair_comm p (T x)]
    exact le y x

theorem strong_tests (f : TreeN → H p → H p) (h : ∀ n, Generated G (f n))
        (ht : ∀ x, OmegaHaarCompletionConverges p (fun n => f n x) (T x)) : TwoTests G T := by
    intro x y k
    obtain ⟨m,hm⟩ := weak_of_strong _ _ y (ht x) k
    obtain ⟨n,hn⟩ := weak_of_strong _ _ x (ht y) k
    refine ⟨f (TreeN.maxN m n),h _,?_,(hn _ (TreeN.le_maxN_right m n)).1⟩
    rw [omegaHaarCompletion_pair_comm,omegaHaarCompletion_pair_comm p (f _ x)]
    exact (hm _ (TreeN.le_maxN_left m n)).2

theorem no_turn (h : Sym T) (u : OmegaOrientedEdge o) :
        T (T (r163EdgeUnit p u)) ≠ F p (r163EdgeUnit p u) := by
    intro ht
    have hn := omegaHaarCompletion_pair_nonneg p (T (r163EdgeUnit p u))
    rw [h,ht,omegaHaarCompletion_pair_neg_right,r163EdgeUnit_pair_self] at hn
    have hs := TreeR.add_le_add_right (𝟙:R) hn
    rw [zero_add,neg_add_cancel] at hs
    exact TreeR.not_lt_of_le hs TreeR.zero_lt_one

def sectors (p : N) (b : TreeN) (u : N) := omegaHaarCompletion_reminimize p ⟨u,b⟩

def responses (p : N) (b : TreeN) (uv : N × N) := p3netDelta p ⟨uv.1,b⟩ ⟨uv.2,b⟩

theorem sector_limit (b : TreeN) (h : TwoTests (sectors p b) T) : Sym T :=
    limit_sym (fun _ => omegaHaarCompletion_reminimize_selfAdjoint p _)
        (fun _ _ => p3net_stage_sectors_commute p _ _ b) h

theorem response_limit (b : TreeN) (h : TwoTests (responses p b) T) : Sym T :=
    limit_sym (fun _ => p3net_delta_symm p _ _)
        (fun _ _ => p3net_stage_complements_commute p _ _ _ _ b) h

theorem obstruction (b : TreeN) (h : TwoTests (responses p b) T) :
        ¬ ∀ x, T (T x) = F p x :=
    fun ht => no_turn (response_limit b h) (p,o) (ht _)

end Width
end CNNA.WordPolar.Shift
