import PolarPositive
import ConsolidatedRun3.B04FiniteGram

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

open SComplex ListOps

local notation "U" => r163EdgeUnit
local notation "E" => OmegaOrientedEdge o

def probe (x y : H p) (t : TreeN) := B p (r164EdgeProjection p (omegaEdgeExhaustion t) x)
    (r164EdgeProjection p (omegaEdgeExhaustion t) y)

theorem probe_formula (x y : H p) (t : TreeN) :
        probe x y t = sumRL (omegaEdgeExhaustion t) (fun u =>
            r164EdgeCoord p x u * r164EdgeCoord p y u) :=
    Run3B04.finiteEdgeGram _ _ (omegaEdgeExhaustion_nodup t) _ _

theorem probe_limit (x y : H p) : TreeR.ConvergesTo (probe x y) (B p x y) := by
    have he : probe x y = fun t => omegaRealPrimitiveCross (omegaEdgeExhaustion t)
            (omegaHaarNamedEnergyCompletion_pinned p x).potential
            (omegaHaarNamedEnergyCompletion_pinned p y).potential := by
        funext t
        rw [probe_formula,omegaRealPrimitiveCross]
        simp only [r164EdgeCoord_drop]
    rw [he]
    exact omegaHaarCompletion_pair_converges p x y

def sampled (L : Shift p) (c : CSeq QStar) (x y : H p) (n m t : TreeN) :=
    sumRL (omegaEdgeExhaustion t) (fun u =>
        (mkR c * L.cut (U p u) x n n) * (mkR c * L.cut (U p u) y m m))

def Envelope (L : Shift p) (c : CSeq QStar) (x y : H p) (k n m t : TreeN) : Prop :=
    L.sampled c x y n m t ≤ probe x y t + ε k ∧
        probe x y t ≤ L.sampled c x y n m t + ε k

theorem sandwich {f g : TreeN → R} {x y : R} (hf : TreeR.ConvergesTo f x)
        (hg : TreeR.ConvergesTo g y) (d : R)
        (h : ∃ t, ∀ i, TreeN.PathLE t i → f i ≤ g i + d) : x ≤ y+d := by
    apply TreeR.le_of_forall_le_add_eps
    intro k
    obtain ⟨t,ht⟩ := h
    obtain ⟨N,hN⟩ := hg k
    apply omegaConverges_le_of_eventual_bound _ _ _ hf (TreeN.maxN t N)
    intro i hi
    have hb := TreeR.le_trans (ht i (TreeN.le_of_maxN_le_left hi))
        (TreeR.add_le_add_right d (hN i (TreeN.le_of_maxN_le_right hi)).1)
    rw [add_right_comm] at hb
    exact hb

namespace Realization
variable {L : Shift p} {P : Realization L} {c : CSeq QStar}

theorem V_coord (P : Realization L) (c : CSeq QStar) (a : Y p) (n : TreeN) (u : E) :
        r164EdgeCoord p (P.V c a n) u = mkR c * L.cut (U p u) (q p a) n n := by
    rw [r164EdgeCoord,omegaHaarCompletion_pair_comm,V,P.square_pair]

theorem sampled_eq (P : Realization L) (c : CSeq QStar) (a b : Y p) (n m : TreeN) :
        L.sampled c (q p a) (q p b) n m = probe (P.V c a n) (P.V c b m) := by
    funext t
    rw [probe_formula,sampled]
    simp only [P.V_coord]

structure FiniteCalibration (L : Shift p) (c : CSeq QStar) where
    horizon : Y p → Y p → TreeN → TreeN
    law : ∀ a b k n m, TreeN.PathLE (horizon a b k) n → TreeN.PathLE (horizon a b k) m →
        ∃ t, ∀ i, TreeN.PathLE t i → L.Envelope c (q p a) (q p b) k n m i

def calibrate (P : Realization L) (d : FiniteCalibration L c) : Gram P c where
    time := d.horizon
    bounds := by
        intro a b k n m hn hm
        obtain ⟨t,ht⟩ := d.law a b k n m hn hm
        unfold Envelope at ht
        rw [P.sampled_eq] at ht
        have h₁ := probe_limit (P.V c a n) (P.V c b m)
        have h₂ := probe_limit (q p a) (q p b)
        exact ⟨sandwich h₁ h₂ _ ⟨t,fun i hi => (ht i hi).1⟩,
            sandwich h₂ h₁ _ ⟨t,fun i hi => (ht i hi).2⟩⟩

end Realization

theorem square_child (L : Shift p) (w : TreeN → R) (hw : L.Weighted w)
        (u : E) (j n : TreeN) :
        L.cut (U p (next u j)) (U p u) (s n) (s n) = L.cut (U p (next u j)) (U p u) (s n) n := by
    rw [L.cut_entry w hw,L.cut_entry w hw]
    unfold rectangle
    change sumBelow (fun j₁ => sumBelow (fun i => CNNA.WordPolar.entry w (next u j) u i j₁) (s n)) n + sumBelow (fun i => CNNA.WordPolar.entry w (next u j) u i n) (s n) = _
    have h : sumBelow (fun i => CNNA.WordPolar.entry w (next u j) u i n) (s n) = 𝟘 := by
        rw [as_list]
        apply sumRL_eq_zero
        intro i hi
        have hl := range_term _ _ hi
        have hne : i ≠ s n := fun he => TreeN.lt_irrefl _ (he ▸ hl)
        rw [CNNA.WordPolar.entry,block_vanish _ _ _ _ _ hne,mul_zero]
    rw [h,add_zero]

namespace Realization.Gram
variable {L : Shift p} {P : Realization L} {c : CSeq QStar}

theorem child_sign (g : Gram P c) (w : TreeN → R) (hw : L.Weighted w)
        (hb : ∀ j, w j * w j ≤ 𝟙) (u : E) (j : TreeN) (hj : 𝟘 < w j)
        (hc : 𝟘 < mkR c) (ht : TreeR.ConvergesTo (tailMass w u) 𝟘) :
        𝟘 < B p (U p (next u j)) (g.J (U p u)) := by
    apply L.cut_limit_sign w hw hb u j hj _ _ hc ht
    intro k
    obtain ⟨N,hN⟩ := g.matrix (U p u) (U p (next u j)) k
    refine ⟨N,?_⟩
    intro n hn
    have h := hN (s n) (TreeN.le_trans hn (TreeN.le_succ n))
    dsimp only at h
    rw [L.square_child w hw] at h
    exact h

theorem same_height (g : Gram P c) (w : TreeN → R) (hw : L.Weighted w)
        (u v : E) (h : omegaHeight o u.1 = omegaHeight o v.1) :
        B p (U p u) (g.J (U p v)) = 𝟘 := by
    have hv := g.matrix (U p v) (U p u)
    simp only [L.cut_same_height w hw u v h,mul_zero] at hv
    exact TreeR.limit_unique hv (omegaRealConverges_constant 𝟘)

end Realization.Gram
end CNNA.WordPolar.Shift
