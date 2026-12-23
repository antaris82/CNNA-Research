import UniformPlaneWindow
import Phase3_0201.FoilR249RotationPowers
import Phase3_0201.FoilPrimitiveFeederBoundary

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless.UniformR249Orbit
open Energy FTree UniformPlaneWindow
local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "En" => omegaHaarCompletion_energy
local notation "P" => r164EdgeProjection
local notation "E" => OmegaOrientedEdge TreeN.zero
local notation "W" => p3psWord
local notation "two" => omegaRealTwo
local notation "Q" => omegaHaarCompletion_reminimize
local notation "S" => omegaHaarCompletion_scale
local notation "A" => omegaHaarCompletion_add
local notation "s" => TreeN.succ
local notation "o" => TreeN.zero

variable (p : N)
def iterate (lam : F) (z : F × F) : TreeN → F × F
    | [] => z
    | _::n => ffR249RotateCoord lam (iterate lam z n)

def advance (cs : List OmegaHaarAnchorIndex) (n : TreeN) (x : H p) := W p (ffR249RepeatedCuts cs n) x

theorem chart_advance (cs : List OmegaHaarAnchorIndex) (v x : H p) (lam : F)
    (hv : W p cs v = A p (S p (𝟙 + -(two*lam)) v) (S p two x))
    (hx : W p cs x = A p (S p (-(two*(lam + -(lam*lam)))) v) (S p (𝟙 + -(two*lam)) x))
    (z : F × F) (n : TreeN) :
    advance p cs n (chart p v x z.1 z.2) = chart p v x (iterate lam z n).1 (iterate lam z n).2 := by
    induction n with
    | nil => rfl
    | cons h n ih =>
        cases h
        change W p (ffR249RepeatedCuts cs (s n)) (chart p v x z.1 z.2) = _
        rw [ff_r249_repeated_eval]
        change W p cs (advance p cs n (chart p v x z.1 z.2)) = _
        rw [ih]
        exact ff_r249_rotation_coord_eval p cs v x lam hv hx (iterate lam z n)

theorem advance_energy (cs : List OmegaHaarAnchorIndex) (n : TreeN) (v : H p) :
    En p (advance p cs n v) = En p v := by
    rw [← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self,advance,ff_foil_primitive_word_pair]

theorem orbit_relative (cs : List OmegaHaarAnchorIndex) (v x : H p) (lam δ : F)
    (hv : W p cs v = A p (S p (𝟙 + -(two*lam)) v) (S p two x))
    (hx : W p cs x = A p (S p (-(two*(lam + -(lam*lam)))) v) (S p (𝟙 + -(two*lam)) x))
    (horth : B p v x = 𝟘) (hδ : 𝟘 < δ) (hV : 𝟘 < En p v) (hX : 𝟘 < En p x) :
    ∃ j : TreeN, ∀ k : TreeN, TreeN.PathLE j k → ∀ (z : F × F) (n : TreeN),
        let y := advance p cs n (chart p v x z.1 z.2)
        En p (tail p (omegaEdgeExhaustion k) y) ≤ (two*δ)*En p (chart p v x z.1 z.2) := by
    obtain ⟨j,hj⟩ := relative_horizon p v x horth δ hδ hV hX
    refine ⟨j,?_⟩
    intro k hk z n y
    have h := hj k hk (iterate lam z n).1 (iterate lam z n).2
    rw [← chart_advance p cs v x lam hv hx z n,advance_energy] at h
    exact h

def defect (L : List E) (x y : H p) : F := B p x y + -(B p (P p L x) (P p L y))

theorem square_bound (L : List E) (hL : NodupL L) (x y : H p) (δ : F)
    (δ0 : 𝟘 ≤ δ) (hx : En p (tail p L x) ≤ δ*En p x)
    (hy : En p (tail p L y) ≤ δ*En p y) :
    defect p L x y * defect p L x y ≤ (δ*En p x)*(δ*En p y) := by
    have h := p3co_common_cut_pair_bound p L hL x y
    change defect p L x y * defect p L x y ≤ B p (tail p L x) (tail p L x) * B p (tail p L y) (tail p L y) at h
    rw [omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self] at h
    have h₁ := TreeR.mul_le_mul_of_nonneg_left (omegaHaarCompletion_energy_nonneg p (tail p L y)) hx
    rw [mul_comm (En p (tail p L y)),mul_comm (En p (tail p L y))] at h₁
    have h₂ := TreeR.mul_le_mul_of_nonneg_left ((TreeR.nonneg_iff _).2 (rnonneg_mul ((TreeR.nonneg_iff _).1 δ0) ((TreeR.nonneg_iff _).1 (omegaHaarCompletion_energy_nonneg p x)))) hy
    exact TreeR.le_trans h (TreeR.le_trans h₁ h₂)

theorem sibling_uniform (q a b : OmegaHaarAnchorIndex) (hd : R251EdgeDisjoint a b)
    (v : H p) (lam δ : F) (hv : Q p q v = v)
    (he : Q p q (ffSiblingSum p a b v) = S p lam v)
    (hδ : 𝟘 < δ) (hV : 𝟘 < En p v)
    (hX : 𝟘 < En p (omegaHaarCompletion_residual p q (ffSiblingSum p a b v))) :
    let x := omegaHaarCompletion_residual p q (ffSiblingSum p a b v)
    ∃ j : TreeN, ∀ k : TreeN, TreeN.PathLE j k →
        ∀ (u z : F × F) (n m : TreeN),
        let y := advance p [a,b,q] n (chart p v x u.1 u.2)
        let w := advance p [a,b,q] m (chart p v x z.1 z.2)
        let e := defect p (omegaEdgeExhaustion k) y w
        e*e ≤ ((two*δ)*En p (chart p v x u.1 u.2)) * ((two*δ)*En p (chart p v x z.1 z.2)) := by
    dsimp only
    let x := omegaHaarCompletion_residual p q (ffSiblingSum p a b v)
    have hp := ff_r249_sibling_defect_plane p q a b hd v lam hv he
    obtain ⟨j,hj⟩ := relative_horizon p v x hp.1 δ hδ hV hX
    refine ⟨j,?_⟩
    intro k hk u z n m
    let y := advance p [a,b,q] n (chart p v x u.1 u.2)
    let w := advance p [a,b,q] m (chart p v x z.1 z.2)
    have hy : En p (tail p (omegaEdgeExhaustion k) y) ≤ (two*δ)*En p y := by
        unfold y
        rw [chart_advance p [a,b,q] v x lam hp.2.2.1 hp.2.2.2 u n]
        exact hj k hk _ _
    have hw : En p (tail p (omegaEdgeExhaustion k) w) ≤ (two*δ)*En p w := by
        unfold w
        rw [chart_advance p [a,b,q] v x lam hp.2.2.1 hp.2.2.2 z m]
        exact hj k hk _ _
    have h := square_bound p (omegaEdgeExhaustion k) (omegaEdgeExhaustion_nodup k) y w (two*δ)
        ((TreeR.nonneg_iff _).2 (rnonneg_mul ((TreeR.nonneg_iff _).1 omegaRealTwo_nonneg) ((TreeR.nonneg_iff _).1 (TreeR.le_of_lt hδ)))) hy hw
    unfold y w at h
    rw [advance_energy,advance_energy] at h
    exact h

end LocalStar.Rootless.UniformR249Orbit
