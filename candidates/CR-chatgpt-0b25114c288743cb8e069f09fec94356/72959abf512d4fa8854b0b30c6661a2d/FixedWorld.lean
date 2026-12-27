import JointLimit
import TransverseTail

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless ListOps
open CNNA.FoilObserver CNNA.UniformFoil CNNA.PreferenceMargin

namespace CNNA.TransverseTail

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "F" => TreeR QStar
local notation "I" j => Child (r248Arity j)
local notation "δ" => (eps : TreeN → QStar)
local notation "Edge" => OmegaOrientedEdge o
local infix:50 " ≤ₚ " => TreeN.PathLE
variable (p : OmegaNode o)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "B" => omegaHaarCompletion_pair p
local notation "C" => r164EdgeProjection p
local notation "m" => TreeN.succ TreeN.one
local notation "step" => Alternate.execute p
local notation "abs" => SComplex.absR
set_option maxHeartbeats 150000
set_option maxRecDepth 4096

theorem moving_read (b : TreeN) (c : I b) :
    B (axis p b c) (axis p b c) = 𝟙 :=
    (omegaHaarCompletion_pair_self p _).trans (unit p b c)

theorem sandwich {x y t e : F} (ht : 𝟘 ≤ t)
    (hy : y ≤ 𝟘 + e ∧ 𝟘 ≤ y + e) (hx : abs (x + -(t*y)) ≤ t * e) :
    x ≤ t * (e+e) ∧ 𝟘 ≤ x + t * (e+e) := by
    obtain ⟨hl,hr⟩ := hy
    rw [zero_add] at hl
    have g := TreeR.mul_le_mul_of_nonneg_left ht hr
    rw [mul_zero,left_distrib] at g
    constructor
    · rw [left_distrib]
      exact TreeR.le_trans (SComplex.le_of_absR_sub_le hx)
          (TreeR.add_le_add_left _ (TreeR.mul_le_mul_of_nonneg_left ht hl))
    · have h := TreeR.add_le_add_right (t*e) (SComplex.ge_of_absR_sub_le hx)
      rw [add_comm (t*e) x,add_assoc,← left_distrib t e e] at h
      exact TreeR.le_trans g h

theorem fixed_world (i : I o) (x : H) (w : List Bool) (hw : valid p i x 𝟘 w)
    (c : ∀ b : TreeN, I b) (k : TreeN) :
    ∃ (core : List Edge) (j : TreeN), (∃ t, ∀ e, t ≤ₚ e → covers core (omegaEdgeExhaustion e)) ∧
        ∀ cut : List Edge, NodupL cut → covers core cut →
        valid p i (C cut x) 𝟘 w ∧
        (∀ word, valid p i (C cut x) 𝟘 word → word.length = w.length → word = w) ∧
        ∀ b : TreeN, j ≤ₚ b →
          let width := chord p b (c b) m
          let signal := increment p b (c b) m (step i (C cut x) w)
          𝟘 < width ∧ signal ≤ width * ofQ (δ k) ∧ 𝟘 ≤ signal + width * ofQ (δ k) := by
    obtain ⟨core,j,ht,hg⟩ := diagonal p i x w hw (s k)
    obtain ⟨l,hl⟩ := weak_zero p c (step i x w) (s k)
    refine ⟨core,TreeN.maxN j l,ht,?_⟩
    intro cut hm hc
    obtain ⟨hu,hv,hd⟩ := hg cut hm hc
    refine ⟨hu,hv,?_⟩
    intro b hb
    obtain ⟨hp,he⟩ := hd b (c b) (TreeN.le_of_maxN_le_left hb)
    have h := sandwich (TreeR.le_of_lt hp) (hl b (TreeN.le_of_maxN_le_right hb)) he
    rw [← ofQ_add,eps_succ_add] at h
    exact ⟨hp,h⟩

end CNNA.TransverseTail
