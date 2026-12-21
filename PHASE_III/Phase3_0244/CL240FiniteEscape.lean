import Phase3_0234.CL232Frontier
import Phase3_0235.CL233PairLimits

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.FiniteEscape
open OtherRoot OtherPower RootLayer

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "J" => OmegaOrientedEdge o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "E" => omegaHaarCompletion_energy
local notation "Z" => omegaHaarCompletion_zero
local notation "U" => r163EdgeUnit
local notation "P" => omegaHaarCompletion_reminimize
local notation "Q" => r249Base
local notation "L" => TreeN.PathLE

def edge (n : TreeN) : J := (omegaParent o (p3dotOut n).root,o)

theorem avoids (a : N) (n : TreeN) (ha : OmegaHaarAnchorLE ⟨a,o⟩ (p3dotOut n)) :
    ¬ OmegaInCone o a (edge n).1 := by
  obtain ⟨w,hw⟩ := (omegaSelectedWordReach_iff_image _ _ _ _).mp ha.2
  change omegaDescend o (p3dotOut n).root (ArityEmbedding.wordOmega w) = a at hw
  rintro ⟨t,ht⟩
  apply omega_not_inCone_child_parent o (edge n).1 (omegaIncoming o (p3dotOut n).root)
  rw [show omegaStep o (edge n).1 (omegaIncoming o (p3dotOut n).root) = (p3dotOut n).root
      from omegaStep_parent o (p3dotOut n).root]
  exact ⟨t ++ ArityEmbedding.wordOmega w,by rw [← omega_descend_comp,hw,ht]⟩

theorem finite_avoidance (l : List N) :
    ∃ k, ∀ n, L k n → ∀ u, InL u l → ¬ OmegaInCone o u (edge n).1 := by
  induction l with
  | nil => exact ⟨o,fun _ _ _ h => h.elim⟩
  | cons u l ih =>
    obtain ⟨i,hi⟩ := p3dot_out_cofinal ⟨u,o⟩
    obtain ⟨j,hj⟩ := ih
    refine ⟨TreeN.maxN i j,?_⟩
    intro n hn v hv
    cases hv with
    | inl he =>
      rw [he]
      exact avoids _ _ (hi n (TreeN.le_of_maxN_le_left hn))
    | inr he => exact hj n (TreeN.le_of_maxN_le_right hn) v he

theorem unit (p : N) (n : TreeN) : E p (U p (edge n)) = 𝟙 := by
  rw [← omegaHaarCompletion_pair_self,r163EdgeUnit_pair_self]

theorem outside (p u : N) (a : J) (h : ¬ OmegaInCone o u a.1) (b m r : TreeN) :
    P p (Q u b) (U p a) = Z p ∧
    move p u b m (U p a) = U p a ∧
    power p u b m r (U p a) = U p a := by
  obtain ⟨v,c⟩ := a
  refine ⟨?_,?_,?_⟩
  · apply p3dr_omitted_edge_unit
    exact fun i hi => h (r227_cut_parent_in_cone _ _ i _ hi)
  · rw [move,rebase_unit,outside_fixed u v b m c h,rebase_unit]
  · rw [power,rebase_unit,orbit_fixed _ _ _ _ _ (outside_fixed u v b m c h),rebase_unit]

def Passive (p : N) (l : List N) (x : H p) :=
  ∀ u, InL u l → ∀ b m r, P p (Q u b) x = Z p ∧ move p u b m x = x ∧ power p u b m r x = x

theorem tail (p : N) (l : List N) :
    ∃ k, ∀ n, L k n → E p (U p (edge n)) = 𝟙 ∧ Passive p l (U p (edge n)) := by
  obtain ⟨k,hk⟩ := finite_avoidance l
  exact ⟨k,fun n hn => ⟨unit p n,fun u hu => outside p u _ (hk n hn u hu)⟩⟩

theorem finite (p : N) (l : List N) :
    ∃ e : J, E p (U p e) = 𝟙 ∧ Passive p l (U p e) := by
  obtain ⟨k,hk⟩ := tail p l
  exact ⟨edge k,hk k (TreeN.le_refl _)⟩

local notation "B" => omegaHaarCompletion_pair
local notation "F" => TreeR QStar

theorem scalar (x b : F) (hb : 𝟘 < b) (h : x*x ≤ b*b) : x ≤ b := by
  apply TreeR.le_of_not_lt
  intro hx
  have ha := TreeR.mul_lt_mul_of_pos_left hb hx
  have ht := TreeR.mul_lt_mul_of_pos_left (TreeR.lt_trans hb hx) hx
  rw [mul_comm x b] at ht
  exact TreeR.not_lt_of_le h (TreeR.lt_trans ha ht)

theorem read_bound (p : N) (x : H p) (n : TreeN) :
    B p x (U p (edge n)) * B p x (U p (edge n)) ≤
      E p (omegaHaarCompletion_residual p (p3dotOut n) x) := by
  have he : ¬ OmegaInCone o (p3dotOut n).root (edge n).1 := by
    intro ht
    apply omega_not_inCone_child_parent o (edge n).1 (omegaIncoming o (p3dotOut n).root)
    rw [show omegaStep o (edge n).1 (omegaIncoming o (p3dotOut n).root) = (p3dotOut n).root
        from omegaStep_parent o (p3dotOut n).root]
    exact ht
  have hz : P p (p3dotOut n) (U p (edge n)) = Z p :=
    (outside p _ _ he n n n).1
  have hi := r61C_haarPair_cauchySchwarz p (omegaHaarCompletion_residual p (p3dotOut n) x)
    (U p (edge n))
  have hr : B p (omegaHaarCompletion_residual p (p3dotOut n) x) (U p (edge n)) =
      B p x (U p (edge n)) := by
    rw [omegaHaarCompletion_residual,omegaHaarCompletion_pair_add_left,
      omegaHaarCompletion_pair_neg_left,omegaHaarCompletion_reminimize_selfAdjoint,
      hz,omegaHaarCompletion_pair_zero_right,neg_zero,add_zero]
  rw [hr,r163EdgeUnit_pair_self,mul_one,omegaHaarCompletion_pair_self] at hi
  exact hi

theorem weak (p : N) (x : H p) :
    TreeR.ConvergesTo (fun n => B p x (U p (edge n))) 𝟘 := by
  intro k
  obtain ⟨i,hi⟩ := p3dot_out_energy_modulus p x (k+k)
  refine ⟨i,?_⟩
  intro n hn
  have h := TreeR.le_trans (read_bound p x n) (hi n hn)
  rw [eps_add,ofQ_mul] at h
  have hb := TreeR.zero_lt_ofQ_eps (K := QStar) k
  constructor
  · rw [zero_add]
    exact scalar _ _ hb h
  · have hh := scalar (-(B p x (U p (edge n)))) _ hb (by rw [neg_mul,mul_neg,neg_neg]; exact h)
    have ht := TreeR.add_le_add_left (B p x (U p (edge n))) hh
    rw [add_neg_cancel] at ht
    exact ht

theorem no_strong_subsequence (p : N) (f : TreeN → TreeN) (hf : Frontier.Growing f) (x : H p) :
    ¬ OmegaHaarCompletionConverges p (fun n => U p (edge (f n))) x := by
  intro h
  have hu := PairLimits.both p _ _ _ _ (PairLimits.fixed p x) h
  have hv : TreeR.ConvergesTo (fun n => B p x (U p (edge (f n)))) 𝟘 := by
    intro k
    obtain ⟨j,hj⟩ := weak p x k
    obtain ⟨t,ht⟩ := hf j
    exact ⟨t,fun n hn => hj _ (ht n hn)⟩
  have hz := TreeR.limit_unique hu hv
  have he := PairLimits.energy p _ _ h
  have hw : (fun n => E p (U p (edge (f n)))) = fun _ : TreeN => 𝟙 :=
    funext (fun n => unit p (f n))
  rw [hw] at he
  rw [omegaHaarCompletion_pair_self] at hz
  exact TreeR.zero_ne_one (hz.symm.trans (TreeR.limit_unique he (omegaRealConverges_constant _)))

end LocalStar.Rootless.FiniteEscape
