import RowBudgetDraft
import WordBoundDraft
import MaskLimitDraft

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.GridTail
open Energy FTree Ground OtherRoot WordBound SignMask

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "J" => OmegaOrientedEdge o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "U" => r163EdgeUnit
local notation "P" => omegaHaarCompletion_reminimize
local notation "Q" => r249Base
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "D" => r73HaarSqDist
local notation "F" => TreeR QStar
local notation "L" => TreeN.PathLE
local notation "G" => omegaHaarCompletion_neg
local notation "epsR" k => ofQ (eps (K := QStar) k)

def Above (a : N) (k : TreeN) (w : Schedule) : Prop :=
  ∀ j, InL j w → j.1 ≠ a ∧ OmegaInCone o j.1 a ∧ L k j.2.1 ∧ L j.2.1 j.2.2

def Below (a : N) (w : Schedule) : Prop :=
  ∀ j, InL j w → ¬ OmegaInCone o j.1 a

theorem ancestor (p u a : N) (c k n m : TreeN)
    (hk : L (ArityEmbedding.bound (labels a)) k)
    (ha : u ≠ a) (hc : OmegaInCone o u a) (hn : L k n) (hm : L n m) :
    move p u n m (P p (Q a k) (U p (a,c))) = P p (Q a k) (U p (a,c)) := by
  have hr : OmegaSelectedWordReach o u (r248Arity n) a := by
    obtain ⟨w,hw⟩ := hc
    rw [← hw]
    apply reach
    rw [hw]
    intro i hi
    exact TreeN.lt_of_lt_of_le (ArityEmbedding.lt_bound hi)
      (TreeN.le_trans (TreeN.le_trans hk hn) (TreeN.le_trans (TreeN.le_succ n) (TreeN.le_succ (s n))))
  have ht := common_fixed u a n m hm ha hr (P u (Q a k) (U u (a,c)))
    (omegaHaarCompletion_reminimize_nested_up u (Q a k) (Q a n) ⟨hn,.origin⟩ _)
  rw [move,omegaHaarCompletion_reminimize_rebase,RootLayer.rebase_unit,ht,
    omegaHaarCompletion_reminimize_rebase,RootLayer.rebase_unit]

theorem shared (p a : N) (c k : TreeN) (w : Schedule)
    (hk : L (ArityEmbedding.bound (labels a)) k) (hw : Above a k w) :
    run p w (P p (Q a k) (U p (a,c))) = P p (Q a k) (U p (a,c)) := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    obtain ⟨h,g,hn,hm⟩ := hw j (Or.inl rfl)
    rw [run,ih (fun t ht => hw t (Or.inr ht)),ancestor p j.1 a c k _ _ hk h g hn hm]

theorem before_site (p a : N) (c k i : TreeN) (w : Schedule)
    (hk : L (OtherRoot.threshold a c i) k) (hw : Above a k w) :
    D p (run p w (U p (a,c))) (U p (a,c)) ≤ epsR i := by
  have hc : L (RootLayer.threshold c i) k := TreeN.le_of_maxN_le_right hk
  let j : Child (r248Arity k) := ⟨c, TreeN.lt_succ_of_le
    (TreeN.le_trans (TreeN.le_of_maxN_le_left hc) (TreeN.le_succ k))⟩
  let x := U p (a,c)
  let y := P p (Q a k) x
  have hy : run p w y = y := shared p a c k w (TreeN.le_of_maxN_le_left hk) hw
  have he := iso p _ (run_pair p w) x y
  rw [hy] at he
  apply TreeR.le_trans (p3j_sqdist_triangle_bound p (run p w x) y x)
  rw [he,sq_symm p y x,← omegaRealTwo_mul_eq_add,← mul_assoc]
  apply TreeR.le_trans _ (RootLayer.root_modulus a c i k k hc)
  unfold y x
  rw [r73HaarSqDist,r73HaarSqDist,RootLayer.error_vector a k k _ (RootLayer.star_root _ _ _ _),
    omegaHaarCompletion_energy_scale,RootLayer.root_residual p a k j,RootLayer.root_residual a a k j]
  exact TreeR.le_refl _

theorem suffix (p a : N) (c : TreeN) (w : Schedule) (hw : Below a w) (f : N → Bool) :
    run p w (flip p f (U p (a,c))) = flip p f (U p (a,c)) := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    have h := hw j (Or.inl rfl)
    have hfix : move p j.1 j.2.1 j.2.2 (U p (a,c)) = U p (a,c) := by
      rw [move,RootLayer.rebase_unit,outside_fixed _ _ _ _ _ h,RootLayer.rebase_unit]
    rw [run,ih (fun t ht => hw t (Or.inr ht)),edge]
    cases f a with
    | false => exact hfix
    | true => rw [ite_eq_left rfl,TurnBound.move_neg,hfix]

theorem block (p : N) (e : J) (k i : TreeN) (l w r : Schedule) (f : N → Bool)
    (hk : L (OtherRoot.threshold e.1 e.2 (s (s i))) k)
    (hl : Above e.1 k l) (hr : Below e.1 r)
    (hw : D p (run p w (U p e)) (flip p f (U p e)) ≤ epsR (s (s i))) :
    D p (run p (r ++ (w ++ l)) (U p e)) (flip p f (U p e)) ≤ epsR i := by
  rw [run_append,run_append,← suffix p e.1 e.2 r hr f,iso p _ (run_pair p r)]
  apply MaskLimit.close p _ _ (run p w (U p e)) i
  · rw [iso p _ (run_pair p w)]
    exact before_site p e.1 e.2 k _ l hk hl
  · rw [sq_symm]
    exact hw
theorem moving_read (p : N) (w : Schedule) (e : J) (f : N → Bool)
    (x : H p) (hu : E p x = 𝟙) :
    let b := B p (run p w x) (flip p f (U p e)) + -(B p x (U p e))
    b*b ≤ D p (run p w (U p e)) (flip p f (U p e)) := by
  have hc := r61C_haarPair_cauchySchwarz p (run p w x)
    (omegaHaarCompletion_difference p (flip p f (U p e)) (run p w (U p e)))
  rw [omegaHaarCompletion_pair_difference_right,run_pair,run_pair,omegaHaarCompletion_pair_self,
    hu,one_mul,omegaHaarCompletion_pair_self] at hc
  rw [sq_symm]
  exact hc

inductive Layers (a : N) (start : TreeN) : TreeN → Schedule → Bool → Prop where
  | base : Layers a start start [] false
  | step {k m l : TreeN} {w : Schedule} {b : Bool} (h : Layers a start k w b)
      (hkm : L k m) (hml : L m l) :
      Layers a start l ((a,k,m) :: w) (!b)

def SortedAt (p a : N) (k : TreeN) (f : N → Bool) (z : Schedule) : Prop :=
  ∃ l w r j t, Above a k l ∧ Below a r ∧ L k j ∧ Layers a j t w (f a) ∧
    ∀ x, run p z x = run p (r ++ (w ++ l)) x

theorem transport (p a : N) (c start k : TreeN) (w : Schedule) (b : Bool)
    (h : Layers a start k w b) :
    RowBudget.History a c start k (omegaHaarCompletion_rebase p a (run p w (U p (a,c)))) b := by
  induction h with
  | base =>
    rw [run,RootLayer.rebase_unit]
    exact .base
  | step h hkm hml ih =>
    rw [run,move,omegaHaarCompletion_rebase_comp,omegaHaarCompletion_rebase_id]
    exact .step ih hkm hml

theorem threshold_bound (p : N) (e : J) (z : Schedule) (f : N → Bool)
    (i k : TreeN)
    (hk : L (TreeN.maxN (OtherRoot.threshold e.1 e.2 (s (s i)))
      (RowBudget.threshold (s (s i)))) k) (hz : SortedAt p e.1 k f z) :
    D p (run p z (U p e)) (flip p f (U p e)) ≤ epsR i := by
  obtain ⟨l,w,r,j,t,hl,hr,hj,hw,he⟩ := hz
  have hu : L (OtherRoot.threshold e.1 e.2 (s (s i))) k := TreeN.le_of_maxN_le_left hk
  have hc : L (RootLayer.threshold e.2 (s (s i))) k := TreeN.le_of_maxN_le_right hu
  have hd : TreeN.PathLT e.2 (r248Arity j) := TreeN.lt_succ_of_le
    (TreeN.le_trans (TreeN.le_of_maxN_le_left hc) (TreeN.le_trans hj (TreeN.le_succ j)))
  have hb := RowBudget.distance_eps e.1 e.2 j t _ f (s (s i)) hd
    (TreeN.le_trans (TreeN.le_of_maxN_le_right hk) hj) (transport p e.1 e.2 j t w (f e.1) hw)
  rw [he]
  apply block p e k i l w r f hu hl hr
  rw [← RootLayer.rebase_distance p e.1,edge]
  rw [edge] at hb
  by_cases hf : f e.1 = true
  · rw [ite_eq_left hf,omegaHaarCompletion_rebase_neg,RootLayer.rebase_unit]
    rw [ite_eq_left hf] at hb
    exact hb
  · rw [ite_eq_right hf,RootLayer.rebase_unit]
    rw [ite_eq_right hf] at hb
    exact hb

def Family (p : N) (w : TreeN → Schedule) (f : TreeN → N → Bool) : Prop :=
  ∀ a i, ∃ t, ∀ n, L t n → SortedAt p a i (f n) (w n)

theorem comparison (p : N) (w : TreeN → Schedule) (f : TreeN → N → Bool)
    (h : Family p w f) :
    MaskLimit.Near p (fun n => run p (w n)) (MaskLimit.Signs p f) := by
  apply MaskLimit.approx p _ _ (fun n => run_pair p (w n)) (fun n => SignMask.pair p (f n))
  intro e i
  let k := TreeN.maxN (OtherRoot.threshold e.1 e.2 (s (s i))) (RowBudget.threshold (s (s i)))
  obtain ⟨t,ht⟩ := h e.1 k
  exact ⟨t,fun n hn => threshold_bound p e (w n) (f n) i k (TreeN.le_refl k) (ht n hn)⟩

theorem rigidity (p : N) (w : TreeN → Schedule) (f : TreeN → N → Bool)
    (h : Family p w f) (V : H p → H p)
    (hv : MaskLimit.Strong p (fun n => run p (w n)) V) (x : H p) :
    V (V x) = x :=
  MaskLimit.involutive p V ⟨_,f,comparison p w f h,hv⟩ x

theorem divisible {Time : Type} (p : N) (T : Time → H p → H p)
    (hd : ∀ t, ∃ r, ∀ x, T t x = T r (T r x))
    (hr : ∀ r, ∃ w f, Family p w f ∧ MaskLimit.Strong p (fun n => run p (w n)) (T r))
    (t : Time) : T t = fun x => x := by
  obtain ⟨r,h⟩ := hd t
  obtain ⟨w,f,hw,hs⟩ := hr r
  exact funext fun x => (h x).trans (rigidity p w f hw (T r) hs x)

end LocalStar.Rootless.GridTail
