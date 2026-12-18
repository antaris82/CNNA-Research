import Phase3_0113.FixedArityWords
import Rootless_Global.G566HaarCommutatorEnergyBound

open CSR CRing TField TreeR LocalStar LocalStar.Rootless

namespace CNNA.PaperFSignObstruction

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "E" => omegaHaarCompletion_energy
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "B" => omegaHaarCompletion_pair
local notation "Z" => omegaHaarCompletion_zero
local notation "F" => TreeR QStar

def AdditiveRead (p : N) (T : TreeN → H p → H p) : Prop :=
  ∀ n x y, T n (A p x y) = A p (T n x) (T n y)

def wordRead (p : N) (w : TreeN → List OmegaHaarAnchorIndex)
    (c : TreeN → OmegaHaarAnchorIndex) (n : TreeN) (x : H p) : H p :=
  omegaHaarCompletion_reminimize p (c n) (r181ResponseEval p (p3dkPrimitiveWordExpr (w n)) x)

theorem word_read_additive (p : N) (w : TreeN → List OmegaHaarAnchorIndex)
    (c : TreeN → OmegaHaarAnchorIndex) : AdditiveRead p (wordRead p w c) := by
  intro n x y
  unfold wordRead
  rw [r181ResponseEval_add,omegaHaarCompletion_reminimize_add]

theorem read_difference (p : N) (T : TreeN → H p → H p) (h : AdditiveRead p T)
    (n : TreeN) (x a : H p) : T n (D p x a) = D p (T n x) (T n a) := by
  have he : A p a (D p x a) = x := by
    unfold omegaHaarCompletion_difference
    rw [omegaHaarCompletion_add_comm,omegaHaarCompletion_add_assoc,
      omegaHaarCompletion_add_comm p _ a,omegaHaarCompletion_add_neg_cancel,
      omegaHaarCompletion_add_zero]
  have hq : A p (T n a) (T n (D p x a)) = T n x := (h n _ _).symm.trans (congrArg (T n) he)
  apply omegaHaarCompletion_pair_ext p
  intro v
  rw [omegaHaarCompletion_pair_difference_right,← hq,omegaHaarCompletion_pair_add_right,
    add_comm,← add_assoc,neg_add_cancel,zero_add]

def sample (p : N) (T : TreeN → H p → H p) (x : H p) : List TreeN → F
  | [] => 𝟘
  | n :: ns => E p (T n x) + sample p T x ns

theorem sample_nonneg (p : N) (T : TreeN → H p → H p) (x : H p) (ns : List TreeN) :
    𝟘 ≤ sample p T x ns := by
  induction ns with
  | nil => exact TreeR.le_refl _
  | cons n ns ih =>
    have hh := TreeR.add_le_add (omegaHaarCompletion_energy_nonneg p (T n x)) ih
    rw [zero_add] at hh
    exact hh

theorem sign_balance (p : N) (T : TreeN → H p → H p) (h : AdditiveRead p T)
    (x a : H p) (ns : List TreeN) :
    sample p T (D p x a) ns + sample p T (A p x a) ns =
    (sample p T x ns + sample p T x ns) + (sample p T a ns + sample p T a ns) := by
  induction ns with
  | nil => rw [sample,sample,sample,sample,add_zero,add_zero]
  | cons n ns ih =>
    rw [sample,sample,sample,sample,add_add_add_comm,ih,read_difference p T h,h,
      omegaHaarCompletion_parallelogram,add_add_add_comm (E p (T n x)+_),
      add_add_add_comm (E p (T n x)) (E p (T n x)),add_add_add_comm (E p (T n a)) (E p (T n a))]

private theorem left_bound {x a b : F} (he : x+x ≤ a+b) (hb : b ≤ x) : x ≤ a := by
  apply TreeR.le_of_not_lt
  intro ha
  have hh := TreeR.lt_of_le_of_lt (TreeR.add_le_add_left a hb) (TreeR.add_lt_add_right x ha)
  exact TreeR.not_lt_of_le he hh

theorem sign_lower (p : N) (T : TreeN → H p → H p) (h : AdditiveRead p T)
    (x a : H p) (ns : List TreeN) :
    sample p T x ns + sample p T x ns ≤
      sample p T (D p x a) ns + sample p T (A p x a) ns := by
  rw [sign_balance p T h]
  have hn := sample_nonneg p T a ns
  have hh := TreeR.add_le_add_left (sample p T x ns + sample p T x ns) (TreeR.add_le_add hn hn)
  rw [zero_add,add_zero] at hh
  exact hh

theorem weak_suppression_rigid (p : N) (T : TreeN → H p → H p) (h : AdditiveRead p T)
    (x a : H p) (ns : List TreeN)
    (hm : sample p T (D p x a) ns ≤ sample p T x ns)
    (hp : sample p T (A p x a) ns ≤ sample p T x ns) :
    sample p T (D p x a) ns = sample p T x ns ∧
    sample p T (A p x a) ns = sample p T x ns ∧ sample p T a ns = 𝟘 := by
  have hh := sign_lower p T h x a ns
  have he := TreeR.le_antisymm hm (left_bound hh hp)
  rw [add_comm (sample p T (D p x a) ns)] at hh
  have hf := TreeR.le_antisymm hp (left_bound hh hm)
  refine ⟨he,hf,?_⟩
  have hg := sign_balance p T h x a ns
  rw [he,hf] at hg
  have hd : sample p T a ns + sample p T a ns = 𝟘 :=
    add_left_cancel (hg.symm.trans (add_zero _).symm)
  have hn := sample_nonneg p T a ns
  have hk := TreeR.add_le_add_left (sample p T a ns) hn
  rw [add_zero,hd] at hk
  exact TreeR.le_antisymm hk hn

theorem strict_compensation {t m r : F} (he : t+t ≤ m+r) (hm : m < t) : t < r := by
  have hh := TreeR.lt_of_le_of_lt he (TreeR.add_lt_add_right r hm)
  rw [add_comm t r] at hh
  have hk := TreeR.add_lt_add_right (-t) hh
  rw [add_assoc,add_assoc,add_neg_cancel,add_zero,add_zero] at hk
  exact hk

theorem threshold_compensation (p : N) (T : TreeN → H p → H p) (h : AdditiveRead p T)
    (x a : H p) (ns : List TreeN) (t : F) (ht : t ≤ sample p T x ns) :
    (sample p T (D p x a) ns < t → t < sample p T (A p x a) ns) ∧
    (sample p T (A p x a) ns < t → t < sample p T (D p x a) ns) := by
  have hh := TreeR.le_trans (TreeR.add_le_add ht ht) (sign_lower p T h x a ns)
  refine ⟨strict_compensation hh,?_⟩
  rw [add_comm (sample p T (D p x a) ns)] at hh
  exact strict_compensation hh

def Reaches (p : N) (T : TreeN → H p → H p) (W : TreeN → List TreeN)
    (x : H p) (t : F) : Prop := ∃ k, t ≤ sample p T x (W k)

theorem no_joint_miss (p : N) (T : TreeN → H p → H p) (h : AdditiveRead p T)
    (W : TreeN → List TreeN) (x a : H p) (t : F) (ht : Reaches p T W x t) :
    ¬ (¬ Reaches p T W (D p x a) t ∧ ¬ Reaches p T W (A p x a) t) := by
  obtain ⟨k,hk⟩ := ht
  rintro ⟨hm,hp⟩
  apply hm
  refine ⟨k,TreeR.le_of_not_lt ?_⟩
  intro hh
  exact hp ⟨k,TreeR.le_of_lt ((threshold_compensation p T h x a (W k) t hk).1 hh)⟩

theorem silent_control (p : N) (T : TreeN → H p → H p) (h : AdditiveRead p T)
    (x s : H p) (ns : List TreeN) (hs : ∀ n ∈ ns, T n s = Z p) :
    sample p T (A p x s) ns = sample p T x ns := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    rw [sample,sample,h,hs n List.mem_cons_self,omegaHaarCompletion_add_zero,
      ih (fun i hi => hs i (List.mem_cons_of_mem _ hi))]

theorem budget_match (p : N) (x a s : H p) (ha : B p x a = 𝟘)
    (hs : B p x s = 𝟘) (he : E p a = E p s) :
    E p (D p x a) = E p (A p x s) ∧ E p (A p x a) = E p (A p x s) := by
  have ha' := (omegaHaarCompletion_pair_comm p a x).trans ha
  have hs' := (omegaHaarCompletion_pair_comm p s x).trans hs
  have he' : B p a a = B p s s := by rw [omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self,he]
  rw [← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self]
  simp only [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
    ha,hs,ha',hs',he',zero_add,add_zero,neg_zero,neg_neg,and_self]

theorem word_budget_matched_obstruction (p : N) (w : TreeN → List OmegaHaarAnchorIndex)
    (c : TreeN → OmegaHaarAnchorIndex) (W : TreeN → List TreeN) (x a s : H p) (t : F)
    (ha : B p x a = 𝟘) (hs : B p x s = 𝟘) (he : E p a = E p s)
    (hd : ∀ k, ∀ n ∈ W k, wordRead p w c n s = Z p)
    (ht : Reaches p (wordRead p w c) W (A p x s) t) :
    E p (D p x a) = E p (A p x s) ∧ E p (A p x a) = E p (A p x s) ∧
    ¬ (¬ Reaches p (wordRead p w c) W (D p x a) t ∧
      ¬ Reaches p (wordRead p w c) W (A p x a) t) := by
  obtain ⟨hm,hp⟩ := budget_match p x a s ha hs he
  have hu := word_read_additive p w c
  obtain ⟨k,hk⟩ := ht
  rw [silent_control p _ hu x s (W k) (hd k)] at hk
  exact ⟨hm,hp,no_joint_miss p _ hu W x a t ⟨k,hk⟩⟩

theorem strict_crossing_survives (p : N) (T : TreeN → H p → H p) (h : AdditiveRead p T)
    (x a : H p) (ns : List TreeN) (t : F) (ht : t < sample p T x ns) :
    t < sample p T (D p x a) ns ∨ t < sample p T (A p x a) ns := by
  rcases TreeR.lt_cotrans (sample p T (D p x a) ns) ht with hm | hm
  · exact Or.inl hm
  · exact Or.inr (TreeR.lt_trans ht (strict_compensation (sign_lower p T h x a ns) hm))

theorem two_sign_trigger_obstruction (p : N) (T : TreeN → H p → H p) (h : AdditiveRead p T)
    (W : TreeN → List TreeN) (x a : H p) (t : F) (trigger : H p → Prop)
    (ht : Reaches p T W x t)
    (hm : trigger (D p x a)) (hp : trigger (A p x a)) :
    ¬ ∀ y, trigger y → ¬ Reaches p T W y t := by
  intro hex
  exact no_joint_miss p T h W x a t ht ⟨hex _ hm,hex _ hp⟩

end CNNA.PaperFSignObstruction
