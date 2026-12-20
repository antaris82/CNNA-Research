import Rootless_Global.G744HaarCompletionRangePrinciples
import Phase3_0130.ArityCofinality
open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless.Revisit
local notation "N" => OmegaNode TreeN.zero
local notation "A" => OmegaHaarAnchorIndex
local notation "s" => TreeN.succ
local notation "z" => TreeN.zero
local notation "le" => TreeN.PathLE
local notation "lt" => TreeN.PathLT

def slot : TreeN → Bool × TreeN
  | [] => (true,z)
  | _ :: [] => (false,z)
  | _ :: _ :: t => ((slot t).1,s (slot t).2)

def scan (n : TreeN) : OmegaOrientedEdge z := r26EdgeDecode (Scalar.pairDec n).1

def schedule (r : N) (t : TreeN) : A :=
  ⟨if (slot t).1 then r else (scan (slot t).2).1,t⟩

theorem width (r : N) (t : TreeN) : (schedule r t).b = t := rfl

theorem slots (n : TreeN) : slot (n+n) = (true,n) ∧ slot (s (n+n)) = (false,n) := by
  induction n with
  | nil => exact ⟨rfl,rfl⟩
  | cons c n ih =>
    cases c
    change slot (s n + s n) = (true,s n) ∧ slot (s (s n + s n)) = (false,s n)
    rw [TreeN.succ_add,TreeN.add_succ]
    change ((slot (n+n)).1,s (slot (n+n)).2) = (true,s n) ∧
      ((slot (s (n+n))).1,s (slot (s (n+n))).2) = (false,s n)
    rw [ih.1,ih.2]
    exact ⟨rfl,rfl⟩

theorem even_root (r : N) (n : TreeN) : (schedule r (n+n)).root = r := by
  unfold schedule
  rw [(slots n).1]
  rfl

theorem odd_root (r : N) (n : TreeN) : (schedule r (s (n+n))).root = (scan n).1 := by
  unfold schedule
  rw [(slots n).2]
  rfl

theorem scan_late (e : OmegaOrientedEdge z) (k : TreeN) :
    ∃ n, le k n ∧ scan n = e := by
  obtain ⟨n,hn⟩ := Scalar.pairDec_surj (r26EdgeIndex e) k
  have hb := Scalar.pairDec_snd_le n
  rw [hn] at hb
  refine ⟨n,hb,?_⟩
  unfold scan
  rw [hn]
  exact r26EdgeDecode_index e

theorem edge_hits (r v : N) (c k : TreeN) :
    ∃ t, lt k t ∧ (schedule r t).root = v ∧ lt c (s (s (schedule r t).b)) := by
  obtain ⟨n,hn,hs⟩ := scan_late (v,c) (TreeN.maxN k c)
  have he := TreeN.le_trans hn (TreeN.le_add n n)
  refine ⟨s (n+n),TreeN.lt_succ_of_le (TreeN.le_trans (TreeN.le_maxN_left _ _) he),?_,?_⟩
  · rw [odd_root,hs]
  · have hc := TreeN.le_trans (TreeN.le_maxN_right _ _) he
    exact TreeN.lt_succ_of_le (TreeN.le_trans hc
      (TreeN.le_trans (TreeN.le_succ _) (TreeN.le_succ _)))

theorem hits (r v : N) (k : TreeN) : ∃ t, lt k t ∧ (schedule r t).root = v := by
  obtain ⟨t,ht,he,_⟩ := edge_hits r v z k
  exact ⟨t,ht,he⟩

theorem avoids (r v : N) (k : TreeN) : ∃ t, lt k t ∧ (schedule r t).root ≠ v := by
  obtain ⟨t,ht,he⟩ := hits r (omegaStep z v z) k
  refine ⟨t,ht,?_⟩
  rw [he]
  exact omega_step_ne_self z v z

theorem cofinal (r : N) (a : A) (k : TreeN) :
    ∃ t, lt k t ∧ OmegaHaarAnchorLE a (schedule r t) := by
  obtain ⟨t,ht,he⟩ := hits r a.root (TreeN.maxN k a.b)
  refine ⟨t,TreeN.lt_of_le_of_lt (TreeN.le_maxN_left _ _) ht,
    TreeN.le_trans (TreeN.le_maxN_right _ _) (TreeN.le_of_lt ht),?_⟩
  rw [he]
  exact OmegaSelectedWordReach.origin

theorem not_above (r : N) (a : A) (k : TreeN) :
    ∃ t, lt k t ∧ ¬ OmegaHaarAnchorLE a (schedule r t) := by
  obtain ⟨t,ht,he⟩ := hits r (omegaStep z a.root z) k
  refine ⟨t,ht,?_⟩
  intro h
  obtain ⟨w,hw⟩ := (omegaSelectedWordReach_iff_image _ _ _ _).mp h.2
  rw [he] at hw
  exact omega_not_inCone_child_parent z a.root z ⟨ArityEmbedding.wordOmega w,hw⟩

theorem outward_once (m n : TreeN) (he : (p3dotOut m).root = (p3dotOut n).root) : m = n := by
  have hz : -TreeZ.ofN m = -TreeZ.ofN n := OmegaNode.spine.inj he
  have h := congrArg (fun u : TreeZ => -u) hz
  change - -TreeZ.ofN m = - -TreeZ.ofN n at h
  rw [neg_neg,neg_neg] at h
  exact TreeZ.ofN_injective h

theorem outward_no_revisit (v : N) :
    ¬ (∀ k : TreeN, ∃ t, lt k t ∧ (p3dotOut t).root = v) := by
  intro h
  obtain ⟨i,_,hi⟩ := h z
  obtain ⟨j,hj,hv⟩ := h i
  exact TreeN.ne_of_lt hj (outward_once _ _ (hi.trans hv.symm))

theorem outward_and_recurrent (r : N) (a : A) :
    (∃ k, ∀ t, le k t → OmegaHaarAnchorLE a (p3dotOut t)) ∧
    (∀ k, ∃ t, lt k t ∧ OmegaHaarAnchorLE a (schedule r t)) ∧
    (∀ k, ∃ t, lt k t ∧ ¬ OmegaHaarAnchorLE a (schedule r t)) :=
  ⟨p3dot_out_cofinal a,cofinal r a,not_above r a⟩

theorem no_monotone_tail (r : N) (k : TreeN) :
    ∃ i j, lt k i ∧ lt i j ∧ ¬ OmegaHaarAnchorLE (schedule r i) (schedule r j) := by
  obtain ⟨j,hj,h⟩ := not_above r (schedule r (s k)) (s k)
  exact ⟨s k,j,TreeN.lt_succ_self k,hj,h⟩

def visits (T : TreeN → A) (v : N) : TreeN → TreeN
  | [] => z
  | _ :: t => if (T t).root = v then s (visits T v t) else visits T v t

theorem visits_next (T : TreeN → A) (v : N) (t : TreeN) :
    visits T v (s t) = if (T t).root = v then s (visits T v t) else visits T v t := rfl

theorem rate_gap (v w : N) (hw : w ≠ v) (n : TreeN) :
    visits (schedule v) v (n+n) = visits (schedule w) v (n+n) + n := by
  induction n with
  | nil => rfl
  | cons c n ih =>
    cases c
    change visits (schedule v) v (s n + s n) =
      visits (schedule w) v (s n + s n) + s n
    rw [TreeN.succ_add,TreeN.add_succ,visits_next,visits_next,visits_next,visits_next,
      even_root,even_root,odd_root,odd_root,ite_eq_left rfl,ite_eq_right hw,ih]
    by_cases h : (scan n).1 = v
    · rw [ite_eq_left h,ite_eq_left h,TreeN.succ_add,TreeN.add_succ]
    · rw [ite_eq_right h,ite_eq_right h,TreeN.add_succ]

def origin : N := OmegaNode.spine TreeZ.zeroZ

def firstChild : N := omegaStep z origin z

theorem native_rate_gap (n : TreeN) :
    visits (schedule origin) origin (n+n) =
      visits (schedule firstChild) origin (n+n) + n ∧
    visits (schedule firstChild) firstChild (n+n) =
      visits (schedule origin) firstChild (n+n) + n := by
  have h : firstChild ≠ origin := omega_step_ne_self z origin z
  exact ⟨rate_gap origin firstChild h n,rate_gap firstChild origin (Ne.symm h) n⟩

theorem finite_upper (r : N) (views : List A) (k : TreeN) :
    ∃ t, lt k t ∧ ∀ a, InL a views → OmegaHaarAnchorLE a (schedule r t) := by
  have bound : ∃ n, ∀ m, le n m → ∀ a, InL a views → OmegaHaarAnchorLE a (p3dotOut m) := by
    induction views with
    | nil => exact ⟨z,fun _ _ _ h => h.elim⟩
    | cons a rest ih =>
      obtain ⟨n,hn⟩ := p3dot_out_cofinal a
      obtain ⟨j,hj⟩ := ih
      refine ⟨TreeN.maxN n j,?_⟩
      intro m hm b hb
      cases hb with
      | inl he =>
        rw [he]
        exact hn m (TreeN.le_trans (TreeN.le_maxN_left _ _) hm)
      | inr he => exact hj m (TreeN.le_trans (TreeN.le_maxN_right _ _) hm) b he
  obtain ⟨n,hn⟩ := bound
  obtain ⟨t,ht,he⟩ := cofinal r (p3dotOut n) k
  exact ⟨t,ht,fun a ha => omegaHaarAnchorLE_trans _ _ _ (hn n (TreeN.le_refl _) a ha) he⟩

theorem late_crossing (r : N) (a : A) (k : TreeN) :
    ∃ i j t, lt k i ∧ lt i j ∧ lt j t ∧ OmegaHaarAnchorLE a (schedule r i) ∧
      ¬ OmegaHaarAnchorLE a (schedule r j) ∧ OmegaHaarAnchorLE a (schedule r t) := by
  obtain ⟨i,hi,hu⟩ := cofinal r a k
  obtain ⟨j,hj,hd⟩ := not_above r a i
  obtain ⟨t,ht,hv⟩ := cofinal r a j
  exact ⟨i,j,t,hi,hj,ht,hu,hd,hv⟩

end LocalStar.Rootless.Revisit
