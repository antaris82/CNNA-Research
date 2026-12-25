import D3Deadline
import D3ActualCode

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeBinary CNNA.PaperETemporal CNNA.PaperELimit
open CNNA.PaperEWindow CNNA.DotActiveDetector CNNA.PaperERegeneration
open CNNA.PaperECompletion CNNA.PaperEWaiting CNNA.PaperEWaiting.ActualCode
open CNNA.PaperEWaiting.Schedule CNNA.PaperEAlgorithm

namespace CNNA.PaperEWaiting.FinitePause

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "L" => TreeN.PathLE
local notation "T" => TreeN.PathLT
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "child" => Child (r248Arity o)

def ActualStart (k : TreeN) (v : F) : Prop :=
  ∃ i e : Bool, starts i e k = true ∧ v = excess i e k

theorem actual_legal (j : child) : ∀ k v, ActualStart k v → 𝟘<v ∧ v≤𝟙 := by
  rintro k v ⟨i,e,h,rfl⟩
  exact ⟨(excess_pos_iff j i e k).2 h,(excess_bounds j i e k).2⟩

theorem stored_iff_full (p : N) (g : FFLateralSite) {v : H p} (h : Live p g v) :
    Stored p g v ↔ lamp p g v = 𝟙 := by
  refine ⟨fun hs => stored_lamp p g hs h.2,?_⟩
  intro hf
  obtain ⟨a,w,hw,he⟩:=as_split p g h.1
  have z:=split_balance p g h.2 a hw he
  rw [hf,add_comm] at z
  have z':a*a=𝟘 := by
    have t:=congrArg (fun x : F => x + -(𝟙:F)) z
    rw [add_assoc,add_neg_cancel,add_zero] at t
    exact t
  have az:a=𝟘 := by
    apply TreeR.eq_of_not_apart
    intro ha
    exact TreeR.mul_ne_zero' (TreeR.ne_of_apart ha) (TreeR.ne_of_apart ha) z'
  rw [he,az,omegaHaarCompletion_scale_zero,omegaHaarCompletion_zero_add]
  exact hw

def AllFull (p : N) (g : FFLateralSite) (K G : F) (n d : TreeN) : Prop :=
  ∀ k : TreeN, T k n → ∀ i e : Bool, starts i e k=true →
      lamp p g (orbit p g K (start_cell p g (G*excess i e k)) d)=𝟙

theorem complete_iff (p : N) (g : FFLateralSite) (K G : F) (n d : TreeN) :
    CompleteBy p g ActualStart K G n d ↔ AllFull p g K G n d := by
  refine ⟨fun h k hk i e hs => (h k hk _ ⟨i,e,hs,rfl⟩).2,?_⟩
  rintro h k hk v ⟨i,e,hs,rfl⟩
  have hf:=h k hk i e hs
  exact ⟨(stored_iff_full p g (live_orbit p g K (live_contact p g _ _ (ready_live p g)) d)).2 hf,hf⟩

private def finite_all {P : TreeN → Prop} (dec : ∀ k, Decidable (P k)) :
    (n : TreeN) → Decidable (∀ k : TreeN, T k n → P k)
  | [] => isTrue (fun k hk => False.elim (TreeN.not_lt_zero k hk))
  | _::n =>
    match finite_all dec n, dec n with
    | isTrue h, isTrue hn => isTrue (fun k hk => by
        rcases TreeN.le_or_lt n k with hnk|hkn
        · have eq : k=n:=TreeN.le_antisymm (TreeN.le_of_lt_succ hk) hnk
          exact eq.symm ▸ hn
        · exact h k hkn)
    | isFalse h, _ => isFalse (fun h' => h (fun k hk => h' k (TreeN.lt_trans hk (TreeN.lt_succ_self _))))
    | _, isFalse h => isFalse (fun h' => h (h' n (TreeN.lt_succ_self _)))

private theorem all_bool {P : Bool → Prop} (h : P false ∧ P true) : ∀ b, P b := by
  intro b
  cases b
  · exact h.1
  · exact h.2

private def bool_all {P : Bool → Prop} (dec : ∀ b, Decidable (P b)) : Decidable (∀ b, P b) :=
  match dec false, dec true with
  | isTrue a,isTrue b => isTrue (all_bool ⟨a,b⟩)
  | isFalse a,_ => isFalse (fun h => a (h false))
  | _,isFalse b => isFalse (fun h => b (h true))

private def dec_full (p : N) (g : FFLateralSite) (K G : Quad) (k d : TreeN) (i e : Bool) :
    Decidable (starts i e k=true → lamp p g (orbit p g (eval K)
      (start_cell p g (eval G*excess i e k)) d)=𝟙) := by
  have e₀:=orbit_eval p g K G (excessQ i e k) d
  have h₀ : lamp p g (orbit p g (eval K) (start_cell p g (eval G*excess i e k)) d)≤𝟙 :=
    (lamp_bounds p g (live_orbit p g (eval K) (live_contact p g _ _ (ready_live p g)) d)).2
  cases hs : starts i e k with
  | false => exact isTrue (fun h => False.elim (Bool.false_ne_true h))
  | true =>
    let a:=qOrbit K G (excessQ i e k) d
    let oneQ:=qconst (𝟙:QStar)
    have e₁:eval oneQ=𝟙 := by rw [eval_const,ofQ_one]
    cases decideLt a oneQ with
    | isFalse h => exact isTrue (fun _ => TreeR.le_antisymm h₀ (TreeR.le_of_not_lt (fun z => h (by rw [e₁,e₀]; exact z))))
    | isTrue h =>
      exact isFalse (fun h' => by
        rw [e₁,e₀] at h
        change lamp p g (orbit p g (eval K) (start_cell p g (eval G*excess i e k)) d)<𝟙 at h
        rw [h' rfl] at h
        exact TreeR.lt_irrefl _ h)

def dec_complete (p : N) (g : FFLateralSite) (K G : Quad) (n d : TreeN) :
    Decidable (CompleteBy p g ActualStart (eval K) (eval G) n d) := by
  letI : Decidable (AllFull p g (eval K) (eval G) n d) := finite_all (fun k => bool_all (fun i => bool_all (fun e => dec_full p g K G k d i e))) n
  exact decidable_of_iff _ (complete_iff p g (eval K) (eval G) n d).symm

private theorem least_search {P : TreeN → Prop} (dec : ∀ n, Decidable (P n)) :
    ∀ n, (∃ j, T j n ∧ Least P j) ∨ (∀ j, T j n → ¬ P j) := by
  intro n
  induction n with
  | nil => exact Or.inr (fun j hj => False.elim (TreeN.not_lt_zero j hj))
  | cons i n ih =>
    cases i
    rcases ih with ⟨j,hj,hP⟩|hno
    · exact Or.inl ⟨j,TreeN.lt_trans hj (TreeN.lt_succ_self _),hP⟩
    · cases dec n with
      | isTrue hn =>
        refine Or.inl ⟨n,TreeN.lt_succ_self _,hn,?_⟩
        intro t ht
        rcases TreeN.le_or_lt n t with h|h
        · exact h
        · exact False.elim (hno t h ht)
      | isFalse hn =>
        refine Or.inr (fun j hj => ?_)
        rcases TreeN.le_or_lt n j with h|h
        · have eq:=TreeN.le_antisymm (TreeN.le_of_lt_succ hj) h
          exact eq.symm ▸ hn
        · exact hno j h

theorem least_exists_of_bounded {P : TreeN → Prop} (dec : ∀ n, Decidable (P n))
    {n : TreeN} (h : P n) : ∃ j, L j n ∧ Least P j := by
  rcases least_search dec (s n) with ⟨j,hj,hP⟩|hno
  · exact ⟨j,TreeN.le_of_lt_succ hj,hP⟩
  · exact False.elim (hno n (TreeN.lt_succ_self _) h)


private theorem full_monotone (p : N) (g : FFLateralSite) (K : F) {x : H p}
    (hx : Live p g x) {a b : TreeN} (hab : L a b)
    (ha : lamp p g (orbit p g K x a)=𝟙) :
    lamp p g (orbit p g K x b)=𝟙 := by
  apply TreeR.le_antisymm (lamp_bounds p g (live_orbit p g K hx b)).2
  have h:=lamp_later p g (κ:=K) hx hab
  rwa [ha] at h

private theorem single_exists (j : child) (p : N) (g : FFLateralSite)
    {K G : F} (hk : 𝟙<K) (hg : 𝟙≤G) (k : TreeN) (i e : Bool) :
    ∃ d, starts i e k=true → lamp p g (orbit p g K (start_cell p g (G*excess i e k)) d)=𝟙 := by
  cases hs : starts i e k with
  | false => exact ⟨o,fun h => False.elim (Bool.false_ne_true h)⟩
  | true =>
    let v:=excess i e k
    have hv:𝟘<v:=(excess_pos_iff j i e k).2 hs
    have h0:=TreeR.le_trans (TreeR.le_of_lt TreeR.zero_lt_one) hg
    have hy:=yield_covers h0 (TreeR.le_of_lt TreeR.zero_lt_one)
      (show 𝟙≤G*𝟙 by rwa [mul_one]) (excess_bounds j i e k).2
    have hl : v≤lamp p g (start_cell p g (G*v)) := by
      rw [start_cell,lamp_fresh,one_mul]
      rw [mul_one] at hy
      exact hy
    obtain ⟨d,h⟩:=finished p g hk (live_contact p g _ _ (ready_live p g)) (TreeR.lt_of_lt_of_le hv hl)
    exact ⟨d,fun _ => by
      have z:=(h o).2.1
      rwa [TreeN.add_zero] at z⟩

private theorem finite_bound {P : TreeN → TreeN → Prop}
    (mono : ∀ k a b, L a b → P k a → P k b)
    (every : ∀ k, ∃ d, P k d) :
    ∀ n, ∃ d, ∀ k, T k n → P k d := by
  intro n
  induction n with
  | nil => exact ⟨o,fun k hk => False.elim (TreeN.not_lt_zero k hk)⟩
  | cons i n ih =>
    cases i
    obtain ⟨a,ha⟩:=ih
    obtain ⟨b,hb⟩:=every n
    refine ⟨a+b,fun k hk => ?_⟩
    rcases TreeN.le_or_lt n k with hn|hn
    · have eq:=TreeN.le_antisymm (TreeN.le_of_lt_succ hk) hn
      subst k
      exact mono n b (a+b) (TreeN.le_add_left _ _) hb
    · exact mono k a (a+b) (TreeN.le_add_right _ _) (ha k hn)

theorem finite_pause_exists (j : child) (p : N) (g : FFLateralSite)
    {K G : F} (hk : 𝟙<K) (hg : 𝟙≤G) (n : TreeN) :
    ∃ d, CompleteBy p g ActualStart K G n d := by
  let P : TreeN → TreeN → Prop := fun k d => ∀ i e : Bool, starts i e k=true →
      lamp p g (orbit p g K (start_cell p g (G*excess i e k)) d)=𝟙
  have hm : ∀ k a b, L a b → P k a → P k b := by
    intro k a b hab h i e hs
    exact full_monotone p g K (live_contact p g _ _ (ready_live p g)) hab (h i e hs)
  have every : ∀ k, ∃ d, P k d := by
    intro k
    obtain ⟨a,ha⟩:=single_exists j p g hk hg k false false
    obtain ⟨b,hb⟩:=single_exists j p g hk hg k false true
    obtain ⟨c,hc⟩:=single_exists j p g hk hg k true false
    obtain ⟨d,hd⟩:=single_exists j p g hk hg k true true
    refine ⟨(a+b)+(c+d),fun i e hs => ?_⟩
    have h₁ : L (a+b) ((a+b)+(c+d)) := TreeN.le_add_right _ _
    have h₂ : L (c+d) ((a+b)+(c+d)) := TreeN.le_add_left _ _
    cases i <;> cases e
    · exact full_monotone p g K (live_contact p g _ _ (ready_live p g))
        (TreeN.le_trans (TreeN.le_add_right _ _) h₁) (ha hs)
    · exact full_monotone p g K (live_contact p g _ _ (ready_live p g))
        (TreeN.le_trans (TreeN.le_add_left _ _) h₁) (hb hs)
    · exact full_monotone p g K (live_contact p g _ _ (ready_live p g))
        (TreeN.le_trans (TreeN.le_add_right _ _) h₂) (hc hs)
    · exact full_monotone p g K (live_contact p g _ _ (ready_live p g))
        (TreeN.le_trans (TreeN.le_add_left _ _) h₂) (hd hs)
  obtain ⟨d,h⟩:=finite_bound hm every n
  exact ⟨d,(complete_iff p g K G n d).2 h⟩

theorem least_pause (j : child) (p : N) (g : FFLateralSite)
    (K G : Quad) (hk : 𝟙<eval K) (hg : 𝟙≤eval G) (n : TreeN) :
    ∃ d, Least (CompleteBy p g ActualStart (eval K) (eval G) n) d := by
  obtain ⟨b,hb⟩:=finite_pause_exists j p g hk hg n
  obtain ⟨d,_,hd⟩:=least_exists_of_bounded (dec_complete p g K G n) hb
  exact ⟨d,hd⟩

theorem least_unique {P : TreeN → Prop} {a b : TreeN}
    (ha : Least P a) (hb : Least P b) : a=b :=
  TreeN.le_antisymm (ha.2 b hb.1) (hb.2 a ha.1)

theorem least_grows (p : N) (g : FFLateralSite) (K G : F)
    {n m a b : TreeN} (h : L n m)
    (ha : Least (CompleteBy p g ActualStart K G n) a)
    (hb : Least (CompleteBy p g ActualStart K G m) b) : L a b := by
  exact ha.2 b (fun k hk v hv => hb.1 k (TreeN.lt_of_lt_of_le hk h) v hv)


theorem finite_exists_of_nn {P : TreeN → Prop} (dec : ∀ k, Decidable (P k))
    (n : TreeN) (h : ¬¬∃ k, T k n ∧ P k) : ∃ k, T k n ∧ P k := by
  rcases least_search dec n with ⟨k,hk,hp⟩|hn
  · exact ⟨k,hk,hp.1⟩
  · exact False.elim (h (fun ⟨k,hk,hp⟩ => hn k hk hp))

def dec_small (n B k : TreeN) (i e : Bool) :
    Decidable (starts i e k=true ∧ TreeR.natR n*excess i e k < (TreeR.natR B:F)) := by
  let a:=product (qconst (natCast n : QStar)) (excessQ i e k)
  let b:=qconst (natCast B : QStar)
  have eq : eval a = TreeR.natR n*excess i e k := by
    unfold a excess
    rw [product_eval,eval_const]
    rfl
  have eb : eval b = (TreeR.natR B:F) := eval_const _
  have de : Decidable (eval a<eval b) := decideLt a b
  rw [eq,eb] at de
  letI := de
  infer_instance

def dec_small_any (n B k : TreeN) :
    Decidable (∃ i e : Bool, starts i e k=true ∧ TreeR.natR n*excess i e k < (TreeR.natR B:F)) := by
  have de:=bool_all (fun i => bool_all (fun e => @instDecidableNot _ (dec_small n B k i e)))
  cases de with
  | isTrue h => exact isFalse (fun ⟨i,e,hh⟩ => h i e hh)
  | isFalse h =>
    cases dec_small n B k false false with
    | isTrue hh => exact isTrue ⟨false,false,hh⟩
    | isFalse hff =>
      cases dec_small n B k false true with
      | isTrue hh => exact isTrue ⟨false,true,hh⟩
      | isFalse hft =>
        cases dec_small n B k true false with
        | isTrue hh => exact isTrue ⟨true,false,hh⟩
        | isFalse htf =>
          cases dec_small n B k true true with
          | isTrue hh => exact isTrue ⟨true,true,hh⟩
          | isFalse htt =>
            exact False.elim (h (all_bool ⟨all_bool ⟨hff,hft⟩,all_bool ⟨htf,htt⟩⟩))

end CNNA.PaperEWaiting.FinitePause
