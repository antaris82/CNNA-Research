import D3LinearPause

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperETemporal CNNA.PaperELimit CNNA.PaperEAlgorithm
open CNNA.PaperELag CNNA.PaperEWaiting CNNA.PaperEWaiting.FiniteReturn
open CNNA.PaperEWaiting.NearEvenReturn CNNA.PaperEWaiting.PhaseLipschitz
open CNNA.PaperEWaiting.ActualIntervals CNNA.PaperEWaiting.ContactCross
open CNNA.PaperEWaiting.ActualCode CNNA.PaperEWaiting.Schedule CNNA.PaperEWaiting.FinitePause
open CNNA.PaperEWaiting.TransverseStability CNNA.PaperEPrototype.ReturnStep
open CNNA.PaperECompletion CNNA.PaperEWaiting.DoseProfile

namespace CNNA.PaperEWaiting.ExactNearEven

local notation "Q" => QStar
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "L" => TreeN.PathLE
local notation "T" => TreeN.PathLT
local notation "num" => (TreeR.natR : TreeN → F)
local notation "cn" => (natCast : TreeN → Q)
local notation "child" => Child (r248Arity o)
local notation "two" => (𝟙+𝟙:F)
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

private theorem num_next (n : TreeN) : num (s n)=num n+𝟙 := by
  rw [← TreeN.add_one,TreeR.natR_add,TreeR.natR_one]

theorem near_even_interval (j : child) :
    ∃ C₀ m : F, 𝟘<C₀ ∧ 𝟘<m ∧ ∀ t : TreeN, ∀ d E : F,
      𝟘<d → C₀*d<E → E+(C₀*d+C₀*d)≤m →
      Tiny (phaseX (s (t+t))+ -phaseX u) d →
      Tiny (phaseY (s (t+t))+phaseY u) d →
      NearEven (s (t+t)) (s t) E := by
  obtain ⟨a,m,ha,hm,hA⟩:=profile_constants j false
  obtain ⟨b,n,hb,hn,hB⟩:=profile_constants j true
  obtain ⟨δ,hδ,hδm,hδn⟩:=smaller hm hn
  let C₀:=a+b
  refine ⟨C₀,δ,TreeR.lt_trans ha (above hb),hδ,?_⟩
  intro t d E hd hbig hsmall hx hy
  let k:=s (t+t)
  let z:=C₀*d
  have hA' := hA k d (TreeR.le_of_lt hd) hx hy
  have hB' := hB k d (TreeR.le_of_lt hd) hx hy
  have l1:=TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hd) (TreeR.le_of_lt (above (x:=a) hb))
  have l2:=TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hd) (TreeR.le_of_lt (show b<a+b from by rw [add_comm]; exact above ha))
  rw [mul_comm d a,mul_comm d (a+b)] at l1
  rw [mul_comm d b,mul_comm d (a+b)] at l2
  have hpair : ∀ i : Bool, Tiny (profile i 𝟙 𝟙 (phaseX k) (phaseY k)+ -𝟙) z ∧
      profile i 𝟙 earlyQ (phaseX k) (phaseY k)+δ≤𝟙+z := by
    intro i
    cases i
    · exact ⟨hA'.1.widen l1,TreeR.le_trans (TreeR.add_le_add_left _ (TreeR.le_of_lt hδm))
        (TreeR.le_trans hA'.2 (TreeR.add_le_add_left 𝟙 l1))⟩
    · exact ⟨hB'.1.widen l2,TreeR.le_trans (TreeR.add_le_add_left _ (TreeR.le_of_lt hδn))
        (TreeR.le_trans hB'.2 (TreeR.add_le_add_left 𝟙 l2))⟩
  constructor
  · rw [TreeN.succ_add,TreeN.add_succ]
  · intro i
    have hf:=parity_contact j i true false t
    have he:=parity_contact j i true true t
    change eval (input i false k)=num t+profile i 𝟙 𝟙 (phaseX k) (phaseY k) at hf
    change eval (input i true k)=num t+profile i 𝟙 earlyQ (phaseX k) (phaseY k) at he
    obtain ⟨hF,hE⟩:=hpair i
    obtain ⟨hFhi,hFlo⟩:=from_small hF
    change eval (input i false k)<num (s t)+E ∧
      eval (input i true k)+E≤eval (input i false k)
    rw [hf,he,num_next,add_assoc]
    have hb : (𝟙:F)+z<𝟙+E := by
      have h:=TreeR.add_lt_add_right (𝟙:F) hbig
      rwa [add_comm z 𝟙,add_comm E 𝟙] at h
    have hh:=TreeR.add_lt_add_right (num t) (TreeR.lt_of_le_of_lt hFhi hb)
    rw [add_comm (profile i 𝟙 𝟙 (phaseX k) (phaseY k)),add_comm (𝟙+E)] at hh
    refine ⟨hh,?_⟩
    have hEδ : profile i 𝟙 earlyQ (phaseX k) (phaseY k)+(E+(z+z))≤𝟙+z :=
      TreeR.le_trans (TreeR.add_le_add_left _ hsmall) hE
    have hE' : profile i 𝟙 earlyQ (phaseX k) (phaseY k)+E+z≤𝟙 := by
      apply remove_r (z:=z)
      rw [add_assoc,add_assoc]
      exact hEδ
    rw [add_assoc]
    apply TreeR.add_le_add_left
    apply remove_r (z:=z)
    exact TreeR.le_trans hE' hFlo

private theorem above_index (a b : F) (hb : 𝟘<b) :
    ∃ n₀ : TreeN, T o n₀ ∧ ∀ n, L n₀ n → a < num n*b := by
  obtain ⟨r,hr,hrb⟩:=positive_inverse b hb
  obtain ⟨k,hk⟩:=TreeR.archimedean (a*r)
  refine ⟨s k,TreeN.zero_lt_succ _,fun n hn => ?_⟩
  have h:=TreeR.mul_lt_mul_of_pos_left hb hk
  rw [mul_left_comm b a,hrb,mul_one,mul_comm b (num k)] at h
  have hl : num k≤num n := (TreeR.natR_le_iff k n).1
    (TreeN.le_trans (TreeN.le_of_lt (TreeN.lt_succ_self _)) hn)
  exact TreeR.lt_of_lt_of_le h (by
    have h':=TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hb) hl
    rwa [mul_comm b (num k),mul_comm b (num n)] at h')

private theorem scaled_near (n : TreeN) (r : F) (hr : 𝟘<r)
    (hInv : num n*r=𝟙) (x : F) (h : num n*x≤two) : x≤two*r := by
  have t:=TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hr) h
  rw [← mul_assoc,mul_comm r (num n),hInv,one_mul,mul_comm r] at t
  exact t

theorem quantitative_integer_near_even (j : child) :
    ∃ B n₀ : TreeN, T o B ∧ T o n₀ ∧ ∀ n : TreeN, L n₀ n →
    ∃ r : F, 𝟘<r ∧ num n*r=𝟙 ∧
      ¬¬∃ t : TreeN, T (s (t+t)) (n+n) ∧ NearEven (s (t+t)) (s t) (num B*r) := by
  obtain ⟨M,hM,hphase⟩:=phase_shift_bound j
  obtain ⟨C,m,hC,hm,hclose⟩:=near_even_interval j
  let S₀:=C*(M*two+M*two)
  have hS:=TreeR.mul_pos hC (TreeR.lt_trans (TreeR.mul_pos hM twice_pos)
    (above (TreeR.mul_pos hM twice_pos)))
  obtain ⟨B,hB⟩:=TreeR.archimedean S₀
  have hBpos : T o B := by
    cases B with
    | nil =>
      change S₀<num o at hB
      rw [TreeR.natR_zero] at hB
      exact False.elim (TreeR.lt_irrefl _ (TreeR.lt_trans hS hB))
    | cons i B => exact TreeN.zero_lt_succ _
  obtain ⟨a,ha,ha'⟩:=above_index two (ofQ quarterQ) (by
    rw [← ofQ_zero]; exact ofQ_lt_ofQ quarter_pos)
  obtain ⟨b,hb,hb'⟩:=above_index (num B+(S₀+S₀)) m hm
  refine ⟨B,a+b,hBpos,TreeN.lt_of_lt_of_le ha (TreeN.le_add_right _ _),?_⟩
  intro n hn
  have hna:=TreeN.le_trans (TreeN.le_add_right a b) hn
  have hnb:=TreeN.le_trans (TreeN.le_add_left b a) hn
  have hn0:=TreeN.lt_of_lt_of_le ha hna
  have hnpos : 𝟘<num n := by
    have h : num u≤num n := (TreeR.natR_le_iff u n).1 (TreeN.succ_le_of_lt hn0)
    rw [TreeR.natR_one] at h
    exact TreeR.lt_of_lt_of_le TreeR.zero_lt_one h
  obtain ⟨r,hr,hrInv⟩:=positive_inverse (num n) hnpos
  let ε:=two*r
  let d:=M*ε+M*ε
  have hε:=TreeR.mul_pos twice_pos hr
  have hd:=TreeR.lt_trans (TreeR.mul_pos hM hε) (above (TreeR.mul_pos hM hε))
  have εsmall : ε<ofQ quarterQ := by
    have h:=TreeR.mul_lt_mul_of_pos_left hr (ha' n hna)
    rw [mul_comm r two,← mul_assoc r (num n),mul_comm r (num n),hrInv,one_mul] at h
    exact h
  have eq : C*d=S₀*r := by
    unfold d ε S₀
    rw [← mul_assoc M,← right_distrib,← mul_assoc]
  have hbig : C*d<num B*r := by
    rw [eq]
    have t:=TreeR.mul_lt_mul_of_pos_left hr hB
    rwa [mul_comm r S₀,mul_comm r (num B)] at t
  have hsmall : num B*r+(C*d+C*d)≤m := by
    have h:=TreeR.mul_lt_mul_of_pos_left hr (hb' n hnb)
    rw [mul_comm r (num B+(S₀+S₀)),right_distrib,right_distrib,← mul_assoc r (num n),
      mul_comm r (num n),hrInv,one_mul] at h
    rw [eq]
    exact TreeR.le_of_lt h
  refine ⟨r,hr,hrInv,?_⟩
  intro no
  apply near_return n hn0
  rintro ⟨t,ht,htn,hh⟩
  have hnR : D (t+t)≤ε ∨ 𝟙+ -D (t+t)≤ε := by
    rcases hh with h|h
    · exact Or.inl (scaled_near n r hr hrInv _ h)
    · exact Or.inr (scaled_near n r hr hrInv _ h)
  obtain ⟨hx,hy⟩:=hphase o (t+t) ε (TreeR.le_of_lt hε) εsmall hnR
  rw [TreeN.zero_add,phase_zero.1] at hx
  rw [TreeN.zero_add,phase_zero.2,neg_zero,add_zero] at hy
  obtain ⟨z,rfl⟩:=TreeN.pos_iff_succ ht
  rw [TreeN.succ_add,TreeN.add_succ] at hx hy
  obtain ⟨hX,hY⟩:=backward_close j (s (z+z)) (M*ε) hx hy
  have hn':T (s (z+z)) (n+n) := by
    have hh:=TreeN.le_trans (TreeN.add_le_add_right (s z) htn) (TreeN.add_le_add_left n htn)
    rw [TreeN.succ_add,TreeN.add_succ] at hh
    exact TreeN.lt_of_succ_le hh
  exact no ⟨z,hn',hclose z d (num B*r) hd hbig hsmall hX hY⟩


def ScaledArm (n B t : TreeN) (i : Bool) : Prop :=
    num n*eval (input i false (s (t+t))) < num n*num (s t)+num B ∧
    num n*eval (input i true (s (t+t)))+num B ≤ num n*eval (input i false (s (t+t)))

def ScaledNear (n B t : TreeN) : Prop := ScaledArm n B t false ∧ ScaledArm n B t true

theorem scaled_near_iff (n B t : TreeN) {r : F} (hr : 𝟘<r) (hn : T o n)
    (hinv : num n*r=𝟙) :
    ScaledNear n B t ↔ NearEven (s (t+t)) (s t) (num B*r) := by
  have hn' : 𝟘<num n := by
    change 𝟘<ofQ (cn n)
    rw [← ofQ_zero]
    exact ofQ_lt_ofQ (natCast_pos hn)
  let k:=s (t+t)
  have eq : num n*(num B*r)=num B := by rw [mul_left_comm (num n) (num B),hinv,mul_one]
  have eq' : r*(num n*num (s t))=num (s t) := by rw [← mul_assoc,mul_comm r,hinv,one_mul]
  constructor
  · intro h
    constructor
    · rw [TreeN.succ_add,TreeN.add_succ]
    · intro i
      have h' : ScaledArm n B t i := by cases i; exact h.1; exact h.2
      obtain ⟨h1,h2⟩:=h'
      change num n*eval (input i false k)<num n*num (s t)+num B at h1
      change num n*eval (input i true k)+num B≤num n*eval (input i false k) at h2
      have x:=TreeR.mul_lt_mul_of_pos_left hr h1
      have y:=TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hr) h2
      rw [left_distrib,← mul_assoc r (num n),mul_comm r (num n),hinv,one_mul,eq',mul_comm r (num B)] at x
      rw [left_distrib,← mul_assoc r (num n),mul_comm r (num n),hinv,one_mul,mul_comm r (num B),
        ← mul_assoc r (num n),mul_comm r (num n),hinv,one_mul] at y
      exact ⟨x,y⟩
  · intro h
    have all : ∀ i : Bool, ScaledArm n B t i := by
      intro i
      obtain ⟨h1,h2⟩:=h.2 i
      have x:=TreeR.mul_lt_mul_of_pos_left hn' h1
      have y:=TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hn') h2
      rw [left_distrib,eq] at x y
      exact ⟨x,y⟩
    exact ⟨all false,all true⟩

private def dec_quad_le (a b : Quad) : Decidable (eval a≤eval b) := by
  letI := decideLt b a
  exact decidable_of_iff (¬ eval b<eval a) ⟨TreeR.le_of_not_lt,TreeR.not_lt_of_le⟩

private def dec_scaled_arm (n B t : TreeN) (i : Bool) : Decidable (ScaledArm n B t i) := by
  let k:=s (t+t)
  let a:=product (qconst (cn n)) (input i false k)
  let b:=qadd (qconst (cn n*cn (s t))) (qconst (cn B))
  let c:=qadd (product (qconst (cn n)) (input i true k)) (qconst (cn B))
  have ea : eval a=num n*eval (input i false k) := by
    rw [product_eval,eval_const]
    rfl
  have eb : eval b=num n*num (s t)+num B := by
    rw [eval_add,eval_const,eval_const,ofQ_mul]
    rfl
  have ec : eval c=num n*eval (input i true k)+num B := by
    rw [eval_add,product_eval,eval_const,eval_const]
    rfl
  letI := decideLt a b
  letI := dec_quad_le c a
  exact decidable_of_iff (eval a<eval b ∧ eval c≤eval a) (by rw [ea,eb,ec]; exact Iff.rfl)

def dec_scaled_near (n B t : TreeN) : Decidable (ScaledNear n B t) := by
  unfold ScaledNear
  letI := dec_scaled_arm n B t false
  letI := dec_scaled_arm n B t true
  infer_instance

theorem exact_near_even (j : child) :
    ∃ B n₀ : TreeN, T o B ∧ T o n₀ ∧ ∀ n : TreeN, L n₀ n →
      ∃ r : F, 𝟘<r ∧ num n*r=𝟙 ∧
      ∃ t : TreeN, T (s (t+t)) (n+n) ∧ NearEven (s (t+t)) (s t) (num B*r) := by
  obtain ⟨B,n₀,hB,hn₀,h⟩:=quantitative_integer_near_even j
  refine ⟨B,n₀,hB,hn₀,?_⟩
  intro n hn
  obtain ⟨r,hr,hrInv,hh⟩:=h n hn
  have hnp:=TreeN.lt_of_lt_of_le hn₀ hn
  refine ⟨r,hr,hrInv,?_⟩
  let P := fun t : TreeN => T (s (t+t)) (n+n) ∧ ScaledNear n B t
  have dec : ∀ t, Decidable (P t) := by
    intro t
    letI:=TreeN.decLT (s (t+t)) (n+n)
    letI:=dec_scaled_near n B t
    exact inferInstanceAs (Decidable (_ ∧ _))
  have hnn : ¬¬∃ t, T t n ∧ P t := by
    intro no
    apply hh
    rintro ⟨t,ht,hnear⟩
    have ht' : T t n := by
      rcases TreeN.le_or_lt n t with hle|hlt
      · have hp:=TreeN.le_trans (TreeN.add_le_add_right n hle) (TreeN.add_le_add_left t hle)
        exact False.elim (TreeN.not_lt_of_le hp (TreeN.lt_trans (TreeN.lt_succ_self _) ht))
      · exact hlt
    exact no ⟨t,ht',ht,(scaled_near_iff n B t hr hnp hrInv).2 hnear⟩
  obtain ⟨t,_,ht,ht'⟩:=finite_exists_of_nn dec n hnn
  exact ⟨t,ht,(scaled_near_iff n B t hr hnp hrInv).1 ht'⟩

end CNNA.PaperEWaiting.ExactNearEven
