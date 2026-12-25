import D3NearEven
import D3TransverseStability

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperETemporal CNNA.PaperELimit
open CNNA.PaperELag CNNA.PaperEWaiting CNNA.PaperEWaiting.FiniteReturn
open CNNA.PaperEWaiting.DoseProfile CNNA.PaperEWaiting.ActualIntervals
open CNNA.PaperEWaiting.NearEvenReturn CNNA.PaperEWaiting.PhaseLipschitz
open CNNA.PaperEWaiting.Schedule CNNA.PaperEPrototype.ReturnStep
open CNNA.PaperEWaiting.TransverseStability CNNA.PaperECompletion CNNA.PaperERegeneration

namespace CNNA.PaperEWaiting.QuantitativeReturn

local notation "F" => TreeR QStar
local notation "Q" => QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "L" => TreeN.PathLE
local notation "T" => TreeN.PathLT
local notation "num" => (TreeR.natR : TreeN → F)
local notation "child" => Child (r248Arity o)
local notation "two" => (𝟙+𝟙:F)
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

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

theorem quantitative_near_even (j : child) :
    ∃ B : F, 𝟘<B ∧ ∃ n₀ : TreeN, T o n₀ ∧ ∀ n : TreeN, L n₀ n →
    ∃ r : F, 𝟘<r ∧ num n*r=𝟙 ∧
      ¬¬∃ k t : TreeN, T k (n+n) ∧ NearEven k t (B*r) := by
  obtain ⟨M,hM,hphase⟩:=phase_shift_bound j
  obtain ⟨C,m,hC,hm,hclose⟩:=uniform_near_even j
  let B := C*(M*two+M*two)+C*(M*two+M*two)
  have hMtwo:=TreeR.mul_pos hM twice_pos
  have hMM:=TreeR.lt_trans hMtwo (above hMtwo)
  have hCM:=TreeR.mul_pos hC hMM
  have hB:𝟘<B:=TreeR.lt_trans hCM (above hCM)
  obtain ⟨a,ha,ha'⟩:=above_index two (ofQ quarterQ) (by
    rw [← ofQ_zero]; exact ofQ_lt_ofQ quarter_pos)
  obtain ⟨b,hb,hb'⟩:=above_index (B+B) m hm
  refine ⟨B,hB,a+b,TreeN.lt_of_lt_of_le ha (TreeN.le_add_right _ _),?_⟩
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
  have eB : C*d+C*d=B*r := by
    unfold d ε B
    let A:=PE.var o
    let H:=PE.var (s o)
    let R:=PE.var (s (s o))
    let Tv:=PE.var (s (s (s o)))
    exact polyCheck_sound (lookup [C,M,r,two]) (show polyCheck
      (A*(H*(Tv*R)+H*(Tv*R))+A*(H*(Tv*R)+H*(Tv*R)))
      ((A*(H*Tv+H*Tv)+A*(H*Tv+H*Tv))*R)=true from by decide +kernel)
  have small : (C*d+C*d)+(C*d+C*d)≤m := by
    have h:=TreeR.mul_lt_mul_of_pos_left hr (hb' n hnb)
    rw [mul_comm r (B+B),right_distrib,← mul_assoc r (num n),mul_comm r (num n),hrInv,one_mul] at h
    rw [eB]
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
  have hnear:=hclose z d hd small hX hY
  rw [eB] at hnear
  exact no ⟨_,_,hn',hnear⟩


theorem late_actual (j : child) {k : TreeN} {v : F} (h : LateStart k v) :
    CNNA.PaperEWaiting.FinitePause.ActualStart k v := by
  obtain ⟨i,hi,rfl⟩:=h
  have ha:=before_spec i false k
  change num (book i true k).1+eval (book i true k).2=eval (input i true k) ∧
    𝟘≤eval (book i true k).2 ∧ eval (book i true k).2<𝟙 at ha
  have hle := TreeR.add_le_add_left (num (book i true k).1) ha.2.1
  rw [add_zero,ha.1] at hle
  have hd:=count_delta j i false k
  change (book i false k).1=(book i true k).1+(CNNA.PaperEWaiting.ActualCode.stepAt i false k).1 at hd
  have hs : CNNA.PaperEWaiting.ActualCode.starts i false k=true := by
    unfold CNNA.PaperEWaiting.ActualCode.starts
    cases eq : (CNNA.PaperEWaiting.ActualCode.stepAt i false k).1 with
    | nil =>
      rw [eq] at hd
      change (book i false k).1=(book i true k).1+o at hd
      rw [TreeN.add_zero] at hd
      rw [hd] at hi
      exact False.elim (TreeR.not_lt_of_le hle hi)
    | cons a t => rfl
  refine ⟨i,false,hs,?_⟩
  unfold CNNA.PaperEWaiting.ActualCode.excess CNNA.PaperEWaiting.ActualCode.excessQ
  rw [ite_eq_left hs]

theorem quantitative_small_start (j : child) :
    ∃ B : F, 𝟘<B ∧ ∃ n₀ : TreeN, T o n₀ ∧ ∀ n : TreeN, L n₀ n →
      ¬¬∃ k : TreeN, T k (n+n) ∧ ∃ v : F,
        CNNA.PaperEWaiting.FinitePause.ActualStart k v ∧ num n*v<B := by
  obtain ⟨B,hB,n₀,hn₀,h⟩:=quantitative_near_even j
  refine ⟨B,hB,n₀,hn₀,?_⟩
  intro n hn
  obtain ⟨r,hr,hInv,hnear⟩:=h n hn
  have hnp := TreeR.lt_of_lt_of_le TreeR.zero_lt_one
    (show 𝟙≤num n from by
      rw [← TreeR.natR_one]
      exact (TreeR.natR_le_iff _ _).1 (TreeN.succ_le_of_lt (TreeN.lt_of_lt_of_le hn₀ hn)))
  intro no
  apply hnear
  rintro ⟨k,t,hk,ht⟩
  obtain ⟨v,hv,hlt⟩:=even_transfer j ht
  have h' := TreeR.mul_lt_mul_of_pos_left hnp hlt
  rw [mul_left_comm (num n) B,hInv,mul_one] at h'
  exact no ⟨k,hk,v,late_actual j hv,h'⟩

theorem common_pause_obstruction (j : child) (p : OmegaNode o) (g : FFLateralSite)
    {K G : F} (hk : 𝟙<K) (hg : 𝟙≤G) :
    ∃ B : F, 𝟘<B ∧ ∃ n₀ : TreeN, T o n₀ ∧ ∀ n d : TreeN, L n₀ n →
      bound K d * G * B ≤ num n →
      ¬ CompleteBy p g CNNA.PaperEWaiting.FinitePause.ActualStart K G (n+n) d := by
  obtain ⟨B,hB,n₀,hn₀,hs⟩:=quantitative_small_start j
  refine ⟨B,hB,n₀,hn₀,?_⟩
  intro n d hn hbound hf
  apply hs n hn
  rintro ⟨k,hk',v,hv,hsmall⟩
  obtain ⟨hp,hu⟩:=CNNA.PaperEWaiting.FinitePause.actual_legal j k v hv
  have z:=TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hp) hbound
  rw [mul_comm v (bound K d*G*B),mul_comm v (num n),mul_assoc (bound K d*G),mul_comm B v,← mul_assoc] at z
  have hlt:=TreeR.lt_of_le_of_lt z hsmall
  obtain ⟨r,hr,hrInv⟩:=positive_inverse B hB
  have ht := TreeR.mul_lt_mul_of_pos_left hr hlt
  rw [mul_left_comm r (bound K d*G*v),mul_comm r B,hrInv,mul_one,mul_assoc] at ht
  have hh:=(window p g hk hg (TreeR.le_of_lt hp) hu d).1 ht
  rw [(hf k hk' v hv).2] at hh
  exact TreeR.lt_irrefl _ hh


theorem small_start_exact (j : child) :
    ∃ B n₀ : TreeN, T o B ∧ T o n₀ ∧ ∀ n : TreeN, L n₀ n →
      ∃ k : TreeN, T k (n+n) ∧ ∃ i e : Bool,
        CNNA.PaperEWaiting.ActualCode.starts i e k=true ∧
        num n*CNNA.PaperEWaiting.ActualCode.excess i e k<num B := by
  obtain ⟨b,hb,n₀,hn₀,hs⟩:=quantitative_small_start j
  obtain ⟨B,hB⟩:=TreeR.archimedean b
  have hB0 : T o B := by
    cases B with
    | nil =>
      change b<num o at hB
      rw [TreeR.natR_zero] at hB
      exact False.elim (TreeR.lt_irrefl _ (TreeR.lt_trans hb hB))
    | cons a B => exact TreeN.zero_lt_succ _
  refine ⟨B,n₀,hB0,hn₀,?_⟩
  intro n hn
  apply FinitePause.finite_exists_of_nn (FinitePause.dec_small_any n B) (n+n)
  intro no
  apply hs n hn
  rintro ⟨k,hk,v,⟨i,e,hi,rfl⟩,hv⟩
  exact no ⟨k,hk,i,e,hi,TreeR.lt_trans hv hB⟩

end CNNA.PaperEWaiting.QuantitativeReturn
