import D3QuantitativeReturn

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeBinary CNNA.PaperETemporal
open CNNA.PaperELag CNNA.PaperEWaiting CNNA.PaperEWaiting.Schedule
open CNNA.PaperEWaiting.FinitePause CNNA.PaperEWaiting.QuantitativeReturn
open CNNA.PaperEWaiting.ActualCode CNNA.PaperEWaiting.TransverseStability
open CNNA.PaperECompletion CNNA.PaperERegeneration

namespace CNNA.PaperEWaiting.ActualPauseBand
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "L" => TreeN.PathLE
local notation "T" => TreeN.PathLT
local notation "num" => (TreeR.natR : TreeN → F)
local notation "child" => Child (r248Arity o)
local notation "two" => (𝟙+𝟙:F)
local notation "H" => c109Half
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

theorem dyadic_amp (q : TreeN) : num (dyadic q)=amplifier two q := by
  induction q with
  | nil => exact TreeR.natR_one
  | cons a q ih =>
    cases a
    change num (dyadic q+dyadic q)=two*amplifier two q
    rw [TreeR.natR_add,ih,right_distrib,one_mul]

theorem dyadic_ge (q : TreeN) : L (s q) (dyadic q) := by
  induction q with
  | nil => exact TreeN.le_refl _
  | cons a q ih =>
    cases a
    exact TreeN.succ_le_of_lt (TreeN.lt_of_le_of_lt ih (dyadic_strict q))

theorem amp_product (a b : F) (q : TreeN) : amplifier (a*b) q=amplifier a q*amplifier b q := by
  induction q with
  | nil => exact (one_mul _).symm
  | cons x q ih =>
    cases x
    change (a*b)*amplifier (a*b) q=(a*amplifier a q)*(b*amplifier b q)
    rw [ih,mul_mul_mul_comm]

private theorem scale_eventually (c x : F) (hc : 𝟙<c) :
    ∃ n₀ : TreeN, ∀ n : TreeN, L n₀ n → x≤amplifier c n := by
  have hpos:𝟘<c+ -𝟙:=CNNA.PaperELag.gap_pos hc
  obtain ⟨r,hr,hrInv⟩:=positive_inverse (c+ -𝟙) hpos
  obtain ⟨n₀,hn₀⟩:=TreeR.archimedean (x*r)
  refine ⟨n₀,fun n hn => ?_⟩
  have hnum : num n₀≤num n := (TreeR.natR_le_iff _ _).1 hn
  have h:=TreeR.mul_lt_mul_of_pos_left hpos (TreeR.lt_of_lt_of_le hn₀ hnum)
  rw [mul_left_comm (c+ -𝟙) x,hrInv,mul_one,mul_comm (c+ -𝟙) (num n)] at h
  have z:=TreeR.add_le_add_right (num n*(c+ -𝟙)) (TreeR.le_of_lt TreeR.zero_lt_one)
  rw [zero_add] at z
  have hb := bernoulli hc n
  exact TreeR.le_trans (TreeR.le_of_lt h) (TreeR.le_trans z hb)

theorem actual_hits (j : child) : ∃ B : F, 𝟙<B ∧ ∃ m : TreeN, Hits ActualStart B m := by
  obtain ⟨b,n₀,hb,hn₀,hs⟩:=small_start_exact j
  let B:=𝟙+H
  have hB:𝟙<B:=above c109_half_pos
  have hBpos:=TreeR.lt_trans TreeR.zero_lt_one hB
  have hBt:B<two:=by
    have hh : H<(𝟙:F) := by
      rw [← halfR_agree,← ofQ_one]
      exact ofQ_lt_ofQ ff_ew_half_facts.2.2
    have hh':=TreeR.add_lt_add_right 𝟙 hh
    rwa [add_comm H 𝟙] at hh'
  obtain ⟨r,hr,hrInv⟩:=positive_inverse B hBpos
  let c:=two*r
  have hc:𝟙<c := by
    have hh:=TreeR.mul_lt_mul_of_pos_left hr hBt
    rw [mul_comm r B,hrInv,mul_comm r two] at hh
    exact hh
  have hbc:B*c=two:=by
    unfold c
    rw [mul_left_comm B two,hrInv,mul_one]
  obtain ⟨m,hm⟩:=scale_eventually c (two*num b) hc
  refine ⟨B,hB,s (n₀+m),?_⟩
  intro q hq
  have hq0:=TreeN.lt_of_succ_le hq
  have htq : T o q:=TreeN.lt_of_le_of_lt (TreeN.zero_le _) hq0
  obtain ⟨t,rfl⟩:=TreeN.pos_iff_succ htq
  have hnt : L n₀ t := TreeN.le_trans (TreeN.le_add_right n₀ m) (TreeN.le_of_lt_succ hq0)
  have hmt : L m (s t) := TreeN.le_trans (TreeN.le_add_left m n₀) (TreeN.le_trans (TreeN.le_of_lt_succ hq0) (TreeN.le_of_lt (TreeN.lt_succ_self _)))
  obtain ⟨k,hk,i,e,hi,hsmall⟩:=hs (dyadic t) (TreeN.le_trans hnt
    (TreeN.le_trans (TreeN.le_of_lt (TreeN.lt_succ_self _)) (dyadic_ge t)))
  let v:=excess i e k
  refine ⟨k,hk,v,⟨i,e,hi,rfl⟩,?_⟩
  have hs' := TreeR.mul_lt_mul_of_pos_left twice_pos hsmall
  have eq : two*num (dyadic t)=num (dyadic (s t)) := by
    change _=num (dyadic t+dyadic t)
    rw [TreeR.natR_add,right_distrib,one_mul]
  have eq' : amplifier two (s t)=amplifier B (s t)*amplifier c (s t) := by rw [← hbc,amp_product]
  rw [← mul_assoc,eq,dyadic_amp (s t),eq'] at hs'
  have hh:=TreeR.lt_of_lt_of_le hs' (hm (s t) hmt)
  obtain ⟨r',hr',hrInv'⟩:=positive_inverse (amplifier c (s t)) (amplifier_pos hc _)
  have h:=TreeR.mul_lt_mul_of_pos_left hr' hh
  rw [mul_comm r' (amplifier c (s t)),hrInv'] at h
  change r'*(amplifier B (s t)*amplifier c (s t)*v)<𝟙 at h
  rw [mul_comm r',mul_assoc (amplifier B (s t)*amplifier c (s t)) v r',
    mul_assoc (amplifier B (s t)),mul_left_comm (amplifier c (s t)) v,
    hrInv',mul_one] at h
  exact h

theorem actual_logarithmic_band (j : child) (p : OmegaNode o) (g : FFLateralSite)
    (K G : Quad) (hk : 𝟙<eval K) (hg : 𝟙≤eval G)
    {A : F} (ha : 𝟙<A) {m : TreeN} (sep : Separation ActualStart A m) :
    ∃ b c m₀ : TreeN, T o b ∧ T o c ∧
    ∀ H₀ : TreeN, L (dyadic (b*s m₀)) H₀ →
    ∃ n d : TreeN, T m₀ n ∧ L (dyadic (b*n)) H₀ ∧ T H₀ (dyadic (b*s n)) ∧
      Least (CompleteBy p g ActualStart (eval K) (eval G) H₀) d ∧ T n d ∧ L d (s (c*s n)) := by
  obtain ⟨B,hB,t,ht⟩:=actual_hits j
  have hsep : Separation ActualStart A (m+t) :=
    fun q hq => sep q (TreeN.le_trans (TreeN.le_add_right _ _) hq)
  have hhits : Hits ActualStart B (m+t) :=
    fun q hq => ht q (TreeN.le_trans (TreeN.le_add_left _ _) hq)
  obtain ⟨b,c,hb,hc,hband⟩:=logarithmic_band p g ActualStart (actual_legal j) hk hg ha hB hsep hhits
  refine ⟨b,c,m+t,hb,hc,?_⟩
  intro H₀ hH
  obtain ⟨n,hn,hlo,hhi,_,_,hleast⟩:=hband H₀ hH
  obtain ⟨d,hd⟩:=least_pause j p g K G hk hg H₀
  obtain ⟨h1,h2⟩:=hleast d hd
  exact ⟨n,d,hn,hlo,hhi,hd,h1,h2⟩


private theorem bounds_join {P Q : F → Prop}
    (monoP : ∀ a b, a≤b → P b → P a)
    (monoQ : ∀ a b, a≤b → Q b → Q a)
    (hp : ∃ a : F, 𝟘<a ∧ P a) (hq : ∃ b : F, 𝟘<b ∧ Q b) :
    ∃ d : F, 𝟘<d ∧ P d ∧ Q d := by
  obtain ⟨a,ha,hpa⟩:=hp
  obtain ⟨b,hb,hqb⟩:=hq
  obtain ⟨d,hd,hda,hdb⟩:=smaller ha hb
  exact ⟨d,hd,monoP d a (TreeR.le_of_lt hda) hpa,monoQ d b (TreeR.le_of_lt hdb) hqb⟩

private theorem one_contact (j : child) (i e : Bool) (k : TreeN) :
    ∃ d : F, 𝟘<d ∧ (starts i e k=true → d≤excess i e k) := by
  cases h : starts i e k with
  | false => exact ⟨𝟙,TreeR.zero_lt_one,fun h' => False.elim (Bool.false_ne_true h')⟩
  | true => exact ⟨excess i e k,(excess_pos_iff j i e k).2 h,fun _ => TreeR.le_refl _⟩

private theorem two_contacts (j : child) (i : Bool) (k : TreeN) :
    ∃ d : F, 𝟘<d ∧ ∀ e : Bool, starts i e k=true → d≤excess i e k := by
  obtain ⟨d,hd,hf,ht⟩:=bounds_join
    (fun a b h (p : starts i false k=true → b≤excess i false k) h' => TreeR.le_trans h (p h'))
    (fun a b h (p : starts i true k=true → b≤excess i true k) h' => TreeR.le_trans h (p h'))
    (one_contact j i false k) (one_contact j i true k)
  exact ⟨d,hd,fun e => by cases e; exact hf; exact ht⟩

theorem finite_start_margin (j : child) (n : TreeN) :
    ∃ d : F, 𝟘<d ∧ ∀ k : TreeN, T k n → ∀ v : F, ActualStart k v → d≤v := by
  induction n with
  | nil => exact ⟨𝟙,TreeR.zero_lt_one,fun k hk => False.elim (TreeN.not_lt_zero k hk)⟩
  | cons a n ih =>
    cases a
    obtain ⟨d,hd,hf,ht⟩:=bounds_join
      (fun a b h (p : ∀ e : Bool, starts false e n=true → b≤excess false e n) e h' => TreeR.le_trans h (p e h'))
      (fun a b h (p : ∀ e : Bool, starts true e n=true → b≤excess true e n) e h' => TreeR.le_trans h (p e h'))
      (two_contacts j false n) (two_contacts j true n)
    have hnew : ∀ v : F, ActualStart n v → d≤v := by
      rintro v ⟨i,e,hi,rfl⟩
      cases i
      · exact hf e hi
      · exact ht e hi
    obtain ⟨b,hb,hold⟩:=ih
    obtain ⟨r,hr,hrb,hrd⟩:=smaller hb hd
    refine ⟨r,hr,fun k hk v hv => ?_⟩
    rcases TreeN.le_or_lt n k with h|h
    · have eq := TreeN.le_antisymm (TreeN.le_of_lt_succ hk) h
      subst k
      exact TreeR.le_trans (TreeR.le_of_lt hrd) (hnew v hv)
    · exact TreeR.le_trans (TreeR.le_of_lt hrb) (hold k h v hv)

theorem finite_exceptions (j : child) {A : F} (ha : 𝟙<A) (k₀ m : TreeN)
    (rest : ∀ q, L m q → ∀ k, L k₀ k → T k (dyadic q) →
      ∀ v : F, ActualStart k v → 𝟙≤amplifier A q*v) :
    ∃ m₀ : TreeN, L m m₀ ∧ Separation ActualStart A m₀ := by
  obtain ⟨δ,hδ,hfinite⟩:=finite_start_margin j k₀
  obtain ⟨r,hr,hrInv⟩:=positive_inverse δ hδ
  obtain ⟨n₀,hn₀⟩:=scale_eventually A r ha
  refine ⟨m+n₀,TreeN.le_add_right _ _,?_⟩
  intro q hq k hk v hv
  rcases TreeN.le_or_lt k₀ k with h|h
  · exact rest q (TreeN.le_trans (TreeN.le_add_right _ _) hq) k h hk v hv
  · have h1:=hn₀ q (TreeN.le_trans (TreeN.le_add_left _ _) hq)
    have h2:=TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hδ) h1
    rw [hrInv,mul_comm δ] at h2
    have h3:=TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt (amplifier_pos ha q)) (hfinite k h v hv)
    exact TreeR.le_trans h2 h3

end CNNA.PaperEWaiting.ActualPauseBand
