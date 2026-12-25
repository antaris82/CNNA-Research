import D3ConjugateFloor

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeBinary CNNA.PaperETemporal CNNA.PaperECompletion
open CNNA.PaperERegeneration CNNA.PaperEWindow CNNA.DotActiveDetector
open CNNA.PaperEWaiting CNNA.PaperEWaiting.Schedule CNNA.PaperEWaiting.FinitePause
open CNNA.PaperEWaiting.IntegerGrid CNNA.PaperEWaiting.ConjugateFloor
open CNNA.PaperEWaiting.TransverseStability CNNA.PaperELag

namespace CNNA.PaperEWaiting.LinearPause

local notation "Q" => QStar
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "L" => TreeN.PathLE
local notation "T" => TreeN.PathLT
local notation "num" => (TreeR.natR : TreeN → F)
local notation "child" => Child (r248Arity o)
local notation "N" => OmegaNode o
local notation "two" => (𝟙+𝟙:F)
local notation "cap" => ((two+two)+𝟙:F)
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

private theorem amp_add (K : F) (a b : TreeN) :
    amplifier K (a+b)=amplifier K a*amplifier K b := by
  induction a with
  | nil => exact (one_mul _).symm
  | cons x a ih =>
    cases x
    change K*amplifier K (a+b)=(K*amplifier K a)*amplifier K b
    rw [ih,mul_assoc]

private theorem amp_one_le {K : F} (hk : 𝟙<K) (n : TreeN) : 𝟙≤amplifier K n := by
  have h:=bernoulli hk n
  have hp := prod_nonneg (num_nonneg n) (TreeR.le_of_lt (CNNA.PaperELag.gap_pos hk))
  have t:=TreeR.add_le_add_left (𝟙:F) hp
  rw [add_zero] at t
  exact TreeR.le_trans t h

private theorem amp_mono {K : F} (hk : 𝟙<K) {a b : TreeN} (h : L a b) :
    amplifier K a≤amplifier K b := by
  obtain ⟨d,rfl⟩:=TreeN.exists_of_le h
  rw [amp_add]
  have t:=TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt (amplifier_pos hk a))
    (amp_one_le hk d)
  rwa [mul_one] at t

private theorem mul_le {a b c d : F} (ha : 𝟘≤a) (hc : 𝟘≤c)
    (hab : a≤b) (hcd : c≤d) : a*c≤b*d := by
  have h:=TreeR.mul_le_mul_of_nonneg_left hc hab
  rw [mul_comm c a,mul_comm c b] at h
  exact TreeR.le_trans h (TreeR.mul_le_mul_of_nonneg_left (TreeR.le_trans ha hab) hcd)

private theorem amp_compare {K A : F} (_hk : 𝟙<K) (ha : 𝟙<A) {c : TreeN}
    (h : A≤amplifier K c) (n : TreeN) : amplifier A n≤amplifier K (c*n) := by
  induction n with
  | nil =>
    change (𝟙:F)≤amplifier K (c*o)
    rw [TreeN.mul_zero]
    exact TreeR.le_refl _
  | cons a n ih =>
    cases a
    change A*amplifier A n≤amplifier K (c*s n)
    rw [TreeN.mul_succ,amp_add]
    exact mul_le (TreeR.le_of_lt (TreeR.lt_trans TreeR.zero_lt_one ha))
      (TreeR.le_of_lt (amplifier_pos ha n)) h ih

private theorem cap_pos : 𝟘<cap := by
  have h:=TreeR.lt_trans twice_pos (above (x:=two) twice_pos)
  exact TreeR.lt_trans h (above TreeR.zero_lt_one)

theorem linear_common_pause (j : child) (p : N) (g : FFLateralSite)
    {K G : F} (hk : 𝟙<K) (hg : 𝟙≤G) :
    ∃ c : TreeN, T o c ∧ ∀ n : TreeN,
      CompleteBy p g ActualStart K G n (s (c+(c*s (n+n)+c*s (n+n)))) := by
  obtain ⟨D,hD,hfloor⟩:=actual_exponential_floor j
  have hD' : 𝟙<num D := by
    rw [← ofQ_one,← natCast_one]
    exact ofQ_lt_ofQ (natCast_lt hD)
  have hDp:=TreeR.lt_trans TreeR.zero_lt_one hD'
  obtain ⟨t,ht⟩:=TreeR.archimedean (cap+num D)
  obtain ⟨c,hc⟩:=deadline hk t
  let c':=s c
  have ht0 : 𝟘<num t := TreeR.lt_trans
    (TreeR.lt_trans cap_pos (above hDp)) ht
  have h1 : num t≤two*(num t+num t) := by
    have h : num t≤num t+num t := TreeR.le_of_lt (above ht0)
    have hh := TreeR.add_le_add_right (num t+num t) (TreeR.le_of_lt
      (TreeR.lt_trans ht0 (above ht0)))
    rw [zero_add] at hh
    exact TreeR.le_trans h (by rw [right_distrib,one_mul]; exact hh)
  have hcap : cap≤amplifier K c' := TreeR.le_trans
    (TreeR.le_of_lt (TreeR.lt_trans (above hDp) ht))
    (TreeR.le_trans h1 (TreeR.le_trans (TreeR.le_of_lt hc)
      (amp_mono hk (TreeN.le_of_lt (TreeN.lt_succ_self _)))))
  have hDcap : num D≤amplifier K c' := by
    have x : num D<cap+num D := by rw [add_comm]; exact above cap_pos
    exact TreeR.le_trans (TreeR.le_of_lt (TreeR.lt_trans x ht))
      (TreeR.le_trans h1 (TreeR.le_trans (TreeR.le_of_lt hc)
        (amp_mono hk (TreeN.le_of_lt (TreeN.lt_succ_self _)))))
  refine ⟨c',TreeN.zero_lt_succ _,?_⟩
  intro n k hk' v hv
  obtain ⟨hvpos,hvle⟩:=actual_legal j k v hv
  have hn : L (s (k+k)) (s (n+n)) := by
    have hkn:=TreeN.le_of_lt hk'
    exact TreeN.PathLE.succ_le _ _ (TreeN.le_trans (TreeN.add_le_add_right k hkn) (TreeN.add_le_add_left n hkn))
  have z:=hfloor k v hv
  rw [denomPow_eval] at z
  let q:=s (n+n)
  have hp : amplifier (num D) (s (k+k))≤amplifier K (c'*q) :=
    TreeR.le_trans (amp_mono hD' hn) (amp_compare hk hD' hDcap q)
  have hpp:=mul_le (TreeR.le_of_lt (amplifier_pos hD' _))
    (TreeR.le_of_lt (amplifier_pos hD' _)) hp hp
  have hpp' := mul_le (TreeR.le_of_lt cap_pos)
    (prod_nonneg (TreeR.le_of_lt (amplifier_pos hD' _)) (TreeR.le_of_lt (amplifier_pos hD' _))) hcap hpp
  have hfinal : cap*(amplifier (num D) (s (k+k))*amplifier (num D) (s (k+k)))≤
      amplifier K (c'+(c'*q+c'*q)) := by
    rw [amp_add,amp_add]
    exact hpp'
  have hbudget := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hvpos) hfinal
  rw [mul_comm v] at hbudget
  rw [mul_comm v (amplifier K _)] at hbudget
  have hG:=TreeR.le_trans (TreeR.le_of_lt TreeR.zero_lt_one) hg
  have hy:= yield_covers hG (TreeR.le_of_lt TreeR.zero_lt_one)
    (show 𝟙≤G*𝟙 by rwa [mul_one]) hvle
  have hvlamp : v≤lamp p g (start_cell p g (G*v)) := by
    rw [start_cell,lamp_fresh,one_mul]
    rw [mul_one] at hy
    exact hy
  have hlast:=TreeR.mul_le_mul_of_nonneg_left
    (TreeR.le_of_lt (amplifier_pos hk (c'+(c'*q+c'*q)))) hvlamp
  apply completed p g hk (live_contact p g _ _ (ready_live p g))
  exact TreeR.le_trans z (TreeR.le_trans hbudget hlast)

theorem linear_least_pause (j : child) (p : N) (g : FFLateralSite) (K G : Quad)
    (hk : 𝟙<eval K) (hg : 𝟙≤eval G) :
    ∃ c : TreeN, T o c ∧ ∀ n d : TreeN,
      Least (CompleteBy p g ActualStart (eval K) (eval G) n) d →
      L d (s (c+(c*s (n+n)+c*s (n+n)))) := by
  obtain ⟨c,hc,h⟩:=linear_common_pause j p g hk hg
  exact ⟨c,hc,fun n d hd => hd.2 _ (h n)⟩


def DyadicUpper (p : N) (g : FFLateralSite) (K G : F) : Prop :=
    ∃ a b m : TreeN, ∀ q : TreeN, L m q →
      CompleteBy p g ActualStart K G (dyadic q) (a*q+b)

private theorem power_iterate (K : F) (a q : TreeN) :
    amplifier K (a*q)=amplifier (amplifier K a) q := by
  induction q with
  | nil =>
    change amplifier K (a*o)=𝟙
    rw [TreeN.mul_zero]
    rfl
  | cons i q ih =>
    cases i
    change amplifier K (a*s q)=amplifier K a*amplifier (amplifier K a) q
    rw [TreeN.mul_succ,amp_add,ih,mul_comm]

theorem upper_of_separation (j : child) (p : N) (g : FFLateralSite)
    {K G A : F} (hk : 𝟙<K) (hg : 𝟙≤G) (ha : 𝟙<A)
    {m : TreeN} (hs : Separation ActualStart A m) :
    DyadicUpper p g K G := by
  obtain ⟨t,ht⟩:=TreeR.archimedean A
  obtain ⟨c,hc⟩:=deadline hk t
  have htpos:=TreeR.lt_trans (TreeR.lt_trans TreeR.zero_lt_one ha) ht
  have h1 : num t≤two*(num t+num t) := by
    have h : num t≤num t+num t := TreeR.le_of_lt (above htpos)
    have hh := TreeR.add_le_add_right (num t+num t) (TreeR.le_of_lt
      (TreeR.lt_trans htpos (above htpos)))
    rw [zero_add] at hh
    exact TreeR.le_trans h (by rw [right_distrib,one_mul]; exact hh)
  have hc' : A≤amplifier K c := TreeR.le_trans (TreeR.le_of_lt ht)
    (TreeR.le_trans h1 (TreeR.le_of_lt hc))
  refine ⟨c,u,m,?_⟩
  intro q hq k hk' v hv
  obtain ⟨hvpos,hvle⟩:=actual_legal j k v hv
  have hsep:=hs q hq k hk' v hv
  have hcmp:=amp_compare hk ha hc' q
  have hbudget:=TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hvpos) hcmp
  rw [mul_comm v, mul_comm v] at hbudget
  have hG:=TreeR.le_trans (TreeR.le_of_lt TreeR.zero_lt_one) hg
  have hy:=yield_covers hG (TreeR.le_of_lt TreeR.zero_lt_one)
    (show 𝟙≤G*𝟙 by rwa [mul_one]) hvle
  have hvlamp : v≤lamp p g (start_cell p g (G*v)) := by
    rw [start_cell,lamp_fresh,one_mul]
    rw [mul_one] at hy
    exact hy
  have hlast:=TreeR.mul_le_mul_of_nonneg_left
    (TreeR.le_of_lt (amplifier_pos hk (c*q))) hvlamp
  rw [TreeN.add_one]
  apply completed p g hk (live_contact p g _ _ (ready_live p g))
  exact TreeR.le_trans hsep (TreeR.le_trans hbudget hlast)

theorem separation_of_upper (j : child) (p : N) (g : FFLateralSite)
    {K G : F} (hk : 𝟙<K) (hg : 𝟙≤G) (h : DyadicUpper p g K G) :
    ∃ A : F, 𝟙<A ∧ ∃ m : TreeN, Separation ActualStart A m := by
  obtain ⟨a,b,m,h⟩:=h
  let R:=factor K
  have hR : 𝟙<R := factor_gt hk
  let B₀:=two*G*amplifier R b
  let B:=𝟙+B₀
  have hB₀ : 𝟘<B₀:=TreeR.mul_pos (TreeR.mul_pos twice_pos
    (TreeR.lt_of_lt_of_le TreeR.zero_lt_one hg)) (amplifier_pos hR b)
  have hB:𝟙<B:=above hB₀
  have hb_le:B₀≤B:=by
    have t:=TreeR.add_le_add_right B₀ (TreeR.le_of_lt TreeR.zero_lt_one)
    rwa [zero_add] at t
  let A:=amplifier R a*B
  have hA : 𝟙<A := by
    have t:=TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt (TreeR.lt_trans TreeR.zero_lt_one hB)) (amp_one_le hR a)
    rw [mul_one,mul_comm B] at t
    exact TreeR.lt_of_lt_of_le hB t
  refine ⟨A,hA,s m,?_⟩
  intro q hq k hk' v hv
  have hqm:=TreeN.le_trans (TreeN.le_of_lt (TreeN.lt_succ_self _)) hq
  have hq1:=TreeN.succ_le_of_lt (TreeN.lt_of_le_of_lt (TreeN.zero_le _) (TreeN.lt_of_succ_le hq))
  obtain ⟨hp,hu⟩:=actual_legal j k v hv
  have hdone:=(h q hqm k hk' v hv).2
  have hf : 𝟙≤bound K (a*q+b)*(G*v) := by
    apply TreeR.le_of_not_lt
    intro hbad
    have ht:=(window p g hk hg (TreeR.le_of_lt hp) hu _).1 hbad
    rw [hdone] at ht
    exact TreeR.lt_irrefl _ ht
  have hBq : B₀≤amplifier B q :=
    TreeR.le_trans hb_le (by
      have hh:=amp_mono hB hq1
      change B*𝟙≤amplifier B q at hh
      rwa [mul_one] at hh)
  have he : bound K (a*q+b)*G=(amplifier (amplifier R a) q)*B₀ := by
    rw [bound_eq,show factor K=R from rfl,amp_add,power_iterate]
    unfold B₀
    let X:=LocalStar.PolyId.PE.var o
    let Y:=LocalStar.PolyId.PE.var (s o)
    let Z:=LocalStar.PolyId.PE.var (s (s o))
    let W:=LocalStar.PolyId.PE.var (s (s (s o)))
    exact LocalStar.PolyId.polyCheck_sound (LocalStar.PolyId.lookup [two,G,amplifier R b,amplifier (amplifier R a) q])
      (show LocalStar.PolyId.polyCheck ((X*(W*Z))*Y) (W*(X*Y*Z))=true from by decide +kernel)
  have hpow : 𝟘≤amplifier (amplifier R a) q := by
    rw [← power_iterate]
    exact TreeR.le_of_lt (amplifier_pos hR _)
  have hcmp:=TreeR.mul_le_mul_of_nonneg_left hpow hBq
  rw [← he,← CNNA.PaperEWaiting.ActualPauseBand.amp_product] at hcmp
  change bound K (a*q+b)*G≤amplifier A q at hcmp
  have hmul:=TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hp) hcmp
  rw [mul_comm v, mul_comm v (amplifier A q),mul_assoc] at hmul
  exact TreeR.le_trans hf hmul

theorem upper_iff_separation (j : child) (p : N) (g : FFLateralSite)
    {K G : F} (hk : 𝟙<K) (hg : 𝟙≤G) :
    DyadicUpper p g K G ↔ ∃ A : F, 𝟙<A ∧ ∃ m : TreeN, Separation ActualStart A m := by
  refine ⟨separation_of_upper j p g hk hg,?_⟩
  rintro ⟨A,hA,m,hs⟩
  exact upper_of_separation j p g hk hg hA hs


def PolynomialFloor : Prop :=
    ∃ c : TreeN, ∃ B : F, 𝟘<B ∧ ∀ n k : TreeN, T k n → ∀ v : F,
      ActualStart k v → 𝟙≤B*amplifier (num (s n)) c*v

private theorem amp_nonneg {a : F} (ha : 𝟘≤a) (n : TreeN) : 𝟘≤amplifier a n := by
  induction n with
  | nil => exact TreeR.le_of_lt TreeR.zero_lt_one
  | cons i n ih =>
    cases i
    exact prod_nonneg ha ih

private theorem amp_base_mono {a b : F} (ha : 𝟘≤a) (hab : a≤b) (n : TreeN) :
    amplifier a n≤amplifier b n := by
  induction n with
  | nil => exact TreeR.le_refl _
  | cons i n ih =>
    cases i
    exact mul_le ha (amp_nonneg ha _) hab ih

private theorem amp_ge_one {a : F} (ha : 𝟙≤a) (n : TreeN) : 𝟙≤amplifier a n := by
  induction n with
  | nil => exact TreeR.le_refl _
  | cons i n ih =>
    cases i
    have h:=mul_le (TreeR.le_of_lt TreeR.zero_lt_one) (TreeR.le_of_lt TreeR.zero_lt_one) ha ih
    rwa [one_mul] at h

private theorem nat_next (n : TreeN) : num (s n)=num n+𝟙 := by
  rw [← TreeN.add_one,TreeR.natR_add,TreeR.natR_one]

private theorem scale_above_nat (x : F) (hx : 𝟘<x) : ∃ c : TreeN, T o c ∧ x≤amplifier two c := by
  obtain ⟨n,hn⟩:=TreeR.archimedean x
  have htwo : (𝟙:F)<two := above TreeR.zero_lt_one
  have hnpos:=TreeR.lt_trans hx hn
  obtain ⟨c,hc⟩:=deadline htwo n
  have h1 : num n≤two*(num n+num n) := by
    have h : num n≤num n+num n := TreeR.le_of_lt (above hnpos)
    have hh := TreeR.add_le_add_right (num n+num n) (TreeR.le_of_lt
      (TreeR.lt_trans hnpos (above hnpos)))
    rw [zero_add] at hh
    exact TreeR.le_trans h (by rw [right_distrib,one_mul]; exact hh)
  exact ⟨s c,TreeN.zero_lt_succ _,TreeR.le_trans (TreeR.le_of_lt hn)
    (TreeR.le_trans h1 (TreeR.le_trans (TreeR.le_of_lt hc)
      (amp_mono htwo (TreeN.le_of_lt (TreeN.lt_succ_self _)))))⟩

theorem polynomial_of_separation (j : child) {A : F} (ha : 𝟙<A) {m : TreeN}
    (hs : Separation ActualStart A m) : PolynomialFloor := by
  have htwo : (𝟙:F)<two := above TreeR.zero_lt_one
  obtain ⟨c,hc,hca⟩:=scale_above_nat A (TreeR.lt_trans TreeR.zero_lt_one ha)
  obtain ⟨δ,hδ,hfinite⟩:=CNNA.PaperEWaiting.ActualPauseBand.finite_start_margin j (dyadic m)
  obtain ⟨r,hr,hrInv⟩:=positive_inverse δ hδ
  let B:=amplifier two c+r
  have hp:=amplifier_pos htwo c
  have hB : 𝟘<B := TreeR.lt_trans hp (above hr)
  have hB1 : amplifier two c≤B := TreeR.le_of_lt (above hr)
  have hB2 : r≤B := by
    have h:=above (x:=r) hp
    rw [add_comm r] at h
    exact TreeR.le_of_lt h
  refine ⟨c,B,hB,?_⟩
  intro n k hk v hv
  obtain ⟨hvp,hvu⟩:=actual_legal j k v hv
  have hn1 : 𝟙≤num (s n) := by
    rw [← TreeR.natR_one]
    exact (TreeR.natR_le_iff _ _).1 (TreeN.succ_le_of_lt (TreeN.zero_lt_succ _))
  have hnp:=TreeR.le_trans (TreeR.le_of_lt TreeR.zero_lt_one) hn1
  have hpow:=amp_ge_one hn1 c
  rcases TreeN.le_or_lt (dyadic m) n with hn|hn
  · have hn' : L (dyadic (u*m)) n := by rwa [TreeN.one_mul]
    obtain ⟨q,hq,hqlo,hqhi⟩:=bracket (TreeN.zero_lt_succ _) m n hn'
    change L (dyadic (u*q)) n at hqlo
    change T n (dyadic (u*s q)) at hqhi
    rw [TreeN.one_mul] at hqlo hqhi
    have hsep:=hs (s q) (TreeN.le_trans hq (TreeN.le_of_lt (TreeN.lt_succ_self _))) k
      (TreeN.lt_trans hk hqhi) v hv
    have hcmp:=amp_base_mono (TreeR.le_of_lt (TreeR.lt_trans TreeR.zero_lt_one ha)) hca (s q)
    rw [← power_iterate,TreeN.mul_comm, power_iterate,← CNNA.PaperEWaiting.ActualPauseBand.dyadic_amp] at hcmp
    have hnum : num (dyadic q)≤num (s n) := (TreeR.natR_le_iff _ _).1
      (TreeN.le_trans hqlo (TreeN.le_of_lt (TreeN.lt_succ_self _)))
    have hdy : num (dyadic (s q))≤two*num (s n) := by
      change num (dyadic q+dyadic q)≤two*num (s n)
      rw [TreeR.natR_add,right_distrib,one_mul]
      exact TreeR.add_le_add hnum hnum
    have hpow' := amp_base_mono (num_nonneg (dyadic (s q))) hdy c
    rw [CNNA.PaperEWaiting.ActualPauseBand.amp_product] at hpow'
    have hcmp' := TreeR.le_trans hcmp hpow'
    have hcmp'' := TreeR.mul_le_mul_of_nonneg_left (amp_nonneg hnp c) hB1
    rw [mul_comm (amplifier (num (s n)) c)] at hcmp''
    have hmul := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hvp)
      (TreeR.le_trans hcmp' hcmp'')
    rw [mul_comm v,mul_comm v] at hmul
    rw [mul_comm (amplifier (num (s n)) c) B] at hmul
    exact TreeR.le_trans hsep hmul
  · have hδv:=hfinite k (TreeN.lt_trans hk hn) v hv
    have hd:=TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hr) hδv
    rw [mul_comm r δ,hrInv] at hd
    have hBpow : r≤B*amplifier (num (s n)) c := by
      have hh:=TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hB) hpow
      rw [mul_one] at hh
      exact TreeR.le_trans hB2 hh
    have hmul:=TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hvp) hBpow
    rw [mul_comm v,mul_comm v] at hmul
    exact TreeR.le_trans hd hmul

theorem separation_of_polynomial (j : child) (h : PolynomialFloor) :
    ∃ A : F, 𝟙<A ∧ ∃ m : TreeN, Separation ActualStart A m := by
  obtain ⟨c,B,hB,h⟩:=h
  have htwo : (𝟙:F)<two := above TreeR.zero_lt_one
  let C:=amplifier two c
  let B' := 𝟙+B*C
  have hC : 𝟙≤C := amp_one_le htwo c
  have hCp:=amplifier_pos htwo c
  have hB' : 𝟙<B' := above (TreeR.mul_pos hB hCp)
  have hA : 𝟙<C*B' := by
    have z:=TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt (TreeR.lt_trans TreeR.zero_lt_one hB')) hC
    rw [mul_one,mul_comm B'] at z
    exact TreeR.lt_of_lt_of_le hB' z
  refine ⟨C*B',hA,u,?_⟩
  intro q hq k hk v hv
  have hpoly:=h (dyadic q) k hk v hv
  have hqn : 𝟙≤num (dyadic q) := by
    rw [CNNA.PaperEWaiting.ActualPauseBand.dyadic_amp]
    exact amp_one_le htwo q
  have hbase : num (s (dyadic q))≤two*num (dyadic q) := by
    rw [nat_next,right_distrib,one_mul]
    exact TreeR.add_le_add_left _ hqn
  have hcmp:=amp_base_mono (num_nonneg _) hbase c
  rw [CNNA.PaperEWaiting.ActualPauseBand.amp_product,
    CNNA.PaperEWaiting.ActualPauseBand.dyadic_amp,← power_iterate,TreeN.mul_comm,power_iterate] at hcmp
  have hcmp' := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hB) hcmp
  rw [← mul_assoc] at hcmp'
  change B*amplifier (num (s (dyadic q))) c≤(B*C)*amplifier C q at hcmp'
  have hBq : B*C≤amplifier B' q := by
    have hh:=amp_mono hB' hq
    change B'*𝟙≤amplifier B' q at hh
    rw [mul_one] at hh
    have h0:=TreeR.add_le_add_right (B*C) (TreeR.le_of_lt TreeR.zero_lt_one)
    rw [zero_add] at h0
    exact TreeR.le_trans h0 hh
  have hn0 : 𝟘≤amplifier C q := amp_nonneg (TreeR.le_of_lt hCp) q
  have hcmp'' := TreeR.mul_le_mul_of_nonneg_left hn0 hBq
  rw [mul_comm (amplifier C q),← CNNA.PaperEWaiting.ActualPauseBand.amp_product] at hcmp''
  have hmult := TreeR.mul_le_mul_of_nonneg_left
    (TreeR.le_of_lt (actual_legal j k v hv).1) (TreeR.le_trans hcmp' hcmp'')
  rw [mul_comm v,mul_comm v] at hmult
  exact TreeR.le_trans hpoly hmult

theorem polynomial_iff_separation (j : child) :
    PolynomialFloor ↔ ∃ A : F, 𝟙<A ∧ ∃ m : TreeN, Separation ActualStart A m := by
  refine ⟨separation_of_polynomial j,?_⟩
  rintro ⟨A,ha,m,hs⟩
  exact polynomial_of_separation j ha hs

theorem upper_iff_polynomial_floor (j : child) (p : N) (g : FFLateralSite)
    {K G : F} (hk : 𝟙<K) (hg : 𝟙≤G) :
    DyadicUpper p g K G ↔ PolynomialFloor :=
  (upper_iff_separation j p g hk hg).trans (polynomial_iff_separation j).symm

end CNNA.PaperEWaiting.LinearPause
