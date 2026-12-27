import Phase3_0271.H12Latency
import Phase3_0271.RegrowthLatency

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEWindow CNNA.DotActiveDetector CNNA.PaperERegeneration CNNA.PaperECompletion

namespace CNNA.PaperEWaiting.Schedule

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "L" => TreeN.PathLE
local notation "T" => TreeN.PathLT
local notation "N" => OmegaNode o
local notation "D" => (𝟙+𝟙:F)

def dyadic : TreeN → TreeN
  | [] => TreeN.one
  | _::n => dyadic n + dyadic n

theorem dyadic_strict (n : TreeN) : T (dyadic n) (dyadic (s n)) := by
    have pos (j : TreeN) : T o (dyadic j) := by
        induction j with
        | nil => exact TreeN.zero_lt_succ _
        | cons i j ih => exact TreeN.add_pos_left (dyadic j) ih
    exact TreeN.lt_add_of_pos (pos n)

private theorem next_band {b : TreeN} (hb : T o b) (n : TreeN) :
    T (dyadic (b*n)) (dyadic (b*s n)) := by
    rw [TreeN.mul_succ,TreeN.add_comm]
    have mono (z j : TreeN) : L (dyadic z) (dyadic (z+j)) := by
        induction j with
        | nil =>
            change L _ (dyadic (z+o))
            rw [TreeN.add_zero]
            exact TreeN.le_refl _
        | cons u j ih =>
            cases u
            change L _ (dyadic (z+s j))
            rw [TreeN.add_succ]
            exact TreeN.le_trans ih (TreeN.le_of_lt (dyadic_strict _))
    obtain ⟨k,e⟩ := TreeN.pos_iff_succ hb
    rw [e,TreeN.add_succ]
    exact TreeN.lt_of_le_of_lt (mono _ k) (dyadic_strict _)

theorem bracket {b : TreeN} (hb : T o b) (m H : TreeN)
    (hH : L (dyadic (b*m)) H) :
    ∃ n : TreeN, L m n ∧ L (dyadic (b*n)) H ∧ T H (dyadic (b*s n)) := by
    obtain ⟨d,rfl⟩ := TreeN.exists_of_le hH
    clear hH
    induction d with
    | nil =>
        change ∃ n : TreeN, L m n ∧ L (dyadic (b*n)) (dyadic (b*m)+o) ∧
            T (dyadic (b*m)+o) (dyadic (b*s n))
        rw [TreeN.add_zero]
        exact ⟨m,TreeN.le_refl _,TreeN.le_refl _,next_band hb m⟩
    | cons i d ih =>
        cases i
        obtain ⟨n,hn,lo,hi⟩ := ih
        let now := dyadic (b*m)+d
        change ∃ j : TreeN, L m j ∧ L (dyadic (b*j)) (dyadic (b*m)+s d) ∧
            T (dyadic (b*m)+s d) (dyadic (b*s j))
        rw [TreeN.add_succ]
        rcases TreeN.le_or_lt (dyadic (b*s n)) (s now) with h|h
        · exact ⟨s n,TreeN.le_trans hn (TreeN.le_of_lt (TreeN.lt_succ_self _)),h,
              TreeN.lt_of_le_of_lt (TreeN.succ_le_of_lt hi) (next_band hb (s n))⟩
        · exact ⟨n,hn,TreeN.le_trans lo (TreeN.le_of_lt (TreeN.lt_succ_self _)),h⟩

private theorem scale_above {r : F} (hr : 𝟙 < r) (x : F) :
    ∃ a : TreeN, T o a ∧ x ≤ amplifier r a := by
    have hp : (𝟘:F) < r + -𝟙 := by
        have h := TreeR.add_lt_add_right (-𝟙) hr
        rwa [add_neg_cancel] at h
    obtain ⟨di,hi⟩ := TreeR.exists_inv_of_apart (Or.inr hp : RApart _ 𝟘)
    obtain ⟨n,hn⟩ := TreeR.archimedean (di*x)
    have h := TreeR.mul_lt_mul_of_pos_left hp hn
    rw [← mul_assoc,hi,one_mul,mul_comm (r + -𝟙)] at h
    have hu := TreeR.add_le_add_right (natR n*(r + -𝟙)) (TreeR.le_of_lt TreeR.zero_lt_one)
    rw [zero_add] at hu
    have h₀ := TreeR.le_trans (TreeR.le_of_lt h) (TreeR.le_trans hu (bernoulli hr n))
    have h₁ := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt (amplifier_pos hr n))
        (TreeR.le_of_lt hr)
    rw [mul_one,mul_comm] at h₁
    exact ⟨s n,TreeN.zero_lt_succ _,TreeR.le_trans h₀ h₁⟩

private theorem amp_add (r : F) (m n : TreeN) :
    amplifier r (m+n) = amplifier r m * amplifier r n := by
    induction m with
    | nil =>
        change amplifier r n = 𝟙 * amplifier r n
        exact (one_mul _).symm
    | cons i m ih =>
        change r * amplifier r (m+n) = (r * amplifier r m) * amplifier r n
        rw [ih,mul_assoc]

private theorem mul_right {a b c : F} (hc : 𝟘 ≤ c) (hab : a ≤ b) : a*c ≤ b*c := by
    rw [mul_comm a,mul_comm b]
    exact TreeR.mul_le_mul_of_nonneg_left hc hab

private theorem compare_scale {r A : F} (hr : 𝟙 < r) (ha : 𝟙 < A)
    {t : TreeN} (hs : A ≤ amplifier r t) (n : TreeN) :
    amplifier A n ≤ amplifier r (t*n) := by
    induction n with
    | nil =>
        rw [show ([]:TreeN) = o from rfl,TreeN.mul_zero]
        exact TreeR.le_refl _
    | cons i n ih =>
        cases i
        change A * amplifier A n ≤ amplifier r (t*s n)
        rw [TreeN.mul_succ,amp_add]
        exact TreeR.le_trans (mul_right (TreeR.le_of_lt (amplifier_pos ha n)) hs)
            (TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt (amplifier_pos hr t)) ih)

private theorem above_factor {κ : F} (hk : 𝟙 < κ) : 𝟙 < factor κ := by
    have hh := TreeR.add_lt_add_right 𝟙 (TreeR.mul_pos twice_pos
        (TreeR.lt_trans TreeR.zero_lt_one hk))
    rw [zero_add,add_comm] at hh
    exact hh

private theorem budget {B κ G : F} (hb : 𝟙 < B) (hk : 𝟙 < κ) (hg : 𝟙 ≤ G)
    {b : TreeN} (hc : factor κ * (D * G) ≤ amplifier B b) (n : TreeN) (hn : T o n) :
    bound κ n * G ≤ amplifier B (b*n) := by
    have h₀ : (𝟙:F) ≤ D := by
        have h := TreeR.add_le_add_left (𝟙:F) (TreeR.le_of_lt TreeR.zero_lt_one)
        rwa [add_zero] at h
    have h₁ := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt twice_pos) hg
    rw [mul_one] at h₁
    have h₂ := TreeR.mul_le_mul_of_nonneg_left
        (TreeR.le_of_lt (TreeR.lt_trans TreeR.zero_lt_one (above_factor hk)))
        (TreeR.le_trans h₀ h₁)
    rw [mul_one] at h₂
    have h₃ := TreeR.le_trans h₂ hc
    obtain ⟨m,rfl⟩ := TreeN.pos_iff_succ hn
    clear hn
    induction m with
    | nil =>
        change (factor κ * D) * G ≤ amplifier B (b*TreeN.one)
        rw [TreeN.mul_one,mul_assoc]
        exact hc
    | cons i m ih =>
        cases i
        change (factor κ * bound κ (s m)) * G ≤ amplifier B (b*s (s m))
        rw [mul_assoc,TreeN.mul_succ b (s m),amp_add]
        exact TreeR.le_trans (TreeR.mul_le_mul_of_nonneg_left
            (TreeR.le_of_lt (TreeR.lt_trans TreeR.zero_lt_one (above_factor hk))) ih)
            (mul_right (TreeR.le_of_lt (amplifier_pos hb _)) h₃)

variable (p : N) (g : FFLateralSite)

private theorem fresh_ge {G v : F} (hg : 𝟙 ≤ G) (hv : 𝟘 < v) (hu : v ≤ 𝟙) :
    v ≤ lamp p g (start_cell p g (G*v)) := by
    have hd := mul_right (TreeR.le_of_lt hv) hg
    rw [one_mul] at hd
    have ht : v ≤ response (G*v) := by
        apply TreeR.le_of_not_lt
        intro h
        have e : response (G*v) = G*v := by
            apply r84C_clampR_fixed 𝟙 TOField.zero_le_one _ (TreeR.le_trans (TreeR.le_of_lt hv) hd)
            apply TreeR.le_of_not_lt
            intro h'
            rw [response_one (TreeR.le_of_lt h')] at h
            exact TreeR.not_lt_of_le hu h
        rw [e] at h
        exact TreeR.not_lt_of_le hd h
    rw [start_cell,lamp_fresh,one_mul]
    exact TreeR.le_trans ht (response_le_yield _)

def Separation (start : TreeN → F → Prop) (A : F) (m : TreeN) : Prop :=
    ∀ q : TreeN, L m q → ∀ k : TreeN, T k (dyadic q) →
        ∀ v : F, start k v → 𝟙 ≤ amplifier A q * v

def Hits (start : TreeN → F → Prop) (B : F) (m : TreeN) : Prop :=
    ∀ q : TreeN, L m q → ∃ k : TreeN, T k (dyadic q) ∧
        ∃ v : F, start k v ∧ amplifier B q * v < 𝟙

def CompleteBy (start : TreeN → F → Prop) (κ G : F) (H d : TreeN) : Prop :=
    ∀ k : TreeN, T k H → ∀ v : F, start k v →
        Stored p g (orbit p g κ (start_cell p g (G*v)) d) ∧
        lamp p g (orbit p g κ (start_cell p g (G*v)) d) = 𝟙

def StillPartial (start : TreeN → F → Prop) (κ G : F) (H d : TreeN) : Prop :=
    ∃ k : TreeN, T k H ∧ ∃ v : F, start k v ∧
        lamp p g (orbit p g κ (start_cell p g (G*v)) d) < 𝟙

private theorem scale_index {b : TreeN} (hb : T o b) (n : TreeN) : L n (b*n) := by
    have h := TreeN.mul_le_mul_left n (TreeN.succ_le_of_lt hb)
    change L (n * TreeN.one) (n*b) at h
    rwa [TreeN.mul_one,TreeN.mul_comm] at h

theorem logarithmic_schedule (start : TreeN → F → Prop)
    (legal : ∀ k v, start k v → 𝟘 < v ∧ v ≤ 𝟙)
    {κ G A B : F} (hk : 𝟙 < κ) (hg : 𝟙 ≤ G) (ha : 𝟙 < A) (hb : 𝟙 < B)
    {m : TreeN} (sep : Separation start A m) (hits : Hits start B m) :
    ∃ b c : TreeN, T o b ∧ T o c ∧
        ∀ H : TreeN, L (dyadic (b*s m)) H →
        ∃ n : TreeN, T m n ∧ L (dyadic (b*n)) H ∧ T H (dyadic (b*s n)) ∧
            StillPartial p g start κ G H n ∧ CompleteBy p g start κ G H (s (c*s n)) := by
    obtain ⟨a,pa,ar⟩ := scale_above hk A
    obtain ⟨b,pb,br⟩ := scale_above hb (factor κ * (D*G))
    refine ⟨b,a*b,pb,TreeN.mul_pos pa pb,?_⟩
    intro H hH
    obtain ⟨n,hn,lo,hi⟩ := bracket pb (s m) H hH
    have pn := TreeN.lt_of_succ_le hn
    have qlo := TreeN.le_trans (TreeN.le_of_lt pn) (scale_index pb n)
    have qhi := TreeN.le_trans (TreeN.le_of_lt (TreeN.lt_trans pn (TreeN.lt_succ_self _)))
        (scale_index pb (s n))
    refine ⟨n,pn,lo,hi,?_,?_⟩
    · obtain ⟨k,hl,v,hs,hv⟩ := hits (b*n) qlo
      refine ⟨k,TreeN.lt_of_lt_of_le hl lo,v,hs,?_⟩
      have pv := TreeR.le_of_lt (legal k v hs).1
      have hG := TreeR.le_trans (TreeR.le_of_lt TreeR.zero_lt_one) hg
      have hκ := TreeR.le_of_lt (TreeR.lt_trans TreeR.zero_lt_one hk)
      have hh := budget hb hk hg br n (TreeN.lt_of_le_of_lt (TreeN.zero_le m) pn)
      have ht := mul_right pv hh
      rw [mul_assoc] at ht
      exact TreeR.lt_of_le_of_lt
          (fresh_upper p g hκ (prod_nonneg hG pv) n) (TreeR.lt_of_le_of_lt ht hv)
    · intro k hl v hs
      obtain ⟨pv,uv⟩ := legal k v hs
      have hm := sep (b*s n) qhi k (TreeN.lt_trans hl hi) v hs
      have hd := compare_scale hk ha ar (b*s n)
      rw [TreeN.mul_assoc]
      apply completed p g hk (live_contact p g _ _ (ready_live p g))
      exact TreeR.le_trans (TreeR.le_trans hm (mul_right (TreeR.le_of_lt pv) hd))
          (TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt (amplifier_pos hk _))
              (fresh_ge p g hg pv uv))

end CNNA.PaperEWaiting.Schedule
