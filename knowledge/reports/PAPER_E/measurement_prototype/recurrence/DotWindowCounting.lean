import OffsetWitness

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperEActivation CNNA.PaperEBarrier CNNA.DotActiveDetector
namespace CNNA.DotWindowCounting

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "P" => CNNA.PaperEActivation.price
local notation "num" => (TreeR.natR : TreeN → F)
local notation "LE" => TreeN.PathLE
local notation "LT" => TreeN.PathLT

theorem marked_ledger {p : N} {g : FFLateralSite} {K : F} {y : TreeN → F}
    {t m : TreeN} {b : F} (h : Marking p g K y t m b) :
    P*num m + P*b + backlog p g P K y t = y t := by
  rw [backlog,split_mass h,← left_distrib,add_left_comm,add_neg_cancel,add_zero]

theorem marking_unique {p : N} {g : FFLateralSite} {K : F} {y : TreeN → F}
    {t m m' : TreeN} {b b' : F} (h : Marking p g K y t m b)
    (h' : Marking p g K y t m' b') : m = m' ∧ b = b' := by
  induction h generalizing m' b' with
  | start =>
    cases h'
    exact ⟨rfl,rfl⟩
  | complete h he ih =>
    cases h' with
    | complete h₂ _ =>
      obtain ⟨e,f⟩ := ih h₂
      rw [e,f]
      exact ⟨rfl,rfl⟩
    | short _ hs =>
      rw [he] at hs
      exact False.elim (TreeR.lt_irrefl _ hs)
  | short h hs ih =>
    cases h' with
    | complete _ he =>
      rw [he] at hs
      exact False.elim (TreeR.lt_irrefl _ hs)
    | short h₂ _ =>
      obtain ⟨e,f⟩ := ih h₂
      rw [e,f]
      exact ⟨rfl,rfl⟩

theorem marking_mono {p : N} {g : FFLateralSite} {K : F} {y : TreeN → F}
    {t t' m m' : TreeN} {b b' : F}
    (h : Marking p g K y t m b) (h' : Marking p g K y t' m' b')
    (hl : LE t t') : LE m m' ∧ b ≤ b' := by
  induction h' generalizing t m b with
  | start =>
    have he := TreeN.le_antisymm hl (TreeN.zero_le _)
    subst t
    obtain ⟨e,f⟩ := marking_unique h (.start : Marking p g K y o o 𝟘)
    rw [e,f]
    exact ⟨TreeN.le_refl _,TreeR.le_refl _⟩
  | @complete t' m' b' h' he ih =>
    rcases TreeN.eq_or_lt_of_le hl with hq|hq
    · subst t
      obtain ⟨e,f⟩ := marking_unique h (.complete h' he)
      rw [e,f]
      exact ⟨TreeN.le_refl _,TreeR.le_refl _⟩
    · obtain ⟨a,c⟩ := ih h (TreeN.le_of_lt_succ hq)
      exact ⟨TreeN.le_trans a (TreeN.le_add _ _),c⟩
  | @short t' m' b' h' he ih =>
    rcases TreeN.eq_or_lt_of_le hl with hq|hq
    · subst t
      obtain ⟨e,f⟩ := marking_unique h (.short h' he)
      rw [e,f]
      exact ⟨TreeN.le_refl _,TreeR.le_refl _⟩
    · obtain ⟨a,c⟩ := ih h (TreeN.le_of_lt_succ hq)
      have hp : 𝟘 ≤ lamp p g (output p g P K y t') := omegaHaarCompletion_energy_nonneg p _
      have hd := TreeR.add_le_add_left b' hp
      rw [add_zero] at hd
      exact ⟨a,TreeR.le_trans c hd⟩

theorem path_num_mono {a b : TreeN} (h : LE a b) : num a ≤ num b := by
  obtain ⟨k,hk⟩ := TreeN.exists_of_le h
  rw [hk,TreeR.natR_add]
  have h := TreeR.add_le_add_left (num a) (TreeR.ofQ_le_ofQ (TOField.natCast_nonneg (K := QStar) k))
  rw [ofQ_zero,add_zero] at h
  exact h

theorem path_window (C : TreeN → TreeN) (n : TreeN) :
    (∃ j, LT j n ∧ C (s j) = C j) ∨
    LE (C o + n) (C n) ∨
    (∃ j, LT j n ∧ LT (C (s j)) (C j)) := by
  induction n with
  | nil => exact .inr (.inl (by rw [show ([] : TreeN) = o from rfl,TreeN.add_zero]; exact TreeN.le_refl _))
  | cons c n ih =>
    cases c
    change (∃ j, LT j (s n) ∧ C (s j) = C j) ∨
      LE (C o + s n) (C (s n)) ∨
      (∃ j, LT j (s n) ∧ LT (C (s j)) (C j))
    rcases ih with ⟨j,hj,h⟩|h|⟨j,hj,h⟩
    · exact .inl ⟨j,TreeN.lt_of_lt_of_le hj (TreeN.le_succ n),h⟩
    · rcases TreeN.lt_or_eq_or_gt (C n) (C (s n)) with hlt|heq|hgt
      · refine .inr (.inl ?_)
        rw [TreeN.add_succ]
        exact TreeN.le_trans (TreeN.PathLE.succ_le _ _ h) (TreeN.succ_le_of_lt hlt)
      · exact .inl ⟨n,TreeN.lt_succ_self n,heq.symm⟩
      · exact .inr (.inr ⟨n,TreeN.lt_succ_self n,hgt⟩)
    · exact .inr (.inr ⟨j,TreeN.lt_of_lt_of_le hj (TreeN.le_succ n),h⟩)

theorem empty_of_short_count (C : TreeN → TreeN) (n : TreeN)
    (mono : ∀ j, LE (C j) (C (s j))) (h : ¬ LE (C o + n) (C n)) :
    ∃ j, LT j n ∧ C (s j) = C j := by
  rcases path_window C n with he|hl|⟨j,_,hj⟩
  · exact he
  · exact False.elim (h hl)
  · exact False.elim (TreeN.not_lt_of_le (mono j) hj)

theorem endpoint_count
    (c₀ c₁ n : TreeN) (b₀ b₁ r₀ r₁ y₀ y₁ : F)
    (start : P*num c₀ + b₀ + r₀ = y₀)
    (finish : P*num c₁ + b₁ + r₁ = y₁)
    (input : y₁ = y₀ + P*num n)
    (excess : b₀ + r₀ < b₁ + r₁) :
    ¬ LE (c₀+n) c₁ := by
  intro h
  have hc := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt price_pos) (path_num_mono h)
  rw [TreeR.natR_add,left_distrib] at hc
  have he := TreeR.lt_of_le_of_lt (TreeR.add_le_add_right (b₀+r₀) hc)
    (by
      have t := TreeR.add_lt_add_right (P*num c₁) excess
      rw [add_comm (b₀+r₀),add_comm (b₁+r₁)] at t
      exact t)
  have hx : (P*num c₀ + P*num n) + (b₀+r₀) = (P*num c₀+b₀+r₀)+P*num n := by
    rw [add_assoc,add_comm (P*num n) (b₀+r₀),← add_assoc,← add_assoc]
  rw [hx,start,← input,← add_assoc,finish] at he
  exact TreeR.lt_irrefl _ he

theorem joined_ledger (c d : TreeN) (b e r t y z : F)
    (h₁ : P*num c + P*b + r = y) (h₂ : P*num d + P*e + t = z) :
    P*num (c+d) + P*(b+e) + (r+t) = y+z := by
  rw [TreeR.natR_add,left_distrib,left_distrib,← h₁,← h₂]
  let a := PE.var o
  let b' := PE.var (s o)
  let c' := PE.var (s (s o))
  let d' := PE.var (s (s (s o)))
  let e' := PE.var (s (s (s (s o))))
  let f' := PE.var (s (s (s (s (s o)))))
  exact polyCheck_sound (lookup [P*num c,P*num d,P*b,P*e,r,t]) (show polyCheck
    ((a+b')+(c'+d')+(e'+f')) ((a+c'+e')+(b'+d'+f')) = true from by decide +kernel)

theorem excess_from_mass (b₀ b₁ r₀ r₁ : F)
    (hr₀ : r₀ ≤ P+P) (hr₁ : 𝟘 < r₁) (hb : b₀+(P+P) ≤ b₁) :
    b₀+r₀ < b₁+r₁ := by
  have h := TreeR.le_trans (TreeR.add_le_add_left b₀ hr₀) hb
  have ht := TreeR.add_lt_add_right b₁ hr₁
  rw [zero_add,add_comm r₁] at ht
  exact TreeR.lt_of_le_of_lt h ht

theorem actual_empty_window {p : N} {g : FFLateralSite} {K : F} {y z : TreeN → F}
    {t₀ t₁ u₀ u₁ a₀ a₁ d₀ d₁ : TreeN} {b₀ b₁ e₀ e₁ : F}
    (h₀ : Marking p g K y t₀ a₀ b₀) (h₁ : Marking p g K y t₁ a₁ b₁)
    (j₀ : Marking p g K z u₀ d₀ e₀) (j₁ : Marking p g K z u₁ d₁ e₁)
    (C : TreeN → TreeN) (n : TreeN)
    (first : C o = a₀+d₀) (last : C n = a₁+d₁)
    (mono : ∀ j, LE (C j) (C (s j)))
    (dose : y t₁ + z u₁ = y t₀ + z u₀ + P*num n)
    (growth : P*(b₀+e₀)+(P+P) ≤ P*(b₁+e₁))
    (start : backlog p g P K y t₀ + backlog p g P K z u₀ ≤ P+P)
    (finish : 𝟘 < backlog p g P K y t₁ + backlog p g P K z u₁) :
    ∃ j, LT j n ∧ C (s j) = C j := by
  have lo := joined_ledger a₀ d₀ b₀ e₀ _ _ _ _ (marked_ledger h₀) (marked_ledger j₀)
  have hi := joined_ledger a₁ d₁ b₁ e₁ _ _ _ _ (marked_ledger h₁) (marked_ledger j₁)
  have hh := endpoint_count (a₀+d₀) (a₁+d₁) n _ _ _ _ _ _ lo hi dose
    (excess_from_mass _ _ _ _ start finish growth)
  apply empty_of_short_count C n mono
  rw [first,last]
  exact hh

theorem actual_empty_on_marked_path {p : N} {g : FFLateralSite} {K : F} {y z : TreeN → F}
    (t vtime a d : TreeN → TreeN) (b e : TreeN → F) (n : TreeN)
    (h : ∀ j, Marking p g K y (t j) (a j) (b j))
    (v : ∀ j, Marking p g K z (vtime j) (d j) (e j))
    (ht : ∀ j, LE (t j) (t (s j))) (hu : ∀ j, LE (vtime j) (vtime (s j)))
    (dose : y (t n) + z (vtime n) = y (t o) + z (vtime o) + P*num n)
    (growth : P*(b o+e o)+(P+P) ≤ P*(b n+e n))
    (start : backlog p g P K y (t o) + backlog p g P K z (vtime o) ≤ P+P)
    (finish : 𝟘 < backlog p g P K y (t n) + backlog p g P K z (vtime n)) :
    ∃ j, LT j n ∧ a (s j) = a j ∧ d (s j) = d j := by
  let C := fun j => a j+d j
  have ha (j : TreeN) := (marking_mono (h j) (h (s j)) (ht j)).1
  have hd (j : TreeN) := (marking_mono (v j) (v (s j)) (hu j)).1
  have hm (j : TreeN) : LE (C j) (C (s j)) :=
    TreeN.le_trans (TreeN.add_le_add_right (d j) (ha j)) (TreeN.add_le_add_left (a (s j)) (hd j))
  obtain ⟨j,hj,hc⟩ := actual_empty_window (h o) (h n) (v o) (v n) C n rfl rfl hm dose growth start finish
  change a (s j)+d (s j) = a j+d j at hc
  refine ⟨j,hj,?_,?_⟩
  · apply TreeN.le_antisymm ?_ (ha j)
    apply TreeN.le_of_not_lt
    intro hlt
    have hh := TreeN.lt_of_lt_of_le (TreeN.add_lt_add_right (d j) hlt)
      (TreeN.add_le_add_left (a (s j)) (hd j))
    rw [hc] at hh
    exact TreeN.lt_irrefl _ hh
  · apply TreeN.le_antisymm ?_ (hd j)
    apply TreeN.le_of_not_lt
    intro hlt
    have hh := TreeN.lt_of_le_of_lt (TreeN.add_le_add_right (d j) (ha j))
      (TreeN.add_lt_add_left (a (s j)) hlt)
    rw [hc] at hh
    exact TreeN.lt_irrefl _ hh

theorem offset_window {p : N} {g : FFLateralSite} {K : F} {y : TreeN → F}
    {t₀ t₁ t₂ m₀ m₁ m₂ l : TreeN} {b₀ b₁ b₂ v : F}
    (h₀ : Marking p g K y t₀ m₀ b₀) (h₁ : Marking p g K y t₁ m₁ b₁)
    (h₂ : Marking p g K y t₂ m₂ b₂)
    (ht₀ : LE t₀ t₁) (ht₁ : LE t₁ t₂) (hk : 𝟘 ≤ K)
    (lo : Above 𝟙 K (backlog p g P K y t₁)) (hi : backlog p g P K y t₁ ≤ P)
    (he : y t₁ = P*b₀ + num l*P + v) (hv : K*v+K*v < 𝟙) :
    P*b₀+v ≤ P*b₂ := by
  have hm := (marking_mono h₀ h₁ ht₀).2
  have hm' := (marking_mono h₁ h₂ ht₁).2
  have h := TreeR.le_of_not_lt (changed_offset hk (split_mass h₁) lo hi he hv hm)
  exact TreeR.le_trans h (TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt price_pos) hm')

theorem repeated_growth (b : TreeN → F) (δ : F)
    (h : ∀ j, b j+δ ≤ b (s j)) (n : TreeN) :
    b o+num n*δ ≤ b n := by
  induction n with
  | nil =>
    change b o+𝟘*δ ≤ b o
    rw [zero_mul,add_zero]
    exact TreeR.le_refl _
  | cons c n ih =>
    cases c
    change b o+num (s n)*δ ≤ b (s n)
    have he : num (s n) = num n+𝟙 := by
      have q : n + TreeN.one = s n := by
        change n+s o = s n
        rw [TreeN.add_succ,TreeN.add_zero]
      rw [← q,TreeR.natR_add,TreeR.natR_one]
    rw [he,right_distrib,one_mul,← add_assoc]
    exact TreeR.le_trans (TreeR.add_le_add_right δ ih) (h n)

end CNNA.DotWindowCounting
