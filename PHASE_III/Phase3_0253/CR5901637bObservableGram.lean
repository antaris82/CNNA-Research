import Phase3_0252.CRbb48f6c0OrbitRigidity

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent CNNA.PairedRadiation CNNA.EmissionBalance CNNA.PaperFOutletLimit

namespace CNNA.ObservableGram
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "K" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "L" => omegaHaarCompletion_difference
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable (p : N) (c : Ports)
local notation "U" => cl104U p c.g.first c.k

def projected (x y : V p) (j : TreeN) : K :=
    (atOut p c x j).1 * (atOut p c y j).1 + (atOut p c x j).2 * (atOut p c y j).2

def cut (x : V p) (j : TreeN) : V p := L p x (write p c j (atOut p c x j))

theorem at_cut (x : V p) (k : TreeN) : atOut p c (cut p c x k) k = (𝟘,𝟘) := by
    have h := read_write p c k (atOut p c x k)
    apply Prod.ext
    · change B p _ (L p _ _) = 𝟘
      rw [omegaHaarCompletion_pair_difference_right,show B p _ _ = _ from congrArg Prod.fst h]
      exact add_neg_cancel _
    · change B p _ (L p _ _) = 𝟘
      rw [omegaHaarCompletion_pair_difference_right,show B p _ _ = _ from congrArg Prod.snd h]
      exact add_neg_cancel _

theorem elsewhere (x : V p) (k i : TreeN) (hi : i ≠ k) :
    atOut p c (cut p c x k) i = atOut p c x i := by
    have h := read_other p c hi (atOut p c x k)
    apply Prod.ext
    · change B p _ (L p _ _) = _
      rw [omegaHaarCompletion_pair_difference_right,show B p _ _ = 𝟘 from congrArg Prod.fst h,
          neg_zero,add_zero]
      rfl
    · change B p _ (L p _ _) = _
      rw [omegaHaarCompletion_pair_difference_right,show B p _ _ = 𝟘 from congrArg Prod.snd h,
          neg_zero,add_zero]
      rfl

theorem cut_pair (x y : V p) (k : TreeN) :
    projected p c x y k + B p (cut p c x k) y = B p x y := by
    rw [cut,omegaHaarCompletion_pair_difference_left,read_pair,projected,add_comm,add_assoc,
        neg_add_cancel,add_zero]

theorem cut_ledger (x : V p) (k : TreeN) :
    slot p c x k + B p (cut p c x k) (cut p c x k) = B p x x := by
    have ht : B p (cut p c x k) (cut p c x k) = B p (cut p c x k) x := by
        change B p (cut p c x k) (L p _ _) = _
        rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_comm p _ (write p c _ _),
            read_pair,at_cut]
        dsimp only
        rw [mul_zero,mul_zero,add_zero,neg_zero,add_zero]
    rw [ht]
    exact cut_pair p c x x k

theorem later (i k : TreeN) : i + s k ≠ k := by
    exact Ne.symm (TreeN.ne_of_lt (TreeN.lt_of_lt_of_le (TreeN.lt_succ_self k)
        (TreeN.le_add_left (s k) i)))

theorem unroll (n k : TreeN) (u : TreeN → K) :
    window (s n) (fun i => u (i+k)) = u k + window n (fun i => u (i+s k)) := by
    change u (o+k) + window n (fun i => u (s i+k)) = _
    rw [TreeN.zero_add]
    have he : (fun i => u (s i+k)) = (fun i => u (i+s k)) := by
        funext i
        rw [TreeN.succ_add,TreeN.add_succ]
    rw [he]

theorem remainder (x : V p) (k n : TreeN) :
    ∃ z, window n (fun i => slot p c x (i+k)) + B p z z = B p x x ∧
        ∀ y, window n (fun i => projected p c x y (i+k)) + B p z y = B p x y := by
    induction n generalizing x k with
    | nil => exact ⟨x,zero_add _,fun _ => zero_add _⟩
    | cons h n ih =>
        cases h
        obtain ⟨z,hz,hzy⟩ := ih (cut p c x k) (s k)
        have hx (i : TreeN) := elsewhere p c x k _ (later i k)
        refine ⟨z,?_,?_⟩
        · change window (s n) _ + _ = _
          have he : (fun i => slot p c (cut p c x k) (i+s k)) =
                  (fun i => slot p c x (i+s k)) := by
              funext i
              rw [slot,hx]
              rfl
          rw [unroll,← he,add_assoc,hz,cut_ledger]
        · intro y
          change window (s n) _ + _ = _
          have he : (fun i => projected p c (cut p c x k) y (i+s k)) =
                  (fun i => projected p c x y (i+s k)) := by
              funext i
              rw [projected,hx]
              rfl
          rw [unroll,← he,add_assoc,hzy,cut_pair]

theorem initial_segment (x : V p) (n : TreeN) :
    ∃ z, window n (slot p c x) + B p z z = B p x x ∧
        ∀ y, window n (projected p c x y) + B p z y = B p x y := by
    obtain ⟨z,hz,hzy⟩ := remainder p c x o n
    simp only [TreeN.add_zero] at hz hzy
    exact ⟨z,hz,hzy⟩

theorem finite_error (x y : V p) (n : TreeN) (e : K) (he : 𝟘 ≤ e)
    (hy : B p y y = 𝟙) (hx : window n (slot p c x) + e*e = B p x x) :
    window n (projected p c x y) ≤ B p x y + e ∧
    B p x y ≤ window n (projected p c x y) + e := by
    obtain ⟨z,hz,hzy⟩ := initial_segment p c x n
    have hh := RetentionFeedback.ledger p y z hy
    have hb := TreeR.add_le_add_left (B p y z*B p y z)
        (omegaHaarCompletion_pair_nonneg p (RetentionFeedback.rem p y z))
    rw [add_zero,hh,add_left_cancel (hz.trans hx.symm),omegaHaarCompletion_pair_comm p y z] at hb
    obtain ⟨hl,hr⟩ := r67C_abs_le_of_sq_le _ e he hb
    have hl' := TreeR.add_le_add_left (window n (projected p c x y)) hl
    have hr' := TreeR.add_le_add_left (B p x y) hr
    rw [hzy] at hl'
    rw [← hzy,add_assoc,add_neg_cancel,add_zero,hzy] at hr'
    exact ⟨hr',hl'⟩

variable (b : TreeN)
local notation "a" => cl104A b
local notation "D" => cl104Pow (a*a)

def Budget (x : TreeN → V p) : Prop :=
    ∀ n, window n (slot p c (x n)) + D n * D n = 𝟙

structure Complete (x : TreeN → V p) : Prop where
    unit : ∀ n, B p (x n) (x n) = 𝟙
    shift : ∀ i j, B p (x (s i)) (x (s j)) = B p (x i) (x j)
    budget : ∀ n, window n (slot p c (x n)) + D n * D n = 𝟙

theorem full_budget (d : TreeN → Bool) : Budget p c b (orbit p c b d U) := by
    intro n
    have h := snapshot p c b d U (bank_clean p c) (bank_empty p c) n
    dsimp only at h
    rw [power_stock p c b d U (bank_clean p c) (bank_empty p c),stock,cl104_gUU,mul_one,mul_one] at h
    exact h

theorem from_outputs (x : TreeN → V p) (d : TreeN → Bool)
    (he : ∀ i j, atOut p c (x i) j = atOut p c (orbit p c b d U i) j) : Budget p c b x := by
    intro n
    have hh : slot p c (x n) = slot p c (orbit p c b d U n) := by
        funext j
        rw [slot,he]
        rfl
    rw [hh]
    exact full_budget p c b d n

theorem by_isometry (x : TreeN → V p) (f : V p → V p)
    (hf : ∀ u v, B p (f u) (f v) = B p u v)
    (hu : B p (x o) (x o) = 𝟙) (hs : ∀ i, x (s i) = f (x i))
    (hb : Budget p c b x) : Complete p c b x := by
    have h (i j : TreeN) : B p (x (s i)) (x (s j)) = B p (x i) (x j) := by
        rw [hs,hs,hf]
    refine ⟨?_,h,hb⟩
    intro n
    induction n with
    | nil => exact hu
    | cons k n ih =>
        cases k
        exact (h n n).trans ih

def measured (x : TreeN → V p) (i j n : TreeN) : K :=
    window (n+i) (projected p c (x (n+i)) (x (n+j)))

theorem shifted (x : TreeN → V p) (hx : Complete p c b x) (i j n : TreeN) :
    B p (x (n+i)) (x (n+j)) = B p (x i) (x j) := by
    induction n with
    | nil =>
        change B p (x (o+i)) (x (o+j)) = _
        rw [TreeN.zero_add,TreeN.zero_add]
    | cons k n ih =>
        cases k
        change B p (x (s n+i)) (x (s n+j)) = _
        rw [TreeN.succ_add,TreeN.succ_add,hx.shift,ih]

theorem precision (x : TreeN → V p) (hx : Complete p c b x) (i j n : TreeN) :
    measured p c x i j n ≤ B p (x i) (x j) + D (n+i) ∧
    B p (x i) (x j) ≤ measured p c x i j n + D (n+i) := by
    have hh := finite_error p c (x (n+i)) (x (n+j)) (n+i) _
        (TreeR.le_of_lt (power_pos b (n+i))) (hx.unit _) ((hx.budget _).trans (hx.unit _).symm)
    rw [shifted p c b x hx] at hh
    exact hh

theorem reconstruct (x : TreeN → V p) (hx : Complete p c b x) (i j : TreeN) :
    ConvergesTo (measured p c x i j) (B p (x i) (x j)) := by
    intro k
    obtain ⟨l,hl⟩ := fixed_tail_limit b k
    refine ⟨l,?_⟩
    intro n hn
    have he := (hl (n+i) (TreeN.le_trans hn (TreeN.le_add_right n i))).1
    rw [zero_add] at he
    obtain ⟨h₁,h₂⟩ := precision p c b x hx i j n
    exact ⟨TreeR.le_trans h₁ (TreeR.add_le_add_left _ he),
        TreeR.le_trans h₂ (TreeR.add_le_add_left _ he)⟩


theorem unique (p : N) (c : Ports) (p' : N) (c' : Ports) (b : TreeN)
    (x : TreeN → V p) (y : TreeN → V p') (hx : Complete p c b x)
    (hy : Complete p' c' b y)
    (he : ∀ i j, atOut p c (x i) j = atOut p' c' (y i) j) (i j : TreeN) :
    B p (x i) (x j) = B p' (y i) (y j) := by
    have eq : measured p c x i j = measured p' c' y i j := by
        funext n
        apply congrArg (window (n+i))
        funext k
        simp only [projected,he]
    have h := reconstruct p c b x hx i j
    rw [eq] at h
    exact TreeR.limit_unique h (reconstruct p' c' b y hy i j)

end CNNA.ObservableGram
