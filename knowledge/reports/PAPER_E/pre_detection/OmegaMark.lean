import Phase3_0198.GenesisDRPRecordLogic
import Phase3_0154.SharedRecordFiniteHistory

open CSR CRing TField TreeR
namespace LocalStar.Rootless.OmegaMark

local notation "F" => TreeR QStar

structure Summation where
  has : (Nat → F) → F → Prop
  unique : ∀ {u x y}, has u x → has u y → x = y
  scale : ∀ {u x} (c : F), has u x → has (fun k => c * u k) (c * x)
  split : ∀ {u x y}, has u x → has (fun k => u (k + 1)) y → x = u 0 + y

def Gram (S : Summation) (a f : Nat → F) : Prop :=
  ∀ m n, S.has (fun k => a (m+k) * a (n+k)) (f (m+n))

def pow (c : F) : Nat → F
  | 0 => 𝟙
  | k+1 => c * pow c k

variable {S : Summation} {a f : Nat → F}

theorem split (g : Gram S a f) (m n : Nat) :
    f (m+n) = a m * a n + f (m+n+2) := by
  apply S.split (g m n)
  have h := g (m+1) (n+1)
  have e : m+1+(n+1) = m+n+2 := by omega
  rw [e] at h
  have ep : ∀ i j : Nat, i+1+j = i+(j+1) := by intros; omega
  simp only [ep m, ep n] at h
  exact h

theorem antidiagonal (g : Gram S a f) (m n i j : Nat) (he : m+n=i+j) :
    a m * a n = a i * a j := by
  have h := split g m n
  rw [he, split g i j] at h
  exact CRing.add_right_cancel h.symm

theorem head_apart (g : Gram S a f) (ha : ∃ i, RApart (a i) 𝟘) :
    RApart (a 0) 𝟘 := by
  obtain ⟨i, hi⟩ := ha
  have h := apart_mul hi hi
  rw [antidiagonal g i i 0 (i+i) (by omega)] at h
  exact apart_of_apart_mul_left h

theorem ratio (g : Gram S a f) (ha : ∃ i, RApart (a i) 𝟘) :
    ∃ c : F, ∀ n : Nat, a (n+1) = c * a n := by
  have hp := head_apart g ha
  obtain ⟨w, hw⟩ := exists_inv_of_apart hp
  refine ⟨w * a 1, fun n => ?_⟩
  apply mul_left_cancel_of_apart hp
  rw [← mul_assoc, ← mul_assoc, hw, one_mul]
  exact antidiagonal g 0 (n+1) 1 n (by omega)

theorem gram_step (g : Gram S a f) (c : F) (hr : ∀ n : Nat, a (n+1) = c * a n)
    (n : Nat) : f (n+1) = c * f n := by
  have h := S.scale c (g n 0)
  have e : (fun k : Nat => c * (a (n+k) * a (0+k))) =
      (fun k => a (n+1+k) * a (0+k)) := by
    funext k
    rw [show n+1+k = n+k+1 by omega, hr, mul_assoc]
  rw [e] at h
  exact S.unique (g (n+1) 0) h

theorem classify (g : Gram S a f) (ha : ∃ i, RApart (a i) 𝟘) (hf : f 0 = 𝟙) :
    ∃ c : F, (∀ n, f n = pow c n) ∧ (∀ n, a n = pow c n * a 0) ∧
        𝟙 = a 0 * a 0 + c * c := by
  obtain ⟨c, hc⟩ := ratio g ha
  have hk : ∀ n, f n = pow c n := by
    intro n
    induction n with
    | zero => exact hf
    | succ k ih => rw [gram_step g c hc k, ih, pow]
  refine ⟨c, hk, ?_, ?_⟩
  · intro n
    induction n with
    | zero => rw [pow, one_mul]
    | succ k ih => rw [hc k, ih, pow, mul_assoc]
  · have h := split g 0 0
    change f 0 = a 0 * a 0 + f 2 at h
    rw [hf, hk 2, pow, pow, pow, mul_one] at h
    exact h

def partialGram (a : Nat → F) (m n : Nat) : Nat → F
  | 0 => 𝟘
  | k+1 => partialGram a m n k + a (m+k) * a (n+k)

theorem exact_remainder (g : Gram S a f) (m n k : Nat) :
    f (m+n) = partialGram a m n k + f (m+n+2*k) := by
  induction k with
  | zero => rw [partialGram, zero_add, Nat.mul_zero, Nat.add_zero]
  | succ k ih =>
    rw [partialGram, add_assoc, show m+n+2*(k+1) = m+k+(n+k)+2 by omega,
      ← split g (m+k) (n+k), show m+k+(n+k) = m+n+2*k by omega]
    exact ih


def foldHead (u : Nat → F) : TreeN → F
  | [] => 𝟘
  | _::n => u 0 + foldHead (fun k => u (k+1)) n

theorem foldHead_scale (c : F) (u : Nat → F) (n : TreeN) :
    foldHead (fun k => c * u k) n = c * foldHead u n := by
  induction n generalizing u with
  | nil => rw [foldHead, foldHead, mul_zero]
  | cons i n ih =>
    rw [foldHead, foldHead, left_distrib]
    exact congrArg (fun z => c * u 0 + z) (ih (fun k => u (k+1)))

def hasTotal (u : Nat → F) (x : F) : Prop :=
  ∀ c : F, TreeR.ConvergesTo (fun n => c * foldHead u n) (c * x)

theorem plain {u : Nat → F} {x : F} (h : hasTotal u x) :
    TreeR.ConvergesTo (foldHead u) x := by
  have ht := h 𝟙
  simp only [one_mul] at ht
  exact ht

theorem total_scale {u : Nat → F} {x : F} (c : F) (h : hasTotal u x) :
    hasTotal (fun k => c * u k) (c * x) := by
  intro b
  simp only [foldHead_scale, ← mul_assoc]
  exact h (b*c)

theorem total_split {u : Nat → F} {x y : F} (h : hasTotal u x)
    (ht : hasTotal (fun k => u (k+1)) y) : x = u 0 + y := by
  have h₁ : TreeR.ConvergesTo (fun n => foldHead u (TreeN.succ n)) x := by
    intro k
    obtain ⟨N, hN⟩ := plain h k
    exact ⟨N, fun n hn => hN _ (TreeN.le_trans hn (TreeN.le_succ n))⟩
  apply TreeR.limit_unique h₁
  intro k
  obtain ⟨N, hN⟩ := plain ht k
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hl, hr⟩ := hN n hn
  have he : foldHead u (TreeN.succ n) = u 0 + foldHead (fun k => u (k+1)) n := rfl
  dsimp only
  rw [he]
  rw [add_assoc, add_assoc]
  exact ⟨TreeR.add_le_add_left (u 0) hl, TreeR.add_le_add_left (u 0) hr⟩

def realTotal : Summation where
  has := hasTotal
  unique h k := TreeR.limit_unique (plain h) (plain k)
  scale := total_scale
  split := total_split

theorem remove_offset {x y : F} (h : y < x + y) : (𝟘 : F) < x := by
  have hh := TreeR.add_lt_add_right (-y) h
  rw [add_assoc, add_neg_cancel, add_zero] at hh
  exact hh

theorem finite_witness (u : Nat → F) (n : TreeN)
    (h : (𝟘 : F) < foldHead (fun k => u k * u k) n) :
    ∃ i, RApart (u i) 𝟘 := by
  induction n generalizing u with
  | nil => exact False.elim (TreeR.lt_irrefl _ h)
  | cons i n ih =>
    rw [foldHead] at h
    cases TreeR.lt_cotrans (foldHead (fun k => u (k+1) * u (k+1)) n) h with
    | inl hpos =>
      obtain ⟨j, hj⟩ := ih (fun k => u (k+1)) hpos
      exact ⟨j+1, hj⟩
    | inr hpos =>
      have hp : (𝟘 : F) < u 0 * u 0 := remove_offset hpos
      exact ⟨0, apart_of_apart_mul_left (y := u 0) (Or.inr hp)⟩

theorem unit_witness (u : Nat → F)
    (hu : hasTotal (fun k => u k * u k) 𝟙) : ∃ i, RApart (u i) 𝟘 := by
  obtain ⟨n, hn⟩ := plain hu (TreeN.succ TreeN.zero)
  have he := TreeR.ofQ_eps_succ_lt (K := QStar) TreeN.zero
  rw [TOField.eps_zero, TreeR.ofQ_one] at he
  exact finite_witness u n (remove_offset
    (TreeR.lt_of_lt_of_le he (hn n (TreeN.le_refl n)).2))

theorem classify_real (u k : Nat → F)
    (hg : ∀ i j, hasTotal (fun n => u (i+n) * u (j+n)) (k (i+j)))
    (hk : k 0 = 𝟙) :
    ∃ c : F, (∀ n, k n = pow c n) ∧ (∀ n, u n = pow c n * u 0) ∧
        𝟙 = u 0 * u 0 + c * c :=
  by
    have hu := hg 0 0
    simp only [Nat.zero_add, hk] at hu
    exact classify (S := realTotal) hg (unit_witness _ hu) hk

theorem neighbor_law (u k : Nat → F)
    (hg : ∀ i j, hasTotal (fun n => u (i+n) * u (j+n)) (k (i+j)))
    (hk : k 0 = 𝟙) :
    (∀ n, k n = pow (k 1) n) ∧ (∀ n, u n = pow (k 1) n * u 0) ∧
    RApart (u 0) 𝟘 ∧ 𝟙 = u 0 * u 0 + k 1 * k 1 ∧
    (∀ m n h, pow (k 1) (m+n) =
      partialGram u m n h + pow (k 1) (m+n+2*h)) := by
  obtain ⟨c, hc, hu, he⟩ := classify_real u k hg hk
  have hc1 := hc 1
  rw [pow, pow, mul_one] at hc1
  subst c
  have hv := hg 0 0
  simp only [Nat.zero_add, hk] at hv
  refine ⟨hc, hu, head_apart (S := realTotal) hg (unit_witness _ hv), he, ?_⟩
  intro m n h
  have hr := exact_remainder (S := realTotal) hg m n h
  rw [hc (m+n), hc (m+n+2*h)] at hr
  exact hr

local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
variable {p : OmegaNode TreeN.zero}

theorem balanced_ports (x y : H p) (h : B p x y = 𝟘) :
    E p (A p x y) = E p x + E p y ∧ E p (D p x y) = E p x + E p y := by
  have h' : B p y x = 𝟘 := (omegaHaarCompletion_pair_comm p y x).trans h
  simp only [← omegaHaarCompletion_pair_self, omegaHaarCompletion_pair_add_left,
    omegaHaarCompletion_pair_add_right, omegaHaarCompletion_pair_difference_left,
    omegaHaarCompletion_pair_difference_right, h, h', neg_zero, zero_add,
    add_zero, neg_neg, and_self]

theorem dual_mark (z : TreeZ) (b : Bool) (m n : TreeN) (hne : m ≠ n) :
    let q := (OmegaNode.spine z : OmegaNode TreeN.zero)
    let x := ffAutoDualPrecursor z b m
    let y := ffAutoDualPrecursor z b n
    E q (A q x y) = 𝟙 + 𝟙 ∧ E q (D q x y) = 𝟙 + 𝟙 := by
  have hx : (b,m) ≠ (b,n) := fun h => hne (congrArg Prod.snd h)
  have hn := ff_aut_dual_precursor_gram z b b m n
  rw [ite_eq_right hx] at hn
  have ht := balanced_ports _ _ hn
  simp only [← omegaHaarCompletion_pair_self, ff_aut_dual_precursor_gram, ite_true] at ht
  rw [omegaHaarCompletion_pair_self, omegaHaarCompletion_pair_self] at ht
  exact ht

local notation "P" => omegaHaarCompletion_reminimize
local notation "Z" => omegaHaarCompletion_zero

theorem residual_overlap (x y : H p) (l r : OmegaHaarAnchorIndex)
    (hl : P p l y = Z p) (hr : P p r x = Z p)
    (hd : P p r (P p l x) = Z p) :
    B p (D p x (P p l x)) (D p y (P p r y)) = B p x y := by
  have ha : B p (P p l x) y = 𝟘 := by
    rw [omegaHaarCompletion_reminimize_selfAdjoint, hl, omegaHaarCompletion_pair_zero_right]
  have hb : B p x (P p r y) = 𝟘 := by
    rw [← omegaHaarCompletion_reminimize_selfAdjoint, hr, omegaHaarCompletion_pair_zero_left]
  have hc : B p (P p l x) (P p r y) = 𝟘 := by
    rw [← omegaHaarCompletion_reminimize_selfAdjoint, hd, omegaHaarCompletion_pair_zero_left]
  rw [omegaHaarCompletion_pair_difference_left, omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_difference_right, ha, hb, hc, neg_zero, add_zero, add_zero, neg_zero, add_zero]

theorem gap_identity (v w : H p) :
    E p (D p v w) + (B p v w + B p v w) = E p v + E p w := by
  rw [← omegaHaarCompletion_pair_self, omegaHaarCompletion_pair_difference_left,
    omegaHaarCompletion_pair_difference_right, omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_comm p w v, omegaHaarCompletion_pair_self,
    omegaHaarCompletion_pair_self, neg_add, neg_neg]
  generalize E p v = a
  generalize E p w = b
  generalize B p v w = t
  rw [← add_assoc (a + -t) (-t) b, add_assoc a (-t) (-t), ← neg_add,
    add_right_comm, add_assoc a, neg_add_cancel, add_zero]

theorem ambiguity_bound (x y : H p) (l r : OmegaHaarAnchorIndex)
    (hl : P p l y = Z p) (hr : P p r x = Z p)
    (hd : P p r (P p l x) = Z p) :
    B p x y + B p x y ≤ E p (D p x (P p l x)) + E p (D p y (P p r y)) := by
  have h := gap_identity (D p x (P p l x)) (D p y (P p r y))
  rw [residual_overlap x y l r hl hr hd] at h
  rw [← h]
  have hu := TreeR.add_le_add_right (B p x y + B p x y)
      (omegaHaarCompletion_energy_nonneg p (D p (D p x (P p l x)) (D p y (P p r y))))
  rw [zero_add] at hu
  exact hu

theorem common_tail_sharp (x y : H p) (l r : OmegaHaarAnchorIndex)
    (hl : P p l y = Z p) (hr : P p r x = Z p)
    (hd : P p r (P p l x) = Z p)
    (ht : D p x (P p l x) = D p y (P p r y)) :
    E p (D p x (P p l x)) = B p x y ∧ E p (D p y (P p r y)) = B p x y := by
  have h := residual_overlap x y l r hl hr hd
  rw [ht, omegaHaarCompletion_pair_self] at h
  rw [ht]
  exact ⟨h, h⟩

local notation "S" => omegaHaarCompletion_scale
local notation "N" => OmegaNode TreeN.zero

def arm (base node : N) (b : TreeN) (i : Child (r248Arity b)) (j : TreeN) (u : F) : H base :=
  S base u (ffBufferMode base node b (ffBufferWord b i j))

theorem arm_energy (node : N) (b : TreeN) (i : Child (r248Arity b)) (j : TreeN) (u : F) :
    E p (arm p node b i j u) = u*u := by
  rw [← omegaHaarCompletion_pair_self, arm, omegaHaarCompletion_pair_scale_left,
    omegaHaarCompletion_pair_scale_right, (ff_buffer_arm_gram p node b i).1 j, mul_one]

theorem cancel_read (x y : H p) : D p (A p x y) x = y := by
  apply omegaHaarCompletion_pair_ext p
  intro z
  rw [omegaHaarCompletion_pair_difference_right, omegaHaarCompletion_pair_add_right,
    add_comm (B p z x), add_assoc, add_neg_cancel, add_zero]

theorem arm_fixed (node : N) (b : TreeN) (i : Child (r248Arity b)) (j : TreeN) (u : F) :
    P p (ffBufferRead node b i) (arm p node b i j u) = arm p node b i j u := by
  rw [arm, omegaHaarCompletion_reminimize_scale, ff_buffer_read_same]

theorem arm_cross (node : N) (b : TreeN) (i k : Child (r248Arity b))
    (hik : i.idx ≠ k.idx) (j : TreeN) (u : F) :
    P p (ffBufferRead node b i) (arm p node b k j u) = Z p := by
  rw [arm, omegaHaarCompletion_reminimize_scale, ff_buffer_read_cross p node b i k hik,
    omegaHaarCompletion_scale_zeroVector]

theorem three_arms (base node : N) (b : TreeN) (l r w : Child (r248Arity b))
    (hlr : l.idx ≠ r.idx) (hlw : l.idx ≠ w.idx) (hrw : r.idx ≠ w.idx)
    (j : TreeN) (u v : F) :
    let a := ffBufferRead node b l
    let d := ffBufferRead node b r
    let x := A base (arm base node b l j u) (arm base node b w j v)
    let y := A base (arm base node b r j u) (arm base node b w j v)
    P base a y = Z base ∧ P base d x = Z base ∧
    E base (P base a x) = u*u ∧ E base (P base d y) = u*u ∧
    B base x y = v*v ∧ E base (D base x (P base a x)) = v*v ∧
    E base (D base y (P base d y)) = v*v := by
  let L := arm base node b l j u
  let R := arm base node b r j u
  let W := arm base node b w j v
  let a := ffBufferRead node b l
  let d := ffBufferRead node b r
  let x := A base L W
  let y := A base R W
  have ha : P base a x = L := by
    rw [omegaHaarCompletion_reminimize_add, arm_fixed, arm_cross node b l w hlw,
      omegaHaarCompletion_add_zero]
  have hb : P base d y = R := by
    rw [omegaHaarCompletion_reminimize_add, arm_fixed, arm_cross node b r w hrw,
      omegaHaarCompletion_add_zero]
  have hx : P base a y = Z base := by
    rw [omegaHaarCompletion_reminimize_add, arm_cross node b l r hlr, arm_cross node b l w hlw,
      omegaHaarCompletion_add_zero]
  have hy : P base d x = Z base := by
    rw [omegaHaarCompletion_reminimize_add, arm_cross node b r l (Ne.symm hlr),
      arm_cross node b r w hrw, omegaHaarCompletion_add_zero]
  have hz : P base d (P base a x) = Z base := by
    rw [ha, arm_cross node b r l (Ne.symm hlr)]
  have he := residual_overlap x y a d hx hy hz
  have ex : D base x (P base a x) = W := by rw [ha, cancel_read]
  have ey : D base y (P base d y) = W := by rw [hb, cancel_read]
  rw [ex, ey, omegaHaarCompletion_pair_self, arm_energy] at he
  refine ⟨hx, hy, ?_, ?_, he.symm, ?_, ?_⟩
  · rw [ha, arm_energy]
  · rw [hb, arm_energy]
  · rw [ex, arm_energy]
  · rw [ey, arm_energy]

end LocalStar.Rootless.OmegaMark
