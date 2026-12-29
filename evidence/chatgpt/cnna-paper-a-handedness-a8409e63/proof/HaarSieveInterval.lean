import HaarSieveProduct
import RESEARCH_R250_PERIOD_CLASSIFICATION.R250_Bezout

open CSR CRing TField TOField

namespace LocalStar.Rootless.HaarSieve

open TreeN (PathLE PathLT succ)
open RatNF (DvdN CoprimeN quotN quotN_mul)

local notation "C" => (natCast : TreeN → QStar)

set_option warningAsError true

private theorem cast_le_iff {m n : TreeN} : C m ≤ C n ↔ PathLE m n :=
  ⟨fun h => TreeN.le_of_not_lt (fun hn => not_lt_of_le h (natCast_lt hn)), natCast_le⟩

private theorem cast_lt_iff {m n : TreeN} : C m < C n ↔ PathLT m n :=
  ⟨fun h => (TreeN.le_or_lt n m).elim (fun hn => False.elim (h (natCast_le hn))) id, natCast_lt⟩

private theorem mul_lt_right {a b d : QStar} (hd : 𝟘 < d) (h : a < b) : a * d < b * d := by
  apply lt_of_le_of_ne (mul_le_mul_of_nonneg_right (le_of_lt hd) (le_of_lt h))
  intro e
  rw [mul_comm a d, mul_comm b d] at e
  exact ne_of_lt h (TField.mul_left_cancel' (fun he => ne_of_lt hd he.symm) e)

private def floorBelow (x : QStar) : TreeN → TreeN
  | [] => TreeN.zero
  | _ :: b => if C (succ b) ≤ x then succ b else floorBelow x b

private theorem floorBelow_spec (x : QStar) (hx : 𝟘 ≤ x) (b : TreeN) (hb : x < C (succ b)) :
    C (floorBelow x b) ≤ x ∧ x < C (succ (floorBelow x b)) := by
  induction b with
  | nil => exact ⟨hx, hb⟩
  | cons u b ih =>
    cases u
    unfold floorBelow
    split
    · rename_i h
      exact ⟨h, hb⟩
    · rename_i h
      exact ih h

def floorQ (x : QStar) : TreeN := floorBelow x (archBound x)

theorem floorQ_spec (x : QStar) (hx : 𝟘 ≤ x) :
    C (floorQ x) ≤ x ∧ x < C (succ (floorQ x)) :=
  floorBelow_spec x hx _ (lt_of_le_of_lt (le_archBound x) (natCast_lt (TreeN.lt_succ_self _)))

private theorem floorQ_unique {x : QStar} {k : TreeN} (hl : C k ≤ x) (hu : x < C (succ k)) :
    floorQ x = k := by
  have hf := floorQ_spec x (le_trans (natCast_nonneg k) hl)
  cases TreeN.compare (floorQ x) k with
  | eq e => exact e
  | lt h => exact False.elim (hf.2 (le_trans (natCast_le (TreeN.succ_le_of_lt h)) hl))
  | gt h => exact False.elim (hu (le_trans (natCast_le (TreeN.succ_le_of_lt h)) hf.1))

private theorem floorQ_nat (n : TreeN) : floorQ (C n) = n :=
  floorQ_unique (le_refl _) (natCast_lt (TreeN.lt_succ_self _))

private theorem cast_div_mul (x : QStar) {p : TreeN} (hp : PathLT TreeN.zero p) :
    (x * inv (C p)) * C p = x := by
  rw [mul_assoc, inv_mul_cancel' (natCast_ne_zero_of_pos hp), mul_one]

private theorem floorQ_div_bounds (x : QStar) (hx : 𝟘 ≤ x) {p : TreeN}
    (hp : PathLT TreeN.zero p) :
    let k := floorQ (x * inv (C p))
    C (k * p) ≤ x ∧ x < C (succ k * p) := by
  have hcp : 𝟘 < C p := natCast_pos hp
  have hf := floorQ_spec (x * inv (C p)) (mul_nonneg hx (le_of_lt (inv_pos hcp)))
  have hl := mul_le_mul_of_nonneg_right (le_of_lt hcp) hf.1
  have hu := mul_lt_right hcp hf.2
  rw [cast_div_mul x hp, ← natCast_mul] at hl
  rw [cast_div_mul x hp, ← natCast_mul] at hu
  exact ⟨hl, hu⟩

private theorem floorQ_div_unique {x : QStar} {p k : TreeN} (hp : PathLT TreeN.zero p)
    (hl : C (k * p) ≤ x) (hu : x < C (succ k * p)) : floorQ (x * inv (C p)) = k := by
  have hi : 𝟘 < inv (C p) := inv_pos (natCast_pos hp)
  have h₁ := mul_le_mul_of_nonneg_right (le_of_lt hi) hl
  have h₂ := mul_lt_right hi hu
  rw [natCast_mul, mul_assoc, mul_inv_cancel' (natCast_ne_zero_of_pos hp), mul_one] at h₁
  rw [natCast_mul, mul_assoc, mul_inv_cancel' (natCast_ne_zero_of_pos hp), mul_one] at h₂
  exact floorQ_unique h₁ h₂

private theorem floorQ_div_floor (x : QStar) (hx : 𝟘 ≤ x) {p : TreeN}
    (hp : PathLT TreeN.zero p) :
    floorQ (x * inv (C p)) = floorQ (C (floorQ x) * inv (C p)) := by
  let n := floorQ x
  let k := floorQ (C n * inv (C p))
  have hn := floorQ_spec x hx
  have h := floorQ_div_bounds (C n) (natCast_nonneg n) hp
  have hb : PathLE (succ n) (succ k * p) := TreeN.succ_le_of_lt (cast_lt_iff.mp h.2)
  exact floorQ_div_unique hp (le_trans h.1 hn.1) (lt_of_lt_of_le hn.2 (natCast_le hb))

private def divides (p n : TreeN) : Bool := decide (quotN n p * p = n)

private theorem divides_eq_true {p n : TreeN} (hp : PathLT TreeN.zero p) :
    divides p n = true ↔ DvdN p n := by
  rw [divides, decide_eq_true_eq, dvdN_iff_quotN_mul_eq hp]

private theorem prime_two_le {p : TreeN} (hp : isPrime p = true) : PathLE TreeN.two p :=
  ((isPrime_eq_true_iff_no_proper_divisor p).mp hp).1

private theorem prime_pos {p : TreeN} (hp : isPrime p = true) : PathLT TreeN.zero p :=
  TreeN.lt_of_lt_of_le (TreeN.zero_lt_succ TreeN.one) (prime_two_le hp)

private theorem prime_divisor {p d : TreeN} (hp : isPrime p = true) (hd : DvdN d p) :
    d = TreeN.one ∨ d = p := by
  obtain ⟨k, hk⟩ := hd
  have hdp : PathLE d p := by
    cases k with
    | nil => exact False.elim (TreeN.not_lt_zero _ (hk ▸ prime_pos hp))
    | cons u k =>
      cases u
      rw [hk]
      change PathLE d (d + k * d)
      exact TreeN.le_add _ _
  rcases TreeN.eq_or_lt_of_le hdp with he | hl
  · exact Or.inr he
  · cases d with
    | nil =>
      change p = k * TreeN.zero at hk
      rw [TreeN.mul_zero] at hk
      exact False.elim (TreeN.not_lt_zero _ (hk ▸ prime_pos hp))
    | cons u d =>
      cases u
      cases d with
      | nil => exact Or.inl rfl
      | cons u d =>
        cases u
        exact False.elim (((isPrime_eq_true_iff_no_proper_divisor p).mp hp).2 _
          (.succ_le _ _ (.succ_le _ _ (TreeN.zero_le d))) hl ⟨k, hk⟩)

private theorem dvd_mul_prime_iff {q p : TreeN} (hq : isPrime q = true) (hp : isPrime p = true)
    (hne : q ≠ p) (n : TreeN) : DvdN q (n * p) ↔ DvdN q n := by
  constructor
  · rintro ⟨k, hk⟩
    have hc : CoprimeN p q := by
      intro d hdp hdq
      rcases prime_divisor hp hdp with h | h <;> rcases prime_divisor hq hdq with h' | h'
      · exact h
      · exact h
      · exact h'
      · exact False.elim (hne (h'.symm.trans h))
    obtain ⟨u, v, huv⟩ := r250_bezout_nat p q hc
    have he : TreeZ.ofN n = (TreeZ.ofN k * u + TreeZ.ofN n * v) * TreeZ.ofN q := by
      calc
        _ = TreeZ.ofN n * (TreeZ.ofN p * u + TreeZ.ofN q * v) := by rw [huv, mul_one]
        _ = (TreeZ.ofN k * u + TreeZ.ofN n * v) * TreeZ.ofN q := by
          rw [left_distrib, right_distrib, ← mul_assoc, ← TreeZ.ofN_mul, hk, TreeZ.ofN_mul,
            mul_right_comm (TreeZ.ofN k) (TreeZ.ofN q) u,
            mul_comm (TreeZ.ofN q) v, ← mul_assoc]
    refine ⟨(TreeZ.ofN k * u + TreeZ.ofN n * v).pos, ?_⟩
    have he' := congrArg TreeZ.pos he
    rw [(RatNF.mul_ofN_parts _ q).1] at he'
    have hn : (TreeZ.ofN n).pos = n := by cases n <;> rfl
    exact hn.symm.trans he'
  · rintro ⟨k, hk⟩
    exact ⟨k * p, by rw [hk, TreeN.mul_assoc, TreeN.mul_comm q p, ← TreeN.mul_assoc]⟩

private def survives : TreeN → TreeN → Bool
  | [], _ => true
  | _ :: b, n =>
    let q := succ (succ b)
    if isPrime q then survives b n && !divides q n else survives b n

private theorem survives_mul_prime (c n p : TreeN) (hp : isPrime p = true)
    (hlt : PathLT (succ c) p) : survives c (n * p) = survives c n := by
  induction c with
  | nil => rfl
  | cons u c ih =>
    cases u
    let q := succ (succ c)
    have hq : PathLT q p := hlt
    have hprev : PathLT (succ c) p := TreeN.lt_trans (TreeN.lt_succ_self _) hq
    change (if isPrime q then survives c (n * p) && !divides q (n * p) else survives c (n * p)) =
      (if isPrime q then survives c n && !divides q n else survives c n)
    rw [ih hprev]
    split
    · rename_i he
      have hd : divides q (n * p) = divides q n := by
        apply Bool.eq_iff_iff.mpr
        rw [divides_eq_true (prime_pos he), divides_eq_true (prime_pos he)]
        exact dvd_mul_prime_iff he hp (fun e => TreeN.lt_irrefl _ (e ▸ hq)) n
      rw [hd]
    · rfl

private def countUpTo (f : TreeN → Bool) : TreeN → TreeN
  | [] => TreeN.zero
  | _ :: n => if f (succ n) then succ (countUpTo f n) else countUpTo f n

private theorem countUpTo_congr (f g : TreeN → Bool) (h : ∀ n, f n = g n) (n : TreeN) :
    countUpTo f n = countUpTo g n := by
  rw [funext h]

private theorem countUpTo_parts (f g : TreeN → Bool) (n : TreeN) :
    countUpTo f n = countUpTo (fun t => f t && !g t) n + countUpTo (fun t => f t && g t) n := by
  induction n with
  | nil => rfl
  | cons u n ih =>
    cases u
    unfold countUpTo
    cases f (succ n) <;> cases g (succ n) <;>
      simp only [Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and,
        Bool.false_eq_true, ite_false, ite_true, TreeN.succ_add, TreeN.add_succ] <;> rw [ih]

private theorem countUpTo_multiples (f : TreeN → Bool) {p : TreeN} (hp : PathLT TreeN.zero p)
    (n : TreeN) :
    countUpTo (fun t => divides p t && f (quotN t p)) n =
      countUpTo f (floorQ (C n * inv (C p))) := by
  induction n with
  | nil =>
    have hz : (C TreeN.zero : QStar) * inv (C p) = C TreeN.zero := zero_mul _
    change TreeN.zero = countUpTo f (floorQ (C TreeN.zero * inv (C p)))
    rw [hz, floorQ_nat]
    rfl
  | cons u n ih =>
    cases u
    let k := floorQ (C n * inv (C p))
    have h := floorQ_div_bounds (C n) (natCast_nonneg n) hp
    have hn : PathLE (succ n) (succ k * p) := TreeN.succ_le_of_lt (cast_lt_iff.mp h.2)
    change countUpTo _ (succ n) = countUpTo f (floorQ (C (succ n) * inv (C p)))
    rcases TreeN.eq_or_lt_of_le hn with he | hl
    · have hdiv : divides p (succ n) = true := (divides_eq_true hp).mpr ⟨succ k, he⟩
      have hquot : quotN (succ n) p = succ k := by rw [he, quotN_mul _ hp]
      have hfloor : floorQ (C (succ n) * inv (C p)) = succ k := by
        rw [he, natCast_mul, mul_assoc, mul_inv_cancel' (natCast_ne_zero_of_pos hp), mul_one, floorQ_nat]
      rw [hfloor]
      change (if divides p (succ n) && f (quotN (succ n) p) then succ (countUpTo _ n)
        else countUpTo _ n) = (if f (succ k) then succ (countUpTo f k) else countUpTo f k)
      rw [hdiv, hquot, Bool.true_and, ih]
    · have hfloor : floorQ (C (succ n) * inv (C p)) = k :=
        floorQ_div_unique hp (le_trans h.1 (natCast_le (TreeN.le_succ n))) (natCast_lt hl)
      have hdiv : divides p (succ n) = false := by
        cases e : divides p (succ n) with
        | false => rfl
        | true =>
          obtain ⟨m, hm⟩ := (divides_eq_true hp).mp e
          have hm' := hfloor
          rw [hm, natCast_mul, mul_assoc, mul_inv_cancel' (natCast_ne_zero_of_pos hp), mul_one,
            floorQ_nat] at hm'
          have he : succ n = k * p := hm.trans (congrArg (fun t => t * p) hm')
          exact False.elim (not_lt_of_le h.1 (by rw [← he]; exact natCast_lt (TreeN.lt_succ_self n)))
      change (if divides p (succ n) && f (quotN (succ n) p) then succ (countUpTo _ n)
        else countUpTo _ n) = countUpTo f (floorQ (C (succ n) * inv (C p)))
      rw [hdiv, Bool.false_and, ite_eq_right Bool.false_ne_true, hfloor, ih]

private theorem countUpTo_removed (c p n : TreeN) (hp : isPrime p = true)
    (hlt : PathLT (succ c) p) :
    countUpTo (fun t => survives c t && divides p t) n =
      countUpTo (survives c) (floorQ (C n * inv (C p))) := by
  have hp0 := prime_pos hp
  refine (countUpTo_congr _ _ (fun t => ?_) n).trans (countUpTo_multiples _ hp0 n)
  cases hd : divides p t with
  | false => rw [Bool.and_false, Bool.false_and]
  | true =>
    rw [Bool.and_true, Bool.true_and]
    have he := (dvdN_iff_quotN_mul_eq hp0).mp ((divides_eq_true hp0).mp hd)
    exact (congrArg (survives c) he.symm).trans (survives_mul_prime c (quotN t p) p hp hlt)

private theorem survives_spec (c n : TreeN) : survives c n = true ↔
    ∀ q, PathLE q (succ c) → isPrime q = true → ¬ DvdN q n := by
  induction c with
  | nil =>
    constructor
    · intro _ q hq hp
      exact False.elim (TreeN.not_lt_of_le (TreeN.le_trans (prime_two_le hp) hq)
        (TreeN.lt_succ_self TreeN.one))
    · intro _
      rfl
  | cons u c ih =>
    cases u
    let p := succ (succ c)
    change (if isPrime p then survives c n && !divides p n else survives c n) = true ↔
      ∀ q, PathLE q p → isPrime q = true → ¬ DvdN q n
    by_cases hp : isPrime p = true
    · have hnot : (!divides p n) = true ↔ ¬ DvdN p n := by
        cases h : divides p n with
        | false =>
          exact ⟨fun _ hd => Bool.false_ne_true (h.symm.trans ((divides_eq_true (prime_pos hp)).mpr hd)),
            fun _ => rfl⟩
        | true =>
          exact ⟨fun e => False.elim (Bool.false_ne_true e),
            fun hno => False.elim (hno ((divides_eq_true (prime_pos hp)).mp h))⟩
      rw [ite_eq_left hp, Bool.and_eq_true, ih, hnot]
      constructor
      · rintro ⟨hbelow, htop⟩ q hq hprime
        rcases TreeN.eq_or_lt_of_le hq with he | hl
        · rw [he]
          exact htop
        · exact hbelow q (TreeN.le_of_lt_succ hl) hprime
      · intro h
        exact ⟨fun q hq hprime => h q (TreeN.le_trans hq (TreeN.le_succ _)) hprime,
          h p (TreeN.le_refl p) hp⟩
    · rw [ite_eq_right hp, ih]
      constructor
      · intro h q hq hprime
        rcases TreeN.eq_or_lt_of_le hq with he | hl
        · exact False.elim (hp (he ▸ hprime))
        · exact h q (TreeN.le_of_lt_succ hl) hprime
      · exact fun h q hq hprime => h q (TreeN.le_trans hq (TreeN.le_succ _)) hprime

def sieveAdmits (y n : TreeN) : Bool := survives (TreeN.pred y) n

theorem sieveAdmits_spec (y n : TreeN) : sieveAdmits y n = true ↔
    ∀ q, PathLE q y → isPrime q = true → ¬ DvdN q n := by
  cases y with
  | nil =>
    constructor
    · intro _ q hq hp
      exact False.elim (TreeN.not_lt_zero _ (TreeN.lt_of_lt_of_le (prime_pos hp) hq))
    · intro _
      rfl
  | cons u y =>
    cases u
    exact survives_spec y n

def survivorCount (x : QStar) (y : TreeN) : TreeN := countUpTo (sieveAdmits y) (floorQ x)

def intervalRemainder (x : QStar) (y : TreeN) : QStar := C (survivorCount x y) + -(x * primeSieveProduct y)

theorem intervalRemainder_one (x : QStar) : intervalRemainder x TreeN.one = C (floorQ x) + -x := by
  have hall (n : TreeN) : countUpTo (survives TreeN.zero) n = n := by
    induction n with
    | nil => rfl
    | cons u n ih => cases u; change succ (countUpTo (survives TreeN.zero) n) = succ n; rw [ih]
  unfold intervalRemainder survivorCount sieveAdmits
  rw [show TreeN.pred TreeN.one = TreeN.zero from rfl, hall, primeSieveProduct_one, mul_one]

theorem intervalRemainder_one_bounds (x : QStar) (hx : 𝟘 ≤ x) :
    -𝟙 < intervalRemainder x TreeN.one ∧ intervalRemainder x TreeN.one ≤ 𝟘 := by
  have h := floorQ_spec x hx
  rw [intervalRemainder_one]
  have hlo := add_lt_add_right (-x) h.2
  have hhi := add_le_add_right (-x) h.1
  change x + -x < (𝟙 + C (floorQ x)) + -x at hlo
  rw [add_neg_cancel, add_assoc] at hlo
  rw [add_neg_cancel] at hhi
  have h' := add_lt_add_left (-𝟙) hlo
  rw [add_zero, ← add_assoc, neg_add_cancel, zero_add] at h'
  exact ⟨h', hhi⟩

theorem survivorCount_step (x : QStar) (hx : 𝟘 ≤ x) (b : TreeN) (hp : isPrime (succ (succ b)) = true) :
    survivorCount x (succ b) = survivorCount x (succ (succ b)) +
      survivorCount (x * inv (C (succ (succ b)))) (succ b) := by
  let p := succ (succ b)
  have hs : survives (succ b) = (fun t => survives b t && !divides p t) := by
    funext t
    change (if isPrime p then survives b t && !divides p t else survives b t) = _
    rw [ite_eq_left hp]
  unfold survivorCount sieveAdmits
  change countUpTo (survives b) (floorQ x) = countUpTo (survives (succ b)) (floorQ x) +
    countUpTo (survives b) (floorQ (x * inv (C p)))
  rw [hs, countUpTo_parts (survives b) (divides p), countUpTo_removed b p _ hp (TreeN.lt_succ_self _),
    ← floorQ_div_floor x hx (prime_pos hp)]

theorem intervalRemainder_step (x : QStar) (hx : 𝟘 ≤ x) (b : TreeN)
    (hp : isPrime (succ (succ b)) = true) :
    intervalRemainder x (succ (succ b)) = intervalRemainder x (succ b) +
      -intervalRemainder (x * inv (C (succ (succ b)))) (succ b) := by
  let p := succ (succ b)
  let y := succ b
  unfold intervalRemainder
  rw [primeSieveProduct_step, ite_eq_left hp, survivorCount_step x hx b hp, natCast_add]
  change C (survivorCount x p) + -(x * (primeSieveProduct y * (𝟙 + -inv (C p)))) =
    (C (survivorCount x p) + C (survivorCount (x * inv (C p)) y) + -(x * primeSieveProduct y)) +
      -(C (survivorCount (x * inv (C p)) y) + -(x * inv (C p) * primeSieveProduct y))
  rw [left_distrib, mul_one, mul_neg, left_distrib, mul_neg, neg_add, neg_neg,
    neg_add, neg_neg, ← mul_assoc, mul_right_comm x (primeSieveProduct y) (inv (C p))]
  let a := C (survivorCount x p)
  let r := C (survivorCount (x * inv (C p)) y)
  let m := -(x * primeSieveProduct y)
  let t := x * inv (C p) * primeSieveProduct y
  change a + (m + t) = (a + r + m) + (-r + t)
  rw [add_right_comm a r m, add_assoc (a + m), ← add_assoc r, add_neg_cancel, zero_add, add_assoc]

theorem intervalRemainder_step_of_not_prime (x : QStar) (b : TreeN)
    (hp : isPrime (succ (succ b)) ≠ true) :
    intervalRemainder x (succ (succ b)) = intervalRemainder x (succ b) := by
  unfold intervalRemainder survivorCount sieveAdmits
  rw [primeSieveProduct_step, ite_eq_right hp]
  have hs : survives (succ b) = survives b := by
    funext t
    change (if isPrime (succ (succ b)) then survives b t && !divides (succ (succ b)) t else survives b t) = _
    rw [ite_eq_right hp]
  change C (countUpTo (survives (succ b)) (floorQ x)) + -(x * primeSieveProduct (succ b)) =
    C (countUpTo (survives b) (floorQ x)) + -(x * primeSieveProduct (succ b))
  rw [hs]

private theorem add_neg_sub (a b c : QStar) : a + -b + -(a + -c) = c + -b := by
  rw [neg_add, neg_neg, ← add_assoc, add_right_comm a, add_neg_cancel, zero_add, add_comm]

theorem intervalRemainder_haar_bound (x : QStar) (hx : 𝟘 ≤ x) (k y : TreeN) :
    let t := primeTraceProduct (succ (succ (succ k))) y
    let delta := intervalRemainder x y + -(C (survivorCount x y) + -(x * inv t))
    𝟘 ≤ delta ∧ delta ≤ (x * primeSieveProduct y) * eps k := by
  let t := primeTraceProduct (succ (succ (succ k))) y
  let r := primeSieveProduct y
  let d := 𝟙 + -(r * t)
  let half : QStar := eps TreeN.one
  have hr : 𝟘 < r := primeSieveProduct_pos y
  have hr0 : r ≠ 𝟘 := fun h => ne_of_lt hr h.symm
  have hh : 𝟘 < half := eps_pos _
  have hd : 𝟘 ≤ d ∧ d ≤ eps (succ k) := primeTraceProduct_relative_error (succ k) y
  have hlim : (eps (succ k) : QStar) ≤ half := eps_le_eps (.succ_le _ _ (TreeN.zero_le k))
  have hhalf : half + half = 𝟙 := (eps_succ_add TreeN.zero).trans eps_zero
  have hprod : half ≤ r * t := by
    have h := add_le_add_left (r * t) (le_trans hd.2 hlim)
    change r * t + (𝟙 + -(r * t)) ≤ r * t + half at h
    rw [add_left_comm, add_neg_cancel, add_zero, ← hhalf] at h
    exact le_of_add_le_add_right h
  have hrt : 𝟘 < r * t := lt_of_lt_of_le hh hprod
  have ht : 𝟘 < t := by
    have he : inv r * (r * t) = t := by rw [← mul_assoc, inv_mul_cancel' hr0, one_mul]
    rw [← he]
    exact mul_pos (inv_pos hr) hrt
  have ht0 : t ≠ 𝟘 := fun h => ne_of_lt ht h.symm
  have hinv : inv (r * t) ≤ 𝟙 + 𝟙 := by
    have he : inv half = 𝟙 + 𝟙 := by
      apply TField.mul_left_cancel' (fun h => ne_of_lt hh h.symm)
      rw [mul_inv_cancel' (fun h => ne_of_lt hh h.symm), left_distrib, mul_one, hhalf]
    rw [← he]
    exact inv_le_inv hh hprod
  have hb : d * inv (r * t) ≤ eps k := by
    have h := mul_le_mul hd.1 hd.2 (le_of_lt (inv_pos hrt)) hinv
    rw [left_distrib, mul_one, eps_succ_add] at h
    exact h
  have he : inv t + -r = r * (d * inv (r * t)) := by
    have hinv' : r * inv (r * t) = inv t := by
      rw [inv_mul_distrib hr0 ht0, ← mul_assoc, mul_inv_cancel' hr0, one_mul]
    have hrt0 : r * t ≠ 𝟘 := mul_ne_zero' hr0 ht0
    change inv t + -r = r * ((𝟙 + -(r * t)) * inv (r * t))
    rw [right_distrib, one_mul, neg_mul, mul_inv_cancel' hrt0, left_distrib, mul_neg, mul_one, hinv']
  have hex : intervalRemainder x y + -(C (survivorCount x y) + -(x * inv t)) =
      (x * r) * (d * inv (r * t)) := by
    unfold intervalRemainder
    rw [add_neg_sub, ← mul_neg, ← left_distrib, he, ← mul_assoc]
  change 𝟘 ≤ intervalRemainder x y + -(C (survivorCount x y) + -(x * inv t)) ∧
    intervalRemainder x y + -(C (survivorCount x y) + -(x * inv t)) ≤ x * r * eps k
  rw [hex]
  have hxr := mul_nonneg hx (le_of_lt hr)
  exact ⟨mul_nonneg hxr (mul_nonneg hd.1 (le_of_lt (inv_pos hrt))),
    mul_le_mul_of_nonneg_left hxr hb⟩

end LocalStar.Rootless.HaarSieve
