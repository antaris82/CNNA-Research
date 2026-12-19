import RegisterWordTransport

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.RegisterPrefixMask
open ActualRegisterProjection WordRegisterTail RegisterCutUpdate RegisterWordTransport

local notation "S" => LocalStar.sumL
local notation "J" => Sum.inl
local notation "M" => Sum.inr ()

def stripLast {A : Type} [DecidableEq A] (a : A) : Word A → Option (Word A)
  | [] => none
  | [c] => if c = a then some [] else none
  | c::d::w => (stripLast a (d::w)).map (fun v => c::v)

def frozen {A : Type} : Word A → QStar
  | [] => 𝟙
  | _::_ => 𝟘

def delayRead {A : Type} [DecidableEq A] (a : A) (f : Word A → QStar) (w : Word A) : QStar :=
  match stripLast a w with
  | none => 𝟘
  | some t => f t

def pulse {A : Type} [DecidableEq A] (a c : A) (q : QStar) : QStar :=
  if c = a then q else 𝟘

theorem delayed_sum {A ι : Type} [DecidableEq A] (a : A) (L : List ι)
    (r : ι → Word A → QStar) (k : ι → QStar) (w : Word A) :
    WordRead L (fun i => delayRead a (r i)) k w = delayRead a (WordRead L r k) w := by
  unfold WordRead delayRead
  cases hw : stripLast a w with
  | none =>
    simp only [hw]
    exact sumL_eq_zero (fun i _ => mul_zero (k i))
  | some t => simp only [hw]

theorem delay_read_update {A : Type} [DecidableEq A] (a c : A) (f g : Word A → QStar)
    (h : ∀ w, f (c::w) = g w) (w : Word A) :
    delayRead a f (c::w) = delayRead a g w + pulse a c (f [])*frozen w := by
  cases w with
  | nil =>
    change (match (if c = a then some [] else none) with | none => 𝟘 | some t => f t) =
      𝟘 + pulse a c (f [])*𝟙
    rw [zero_add,mul_one]
    unfold pulse
    by_cases hc : c = a
    · simp only [ite_eq_left hc]
    · simp only [ite_eq_right hc]
  | cons d w =>
    change (match (stripLast a (d::w)).map (fun t => c::t) with | none => 𝟘 | some t => f t) =
      (match stripLast a (d::w) with | none => 𝟘 | some t => g t) + pulse a c (f [])*𝟘
    rw [mul_zero,add_zero]
    cases hw : stripLast a (d::w) with
    | none => rfl
    | some t => exact h t

def delayedRead {A ι : Type} [DecidableEq A] (d : Bank A ι) (a : A) : ι ⊕ Unit → Word A → QStar :=
  Sum.elim (fun i => delayRead a (d.r i)) (fun _ => frozen)

def delayedGain {A ι : Type} (d : Bank A ι) : ι ⊕ Unit → A → QStar :=
  Sum.elim d.gain (fun _ _ => 𝟘)

theorem delayed_block_read {A ι : Type} [DecidableEq A] (d : Bank A ι) (a : A)
    (L : List ι) (k : ι ⊕ Unit → QStar) (w : Word A) :
    WordRead (appL (mapL J L) [M]) (delayedRead d a) k w =
      delayRead a (WordRead L d.r (fun i => k (J i))) w + k M*frozen w := by
  unfold WordRead
  rw [sumL_appL,sectorSumMap]
  change WordRead L (fun i => delayRead a (d.r i)) (fun i => k (J i)) w + (k M*frozen w+𝟘) = _
  rw [add_zero,delayed_sum]
  rfl

private theorem delayed_tri {A ι : Type} [DecidableEq A] (d : Bank A ι) (a : A)
    (L : List ι) (ht : WordTriangular d.gain d.r L) :
    WordTriangular (delayedGain d) (delayedRead d a) (appL (mapL J L) [M]) := by
  induction L with
  | nil =>
    refine ⟨trivial,⟨fun _ _ => 𝟘,?_⟩⟩
    intro c w
    change 𝟘 = 𝟘*frozen w + 𝟘
    rw [zero_mul,add_zero]
  | cons i L ih =>
    obtain ⟨hl,b,hb⟩ := ht
    refine ⟨ih hl,⟨fun c => Sum.elim (b c) (fun _ => pulse a c (d.r i [])),?_⟩⟩
    intro c w
    change delayRead a (d.r i) (c::w) = d.gain i c*delayRead a (d.r i) w +
      WordRead (appL (mapL J L) [M]) (delayedRead d a)
        (Sum.elim (b c) (fun _ => pulse a c (d.r i []))) w
    rw [delayed_block_read,delay_read_update a c _ _ (hb c)]
    change delayRead a (fun t => d.gain i c*d.r i t + WordRead L d.r (b c) t) w +
      pulse a c (d.r i [])*frozen w = d.gain i c*delayRead a (d.r i) w +
        (delayRead a (WordRead L d.r (b c)) w + pulse a c (d.r i [])*frozen w)
    unfold delayRead
    cases hw : stripLast a w with
    | none =>
      change 𝟘 + _ = d.gain i c*𝟘+(𝟘+_)
      rw [mul_zero,zero_add,zero_add]
    | some t => exact add_assoc _ _ _

def delay {A ι : Type} [DecidableEq A] (d : Bank A ι) (a : A) : Bank A (ι ⊕ Unit) where
  ids := appL (mapL J d.ids) [M]
  r := delayedRead d a
  gain := delayedGain d
  pull c k := Sum.elim (d.pull c (fun j => k (J j))) (fun _ => pulse a c (d.read (fun j => k (J j)) []))
  tri := delayed_tri d a d.ids d.tri
  step := by
    intro c k w
    rw [delayed_block_read,delayed_block_read]
    change delayRead a (d.read (fun i => k (J i))) (c::w) + k M*𝟘 =
      delayRead a (d.read (d.pull c (fun i => k (J i)))) w + pulse a c (d.read (fun i => k (J i)) [])*frozen w
    rw [mul_zero,add_zero]
    exact delay_read_update a c _ _ (d.step c _) w
  stable := by
    intro i hi c
    cases LocalStar.inL_appL_cases _ _ hi with
    | inl h =>
      obtain ⟨j,hj,he⟩ := inL_mapL_inv h
      rw [he]
      exact d.stable j hj c
    | inr h =>
      cases h with
      | inl he =>
        rw [he]
        exact zero_lt_one
      | inr hf => exact hf.elim

theorem delay_eval {A ι : Type} [DecidableEq A] (d : Bank A ι) (a : A) (k : ι → QStar) (w : Word A) :
    (delay d a).read (Sum.elim k (fun _ => 𝟘)) w = delayRead a (d.read k) w := by
  change WordRead (appL (mapL J d.ids) [M]) (delayedRead d a) (Sum.elim k (fun _ => 𝟘)) w = _
  rw [delayed_block_read]
  change delayRead a (d.read k) w + 𝟘*frozen w = _
  rw [zero_mul,add_zero]

def stripSuffix {A : Type} [DecidableEq A] : Word A → Word A → Option (Word A)
  | [], w => some w
  | a::v, w => (stripSuffix v w).bind (stripLast a)

def prefixRead {A : Type} [DecidableEq A] (v : Word A) (f : Word A → QStar) (w : Word A) : QStar :=
  match stripSuffix v w with
  | none => 𝟘
  | some t => f t

structure NamedProfile (A : Type) where
  Id : Type
  bank : Bank A Id
  out : Id → QStar

def NamedProfile.read {A : Type} (n : NamedProfile A) : Word A → QStar := n.bank.read n.out

def prependPath {A : Type} [DecidableEq A] : Word A → NamedProfile A → NamedProfile A
  | [],d => d
  | a::v,d => prependPath v ⟨_,delay d.bank a,Sum.elim d.out (fun _ => 𝟘)⟩

theorem prependPath_eval {A : Type} [DecidableEq A] (v : Word A) (d : NamedProfile A) (w : Word A) :
    (prependPath v d).read w = prefixRead v d.read w := by
  induction v generalizing d with
  | nil => rfl
  | cons a v ih =>
    let e : NamedProfile A := ⟨_,delay d.bank a,Sum.elim d.out (fun _ => 𝟘)⟩
    change (prependPath v e).read w = _
    rw [ih]
    change (match stripSuffix v w with | none => 𝟘 | some t => e.read t) =
      (match (stripSuffix v w).bind (stripLast a) with | none => 𝟘 | some t => d.read t)
    cases hs : stripSuffix v w with
    | none => rfl
    | some t => exact delay_eval d.bank a d.out t

theorem stripLast_sound {A : Type} [DecidableEq A] (a : A) (w t : Word A)
    (h : stripLast a w = some t) : w = appL t [a] := by
  induction w generalizing t with
  | nil => cases h
  | cons c w ih =>
    cases w with
    | nil =>
      change (if c = a then some [] else none) = some t at h
      by_cases hc : c = a
      · simp only [ite_eq_left hc] at h
        cases h
        rw [hc]
        rfl
      · simp only [ite_eq_right hc] at h
        cases h
    | cons d w =>
      change (stripLast a (d::w)).map (fun v => c::v) = some t at h
      cases hw : stripLast a (d::w) with
      | none => rw [hw] at h; cases h
      | some v =>
        rw [hw] at h
        cases h
        exact congrArg (fun w => c::w) (ih v hw)

theorem stripLast_complete {A : Type} [DecidableEq A] (a : A) (t : Word A) :
    stripLast a (appL t [a]) = some t := by
  induction t with
  | nil =>
    change (if a = a then some [] else none) = some []
    rw [ite_eq_left rfl]
  | cons c t ih =>
    cases t with
    | nil =>
      change (stripLast a [a]).map (fun v => c::v) = some [c]
      change stripLast a [a] = some [] at ih
      rw [ih]
      rfl
    | cons d t =>
      change (stripLast a (appL (d::t) [a])).map (fun v => c::v) = some (c::d::t)
      rw [ih]
      rfl

theorem stripSuffix_sound {A : Type} [DecidableEq A] (v w t : Word A)
    (h : stripSuffix v w = some t) : w = appL t v := by
  induction v generalizing t with
  | nil =>
    change some w = some t at h
    cases h
    exact (appL_nil w).symm
  | cons a v ih =>
    change (stripSuffix v w).bind (stripLast a) = some t at h
    cases hs : stripSuffix v w with
    | none => rw [hs] at h; cases h
    | some u =>
      rw [hs] at h
      change stripLast a u = some t at h
      rw [ih u hs,stripLast_sound a u t h,appL_assoc]
      rfl

theorem stripSuffix_complete {A : Type} [DecidableEq A] (v t : Word A) :
    stripSuffix v (appL t v) = some t := by
  induction v generalizing t with
  | nil => change some (appL t []) = some t; rw [appL_nil]
  | cons a v ih =>
    have he : appL t (a::v) = appL (appL t [a]) v := (appL_assoc t [a] v).symm
    rw [he]
    change (stripSuffix v (appL (appL t [a]) v)).bind (stripLast a) = some t
    rw [ih]
    exact stripLast_complete a t

end LocalStar.Rootless.RegisterPrefixMask
