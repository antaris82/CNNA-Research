import RationalRegisterLinear
import SectorRationalShellBinding

open CSR CRing TField TreeR ListOps LocalStar.PolyId
namespace LocalStar.Rootless.WordRegisterTail
open RationalRecurrenceSummation

local notation "S" => LocalStar.sumL
local notation "F" => TreeR QStar
local notation "s" => TreeN.succ
local notation "z" => TreeN.zero
local notation "WQ" => omegaSectorCylinderWeight

def WordRead {A I : Type} (L : List I) (r : I → Word A → QStar) (k : I → QStar) (w : Word A) : QStar :=
  S L (fun i => k i*r i w)

def average (q : TreeN) (g : Child q → QStar) : QStar :=
  inv (natCast q)*S (Child.enum q) g

def extend (q : TreeN) (f : Word (Child q) → QStar) (w : Word (Child q)) : QStar :=
  average q (fun c => f (c::w))

def level (q : TreeN) : TreeN → (Word (Child q) → QStar) → Word (Child q) → QStar
  | [], f => f
  | _::n, f => level q n (extend q f)

theorem level_iterate (q n : TreeN) (f : Word (Child q) → QStar) :
    level q (s n) f = extend q (level q n f) := by
  induction n generalizing f with
  | nil => rfl
  | cons c n ih =>
    cases c
    change level q (s n) (extend q f) = extend q (level q n (extend q f))
    exact ih _

theorem level_scale (q n : TreeN) (a : QStar) (f : Word (Child q) → QStar) :
    level q n (fun v => a*f v) = fun v => a*level q n f v := by
  induction n generalizing f with
  | nil => rfl
  | cons c n ih =>
    cases c
    have he : extend q (fun v => a*f v) = fun v => a*extend q f v := by
      funext v
      unfold extend average
      rw [sumL_mul_left,mul_left_comm]
    change level q n (extend q (fun v => a*f v)) = fun v => a*level q n (extend q f) v
    rw [he,ih]

theorem level_sum {I : Type} (q n : TreeN) (L : List I) (f : I → Word (Child q) → QStar) :
    level q n (fun v => S L (fun i => f i v)) = fun v => S L (fun i => level q n (f i) v) := by
  induction n generalizing f with
  | nil => rfl
  | cons c n ih =>
    cases c
    have he : extend q (fun v => S L (fun i => f i v)) =
        fun v => S L (fun i => extend q (f i) v) := by
      funext v
      unfold extend average
      rw [sumL_swap,← sumL_mul_left]
    change level q n (extend q (fun v => S L (fun i => f i v))) =
      fun v => S L (fun i => level q n (extend q (f i)) v)
    rw [he,ih]

theorem level_read {I : Type} (q n : TreeN) (L : List I)
    (r : I → Word (Child q) → QStar) (k : I → QStar) (w : Word (Child q)) :
    level q n (WordRead L r k) w = WordRead L (fun i => level q n (r i)) k w := by
  unfold WordRead
  rw [level_sum]
  exact sumL_congr (fun i _ => congrFun (level_scale q n (k i) (r i)) w)

theorem extend_read_of_update {I : Type} (q : TreeN) (L : List I)
    (r : I → Word (Child q) → QStar)
    (pull : Child q → (I → QStar) → I → QStar)
    (h : ∀ c k w, WordRead L r k (c::w) = WordRead L r (pull c k) w)
    (k : I → QStar) :
    extend q (WordRead L r k) = WordRead L r (fun i => average q (fun c => pull c k i)) := by
  funext w
  unfold extend average
  rw [sumL_congr (fun c _ => h c k w)]
  change inv (natCast q) * S (Child.enum q) (fun c => S L (fun i => pull c k i*r i w)) =
    S L (fun i => (inv (natCast q)*S (Child.enum q) (fun c => pull c k i))*r i w)
  rw [sumL_swap,← sumL_mul_left]
  exact sumL_congr (fun i _ => by rw [sumL_mul_right,mul_assoc])

def iterate {I : Type} (m : (I → QStar) → I → QStar) : TreeN → (I → QStar) → I → QStar
  | [], k => k
  | _::n,k => iterate m n (m k)

theorem level_as_iterate {I : Type} (q : TreeN) (L : List I)
    (r : I → Word (Child q) → QStar) (m : (I → QStar) → I → QStar)
    (h : ∀ k, extend q (WordRead L r k) = WordRead L r (m k)) (n : TreeN) (k : I → QStar) :
    level q n (WordRead L r k) = WordRead L r (iterate m n k) := by
  induction n generalizing k with
  | nil => rfl
  | cons c n ih =>
    cases c
    change level q n (extend q (WordRead L r k)) = WordRead L r (iterate m n (m k))
    rw [h,ih]

def tailWeights {I : Type} (qs : List QStar) (m : (I → QStar) → I → QStar)
    (k : I → QStar) (i : I) : QStar :=
  rationalSum qs (fun n => iterate m (s n) k i)

theorem tail_uses_same_registers {I : Type} (q : TreeN) (L : List I)
    (r : I → Word (Child q) → QStar) (m : (I → QStar) → I → QStar)
    (h : ∀ k, extend q (WordRead L r k) = WordRead L r (m k)) (qs : List QStar) (k : I → QStar)
    (w : Word (Child q)) :
    rationalSum qs (fun n => level q (s n) (WordRead L r k) w) =
      WordRead L r (tailWeights qs m k) w := by
  have he : (fun n => level q (s n) (WordRead L r k) w) =
      fun n => S L (fun i => r i w*iterate m (s n) k i) := by
    funext n
    rw [level_as_iterate q L r m h]
    exact sumL_congr (fun i _ => mul_comm _ _)
  rw [he,RationalRegisterLinear.sum_filter_linear]
  unfold tailWeights WordRead
  exact sumL_congr (fun i _ => by rw [RationalRegisterLinear.sum_filter_scale,mul_comm])

def WordTriangular {A I : Type} (g : I → A → QStar) (r : I → Word A → QStar) : List I → Prop
  | [] => True
  | i::L => WordTriangular g r L ∧ ∃ feed : A → I → QStar,
      ∀ c w, r i (c::w) = g i c*r i w + WordRead L r (feed c) w

theorem mean_residual {I : Type} (q : TreeN) (L : List I)
    (r : I → Word (Child q) → QStar) (R : Word (Child q) → QStar)
    (g : Child q → QStar) (b : Child q → I → QStar)
    (h : ∀ c w, R (c::w) = g c*R w + WordRead L r (b c) w) (w : Word (Child q)) :
    extend q R w = average q g*R w + WordRead L r (fun i => average q (fun c => b c i)) w := by
  unfold extend average
  rw [sumL_congr (fun c _ => h c w),sumL_add,sumL_mul_right,left_distrib,mul_assoc]
  apply congrArg (fun x => inv (natCast q)*(S (Child.enum q) g*R w)+x)
  change inv (natCast q)*S (Child.enum q) (fun c => S L (fun i => b c i*r i w)) =
    S L (fun i => (inv (natCast q)*S (Child.enum q) (fun c => b c i))*r i w)
  rw [sumL_swap,← sumL_mul_left]
  exact sumL_congr (fun i _ => by rw [sumL_mul_right,mul_assoc])

private theorem level_add (q n : TreeN) (f g : Word (Child q) → QStar) :
    level q n (fun v => f v+g v) = fun v => level q n f v+level q n g v := by
  induction n generalizing f g with
  | nil => rfl
  | cons c n ih =>
    cases c
    have he : extend q (fun v => f v+g v) = fun v => extend q f v+extend q g v := by
      funext v
      unfold extend average
      rw [sumL_add,left_distrib]
    change level q n (extend q (fun v => f v+g v)) = fun v => level q n (extend q f) v+level q n (extend q g) v
    rw [he,ih]

theorem average_triangular {I : Type} (q : TreeN) (L : List I) (g : I → Child q → QStar)
    (r : I → Word (Child q) → QStar) (h : WordTriangular g r L) (w : Word (Child q)) :
    RationalRegisterLinear.Triangular (fun i => average q (g i)) (fun i n => level q (s n) (r i) w) L := by
  induction L with
  | nil => exact trivial
  | cons i L ih =>
    obtain ⟨hl,b,hb⟩ := h
    let m : I → QStar := fun j => average q (fun c => b c j)
    let a := average q (g i)
    refine ⟨ih hl,⟨m,?_⟩⟩
    have he : extend q (r i) = fun v => a*r i v + WordRead L r m v :=
      funext (mean_residual q L r (r i) (g i) b hb)
    funext n
    change level q (s n) (extend q (r i)) w + -(a*level q (s n) (r i) w) =
      RationalRegisterLinear.read L (fun j k => level q (s k) (r j) w) m n
    rw [he,level_add,level_scale];
    change (a*level q (s n) (r i) w + level q (s n) (WordRead L r m) w) + -(a*level q (s n) (r i) w) = _
    rw [add_comm (a*level q (s n) (r i) w),add_assoc,add_neg_cancel,add_zero,level_read]
    rfl

theorem exact_tail_converges {I : Type} (q : TreeN) (L : List I) (g : I → Child q → QStar)
    (r : I → Word (Child q) → QStar) (h : WordTriangular g r L)
    (hg : ∀ a, InL a (L.map (fun i => average q (g i))) → (𝟙 + -a : QStar) ≠ 𝟘)
    (k : I → QStar) (w : Word (Child q))
    (hz : TreeR.ConvergesTo (fun n => ofQ (level q (s n) (WordRead L r k) w)) 𝟘) :
    TreeR.ConvergesTo (fun n => ofQ (partialSum (fun j => level q (s j) (WordRead L r k) w) n))
      (ofQ (rationalSum (L.map (fun i => average q (g i))) (fun j => level q (s j) (WordRead L r k) w))) := by
  apply summand_decay_gives_exact_sum _ _ hg _ hz
  have hf : (fun n => level q (s n) (WordRead L r k) w) =
      RationalRegisterLinear.read L (fun i n => level q (s n) (r i) w) k :=
    funext (fun n => level_read q (s n) L r k w)
  rw [hf]
  exact RationalRegisterLinear.triangular_filter _ _ L (average_triangular q L g r h w) k

end LocalStar.Rootless.WordRegisterTail
