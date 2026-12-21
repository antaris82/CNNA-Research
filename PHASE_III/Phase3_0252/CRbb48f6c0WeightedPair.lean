import Phase3_0252.CRbb48f6c0FeedbackLaw
import Phase3_0252.CRbb48f6c0LoopCharacters

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent CNNA.PairedRadiation CNNA.EmissionBalance
open CNNA.FeedbackLaw CNNA.PaperFNativeSampling
namespace CNNA.WeightedPair

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "K" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "M" => r173RotationMul
local notation "P" => r240Powers
local notation "Seq" => TreeN → Bool
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable (p : N) (c : Ports) (b : TreeN)
local notation "U" => cl104U p c.g.first c.k
local notation "a" => cl104A b
local notation "q" => cl104Beta b

def shape (d : Bool) : C := if d then (a*q,q) else (q,a*q)
def mode (hand : Bool) (v : C) : C := if hand then r173RotationInv v else v
def ratio (z : C) : C := M (creal (a*a)) z
def numer (z : C) (hand d e : Bool) : C :=
    cadd (mode hand (shape b d)) (M (ratio b z) (mode hand (shape b e)))

def sample (d : Seq) (k : TreeN) : C := atOut p c (orbit p c b d U (s k)) o
def term (z : C) (hand : Bool) (d : Seq) (k : TreeN) : C :=
    M (P z k) (mode hand (sample p c b d k))

def finite (z : C) (hand weak first : Bool) (n : TreeN) : C :=
    csum (omegaChildPrefix (n+n)) (term p c b z hand (orders weak first))

theorem sample_eq (d : Seq) (k : TreeN) :
    sample p c b d k = M (creal (cl104Pow (a*a) k)) (shape b (d k)) := by
    have hh := history p c b d U (bank_clean p c) (bank_empty p c) k
    change atOut p c (applyOrder p c b (d k) (orbit p c b d U k)) o = _
    rw [creal_scale]
    cases hd : d k with
    | false =>
        dsimp only [applyOrder]
        rw [(forward p c b _ hh.2.1).1,hh.2.2,cl104_gUU,mul_one]
        change (q*_,a*(q*_)) = (_, _)
        rw [mul_comm q, mul_left_comm a]
        rfl
    | true =>
        dsimp only [applyOrder]
        rw [(backward p c b _ hh.2.1).1,hh.2.2,cl104_gUU,mul_one]
        change (a*(q*_),q*_) = (_, _)
        rw [mul_comm q, mul_left_comm a]
        rfl

theorem scalar (hand : Bool) (u : K) (v : C) :
    mode hand (M (creal u) v) = M (creal u) (mode hand v) := by
    rw [creal_scale,creal_scale]
    cases hand with
    | false => rfl
    | true =>
        change (u*v.1,-(u*v.2)) = (u*v.1,u*(-v.2))
        rw [mul_neg]

theorem term_eq (z : C) (hand : Bool) (d : Seq) (k : TreeN) :
    term p c b z hand d k = M (P (ratio b z) k) (mode hand (shape b (d k))) := by
    rw [term,sample_eq,scalar,ratio,power_mul,power_real,← r173Rotation_mul_assoc,
        r173Rotation_mul_comm (P z k)]

theorem even_bit (weak first : Bool) (n : TreeN) :
    orders weak first (n+n) = first := by
    induction n with
    | nil => rfl
    | cons h n ih =>
        cases h
        change orders weak first (s n + s n) = _
        rw [TreeN.succ_add,TreeN.add_succ]
        exact (flip_twice weak _).trans ih

theorem odd_bit (weak first : Bool) (n : TreeN) :
    orders weak first (s (n+n)) = follow weak first :=
    congrArg (follow weak) (even_bit weak first n)

theorem power_double (x : C) (n : TreeN) : P x (n+n) = P (csq x) n := by
    induction n with
    | nil => rfl
    | cons h n ih =>
        cases h
        change P x (s n+s n) = P (csq x) (s n)
        rw [TreeN.succ_add,TreeN.add_succ,r240_power_succ,r240_power_succ,ih,
            ← r173Rotation_mul_assoc,r240_power_succ,csq]

theorem block (z : C) (hand weak first : Bool) (n : TreeN) :
    let f := term p c b z hand (orders weak first)
    cadd (f (n+n)) (f (s (n+n))) =
        M (numer b z hand first (follow weak first)) (P (csq (ratio b z)) n) := by
    dsimp only
    rw [term_eq,term_eq,even_bit,odd_bit,r240_power_succ,power_double,numer,
        r173Rotation_mul_comm (cadd _ _),cmul_add,← r173Rotation_mul_assoc,
        r173Rotation_mul_comm (ratio b z)]

theorem group_two (f : TreeN → C) (n : TreeN) :
    csum (omegaChildPrefix (n+n)) f =
        csum (omegaChildPrefix n) (fun j => cadd (f (j+j)) (f (s (j+j)))) := by
    induction n with
    | nil => rfl
    | cons h n ih =>
        cases h
        change csum (omegaChildPrefix (s n+s n)) f = _
        rw [TreeN.succ_add,TreeN.add_succ]
        change cadd (f (s (n+n))) (cadd (f (n+n)) (csum (omegaChildPrefix (n+n)) f)) =
            cadd (cadd (f (n+n)) (f (s (n+n))))
                (csum (omegaChildPrefix n) (fun j => cadd (f (j+j)) (f (s (j+j)))))
        rw [ih]
        apply Prod.ext <;> dsimp only [cadd,c106Add] <;> rw [← add_assoc]
        · rw [add_comm (f (s (n+n))).1]
        · rw [add_comm (f (s (n+n))).2]

theorem factor (z : C) (hand weak first : Bool) (n : TreeN) :
    finite p c b z hand weak first n =
        M (numer b z hand first (follow weak first)) (sumPower (csq (ratio b z)) n) := by
    rw [finite,group_two,sumPower,← csum_mul_left]
    exact csum_congr _ _ _ (block p c b z hand weak first)


open CNNA.LoopCharacters

def addPlane (u v : Plane) : Plane := (cadd u.1 v.1,cadd u.2 v.2)

def sumPlane (L : List TreeN) (f : TreeN → Plane) : Plane :=
    (csum L (fun k => (f k).1),csum L (fun k => (f k).2))

def transform (z : C) (d : Seq) (m : TreeN) : Plane :=
    sumPlane (omegaChildPrefix m) (fun k => times (P z k) (sample p c b d k,czero))

theorem channels_add (u v : Plane) :
    channels (addPlane u v) = addPlane (channels u) (channels v) := by
    apply Prod.ext <;> apply Prod.ext <;>
        simp only [channels,addPlane,cadd,c106Add,neg_add] <;> rw [add_add_add_comm]

theorem channels_sum (L : List TreeN) (f : TreeN → Plane) :
    channels (sumPlane L f) = sumPlane L (fun k => channels (f k)) := by
    induction L with
    | nil =>
        change channels (czero,czero) = (czero,czero)
        simp only [channels,czero,neg_zero,add_zero]
    | cons h t ih =>
        change channels (addPlane (f h) (sumPlane t f)) =
            addPlane (channels (f h)) (sumPlane t (fun k => channels (f k)))
        rw [channels_add,ih]

theorem channels_real (v : C) :
    channels (v,czero) = (mode false v,mode true v) := by
    change channels (v,czero) = (v,r173RotationInv v)
    simp only [channels,czero,r173RotationInv,neg_zero,add_zero,zero_add]

theorem channels_transform (z : C) (d : Seq) (m : TreeN) :
    channels (transform p c b z d m) =
        (csum (omegaChildPrefix m) (term p c b z false d),
         csum (omegaChildPrefix m) (term p c b z true d)) := by
    rw [transform,channels_sum]
    simp only [sumPlane,channels_times,channels_real]
    rfl

theorem finite_channels (z : C) (weak first : Bool) (n : TreeN) :
    channels (transform p c b z (orders weak first) (n+n)) =
        (finite p c b z false weak first n,finite p c b z true weak first n) :=
    channels_transform p c b z (orders weak first) (n+n)

theorem odd_window (z : C) (hand weak first : Bool) (n : TreeN) :
    csum (omegaChildPrefix (s (n+n))) (term p c b z hand (orders weak first)) =
        cadd (M (P (csq (ratio b z)) n) (mode hand (shape b first)))
            (finite p c b z hand weak first n) := by
    change cadd (term p c b z hand (orders weak first) (n+n))
        (finite p c b z hand weak first n) = _
    rw [term_eq,even_bit,power_double]

theorem feedback_transform (z : C) (weak : Bool) (d : Seq)
    (hd : follows p c b weak U d) (n : TreeN) :
    let part := fun hand => M (numer b z hand (d o) (follow weak (d o)))
        (sumPower (csq (ratio b z)) n)
    channels (transform p c b z d (n+n)) = (part false,part true) := by
    have e : d = orders weak (d o) := funext
        (FeedbackLaw.unique p c b weak (d o) d U (bank_clean p c) (bank_empty p c)
            (bank_positive p c) rfl hd)
    exact (congrArg (fun r => channels (transform p c b z r (n+n))) e).trans
        ((finite_channels p c b z weak (d o) n).trans
            (Prod.ext (factor p c b z false weak (d o) n) (factor p c b z true weak (d o) n)))

end CNNA.WeightedPair
