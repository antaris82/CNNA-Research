import NativeO6ConcurrentDraft

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeSampling CNNA.PaperFO6Seam CNNA.PaperFO6Concurrent
namespace CNNA.PaperFTwoPortBudget
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "X" => ffLateralOut
local notation "U" => cl104U
local notation "a" => cl104A
local notation "q" => cl104Beta

def sq (x : F) : F := x*x

theorem turn (b : TreeN) (d y : F) :
    sq (q b*d+a b*y) + sq (a b*d+ -(q b*y)) = sq d+sq y := by
    let j := PE.var o
    let k := PE.var (s o)
    let l := PE.var (s (s o))
    let t := PE.var (s (s (s o)))
    let h := j*l+k*t
    let v := k*l+ -(j*t)
    have hh : sq (q b*d+a b*y) + sq (a b*d+ -(q b*y)) =
        (q b*q b+a b*a b)*(sq d+sq y) :=
        polyCheck_sound (lookup [q b,a b,d,y]) (show polyCheck
            (h*h+v*v) ((j*j+k*k)*(l*l+t*t)) = true from by decide +kernel)
    rw [hh,cl104_beta_sq,one_mul]

def accum (f : TreeN → F) : TreeN → F
    | [] => sq (f o)
    | _ :: n => accum f n + sq (f (s n))

theorem accum_mono (f : TreeN → F) (n : TreeN) :
    accum f n ≤ accum f (s n) := by
    have hh := TreeR.add_le_add_left (accum f n) (omegaReal_square_nonneg (f (s n)))
    rw [add_zero] at hh
    exact hh

section Pair
variable (p : N) (c : Ports) (b : TreeN)
local notation "g₁" => c.g.first
local notation "g₂" => c.g.second
local notation "U₀" => U p g₁ c.k

def left (z : V p) : F := B p (X p g₁ (s o)) z
def right (z : V p) : F := B p (X p g₂ (s o)) z
def level (z : V p) : F := B p U₀ z

def countA (y : F) (n : TreeN) : F :=
    accum (fun j => left p c (path p c b (start p c y) j)) n

def countB (y : F) (n : TreeN) : F :=
    accum (fun j => right p c (path p c b (start p c y) j)) n

def stored (y : F) (n : TreeN) : F :=
    sq (level p c (path p c b (start p c y) n))

theorem budget_step (z : V p) :
    sq (left p c (run p c b z)) +
        (sq (right p c (run p c b z)) + sq (level p c (run p c b z))) =
    (sq (level p c z) + sq (B p (X p g₁ o) z)) + sq (B p (X p g₂ o) z) := by
    obtain ⟨hl,hr,hd⟩ := step p c b z
    unfold left right level
    rw [hl,hr,hd,turn,← add_assoc,turn]

theorem budget (y : F) (n : TreeN) :
    countA p c b y n + countB p c b y n + stored p c b y n = 𝟙+sq y := by
    induction n with
    | nil =>
        let z := start p c y
        change sq (left p c (run p c b z)) + sq (right p c (run p c b z)) +
            sq (level p c (run p c b z)) = _
        rw [add_assoc,budget_step]
        obtain ⟨_,h,h1,h2,_⟩ := initial_reads p c y
        unfold level z
        rw [h,h1,h2,sq,sq,zero_mul,zero_add,mul_one]
    | cons h n ih =>
        cases h
        let z := path p c b (start p c y) n
        have hx := (future p c b (start p c y) (initial_reads p c y).1 n).2.1
        have hb := budget_step p c b z
        change B p (X p g₁ o) z = 𝟘 ∧ B p (X p g₂ o) z = 𝟘 at hx
        have hz : sq 𝟘 = 𝟘 := zero_mul _
        rw [hx.1,hx.2,hz,add_zero,add_zero] at hb
        change (countA p c b y n + sq (left p c (run p c b z))) +
            (countB p c b y n + sq (right p c (run p c b z))) +
            sq (level p c (run p c b z)) = _
        rw [add_add_add_comm,add_assoc,add_assoc (sq (left p c (run p c b z))),hb]
        exact ih

theorem stopped (n : TreeN) :
    countA p c b (-(a b)) n = sq (a b) ∧ countB p c b (-(a b)) n = 𝟙 := by
    induction n with
    | nil =>
        have hh := phase_stop p c b o
        change sq (left p c (run p c b (start p c (-(a b))))) = _ ∧
            sq (right p c (run p c b (start p c (-(a b))))) = _
        rw [left,right,hh.2.1,hh.2.2.1,sq,sq,neg_mul_neg,mul_one]
        exact ⟨rfl,rfl⟩
    | cons h n ih =>
        cases h
        let z := path p c b (start p c (-(a b))) (s n)
        have hh := (phase_stop p c b n).2.2.2
        change countA p c b (-(a b)) n + sq (left p c z) = _ ∧
            countB p c b (-(a b)) n + sq (right p c z) = _
        have hz : sq 𝟘 = 𝟘 := zero_mul _
        rw [ih.1,ih.2,left,right,hh.1,hh.2,hz,add_zero,add_zero]
        exact ⟨rfl,rfl⟩

theorem gainA (n : TreeN) : sq (a b) < countA p c b (a b) (s n) := by
    induction n with
    | nil =>
        let z := start p c (a b)
        let t := path p c b z (s o)
        have h : left p c t = -(q b*q b*(a b+a b)) := by
            have hh := fresh p c b z (initial_reads p c _).1 o
            change B p (X p g₁ (s o)) (path p c b z (s o)) = _
            rw [hh.1,(split p c b (a b)).2.2,cl104_pow_zero,one_mul,mul_neg,← mul_assoc]
        have ha := native_outlet_amplitude_pos b
        have hp := TreeR.mul_pos (beta_square_positive b) (c109_pos_add (TreeR.le_of_lt ha) ha)
        change sq (a b) < sq (left p c (run p c b z)) + sq (left p c t)
        rw [h,left,(split p c b (a b)).1,sq,sq,neg_mul_neg,add_comm]
        have ht := TreeR.add_lt_add_right (a b*a b) (TreeR.mul_pos hp hp)
        rw [zero_add] at ht
        exact ht
    | cons h n ih =>
        cases h
        exact TreeR.lt_of_lt_of_le ih (accum_mono _ (s n))

theorem tradeoff (n : TreeN) :
    countA p c b (-(a b)) (s n) < countA p c b (a b) (s n) ∧
    countB p c b (a b) (s n) < countB p c b (-(a b)) (s n) := by
    have ha := gainA p c b n
    have hh := budget p c b (a b) (s n)
    have hc : 𝟘 ≤ stored p c b (a b) (s n) := omegaReal_square_nonneg _
    have ht := TreeR.add_lt_add_right (countB p c b (a b) (s n)) ha
    have he := TreeR.add_le_add_left (countA p c b (a b) (s n)+countB p c b (a b) (s n)) hc
    rw [add_zero,hh] at he
    have hu := TreeR.lt_of_lt_of_le ht he
    have hi := TreeR.add_lt_add_right (-(sq (a b))) hu
    rw [add_comm (sq (a b)),add_assoc,add_neg_cancel,add_zero,add_assoc,add_neg_cancel,add_zero] at hi
    rw [(stopped p c b (s n)).1,(stopped p c b (s n)).2]
    exact ⟨ha,hi⟩

end Pair
end CNNA.PaperFTwoPortBudget
