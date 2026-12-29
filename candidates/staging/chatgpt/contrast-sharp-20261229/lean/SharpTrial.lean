import SharpBinary
import ContrastReadout

open CSR CRing TField TOField LocalStar LocalStar.Rootless

namespace CNNA.Contrast.Sharp

set_option warningAsError true
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

local notation "F" => TreeR QStar
local notation "twoQ" => (𝟙 + 𝟙 : QStar)
local notation "threeQ" => (𝟙 + twoQ)
local notation "fourQ" => (twoQ * twoQ)

def firstEdge : Child (r248Arity TreeN.zero) :=
    ⟨TreeN.zero, TreeN.zero_lt_succ TreeN.one⟩

def binaryWord : TreeN → R248Word TreeN.zero
    | [] => []
    | _ :: m => firstEdge :: binaryWord m

theorem word_depth (m : TreeN) : Word.depth (binaryWord m) = m := by
    induction m with
    | nil => rfl
    | cons a m ih =>
        cases a
        exact congrArg TreeN.succ ih

def probe (base : Trial) (n m : TreeN) : Trial where
    p := base.p
    origin := base.origin
    c := base.c
    b := TreeN.zero
    d := twoPow n
    lt := twoPow_pos n
    edge := firstEdge
    tail := binaryWord m
    u := base.u
    v := base.v
    calibration := base.calibration
    j := base.j
    k := base.k
    n := base.n

theorem probe_depth (base : Trial) (n m : TreeN) :
    (probe base n m).depth = TreeN.succ m :=
    congrArg TreeN.succ (word_depth m)

theorem probe_angle (base : Trial) (n m : TreeN) :
    (probe base n m).angle = angleAt n (TreeN.succ m) :=
    congrArg (r249Lambda TreeN.zero (twoPow n)) (probe_depth base n m)

def parameterError (s t : Trial) : F :=
    SComplex.absR (TreeR.ofQ s.angle + -TreeR.ofQ t.angle)

def readoutError (s t : Trial) : F :=
    SComplex.absR (s.observed + -t.observed)

theorem parameter_eq (s t : Trial) :
    parameterError s t = TreeR.ofQ (abs (s.angle + -t.angle)) := by
    rw [parameterError, ← TreeR.ofQ_neg, ← TreeR.ofQ_add, SComplex.absR_ofQ]

theorem readout_eq (s t : Trial) :
    readoutError s t = TreeR.ofQ (abs (signal s.angle + -signal t.angle)) := by
    rw [readoutError, s.measured, t.measured, ← TreeR.ofQ_neg, ← TreeR.ofQ_add,
        SComplex.absR_ofQ]

theorem readout_nonneg (s t : Trial) : 𝟘 ≤ readoutError s t := by
    rw [readout_eq]
    exact TreeR.ofQ_le_ofQ (abs_nonneg _)

theorem change_bound {u v : F} (h : u ≤ v) (s t : Trial) :
    u * readoutError s t ≤ v * readoutError s t := by
    rw [mul_comm u, mul_comm v]
    exact TreeR.mul_le_mul_of_nonneg_left (readout_nonneg s t) h

theorem best_bound (s t : Trial) :
    parameterError s t ≤ TreeR.ofQ best * readoutError s t := by
    have hu := stability s.angle t.angle s.cap.2 t.cap.2
    have hh := mul_le_mul_of_nonneg_left (le_of_lt (inv_pos four_pos)) hu
    rw [← mul_assoc, inv_mul_cancel' (ne_of_lt four_pos).symm, one_mul,
        ← mul_assoc] at hh
    rw [parameter_eq, readout_eq, ← TreeR.ofQ_mul]
    exact TreeR.ofQ_le_ofQ hh

theorem strict_best (s t : Trial) (h : s.angle ≠ t.angle) :
    parameterError s t < TreeR.ofQ best * readoutError s t := by
    rw [parameter_eq, readout_eq, ← TreeR.ofQ_mul]
    exact TreeR.ofQ_lt_ofQ (strict_bound s.cap.2 t.cap.2 h)

theorem counterexample (base : Trial) (L : F) (h : L < TreeR.ofQ best) :
    ∃ m : TreeN,
        let n := TreeN.succ m
        let s := probe base n m
        let t := probe base n n
        s.angle < t.angle ∧ L * readoutError s t < parameterError s t := by
    obtain ⟨a, hLa, ha⟩ := TreeR.exists_rat_between h
    obtain ⟨m, hm⟩ := scalar_witness (TreeR.lt_of_ofQ_lt ha)
    let n := TreeN.succ m
    let s := probe base n m
    let t := probe base n n
    have hs : s.angle = angleAt n n := probe_angle base n m
    have ht : t.angle = angleAt n (TreeN.succ n) := probe_angle base n n
    refine ⟨m, ?_⟩
    change s.angle < t.angle ∧ L * readoutError s t < parameterError s t
    constructor
    · rw [hs, ht]
      exact next_depth n
    · apply TreeR.lt_of_le_of_lt (change_bound (TreeR.le_of_lt hLa) s t)
      rw [parameter_eq, readout_eq, ← TreeR.ofQ_mul, hs, ht]
      exact TreeR.ofQ_lt_ofQ hm

theorem optimal_iff (base : Trial) (L : F) :
    (∀ s t : Trial, parameterError s t ≤ L * readoutError s t) ↔ TreeR.ofQ best ≤ L := by
    constructor
    · intro h
      apply TreeR.le_of_not_lt
      intro hl
      obtain ⟨m, hm⟩ := counterexample base L hl
      let n := TreeN.succ m
      exact TreeR.not_lt_of_le (h (probe base n m) (probe base n n)) hm.2
    · intro hl s t
      exact TreeR.le_trans (best_bound s t) (change_bound hl s t)

end CNNA.Contrast.Sharp
