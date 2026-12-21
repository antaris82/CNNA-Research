import Phase3_0258.CL239GlobalConflict
import Rootless_Global.G406RealFiniteNames

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.SharedRowDiscrepancy
open Frontier MaskLimit OtherRoot SignMask

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "E" => OmegaOrientedEdge o
local notation "P" => omegaHaarCompletion_reminimize
local notation "Q" => r249Base
local notation "C" => r164EdgeCoord
local notation "T" => GlobalConflict.cube
local notation "D" => GlobalConflict.delta
local notation "F" => TreeR QStar
local notation "L" => TreeN.PathLE
local notation "r" => (ofQ omegaHalfQ)
local notation "t" => omegaRealTwo
local notation "conv" => OmegaHaarCompletionConverges

variable (p : N) (b m l : TreeN → TreeN) (X : TreeN → H p) (x : H p)

def upperRead (n : TreeN) (e : E) : F :=
  C p (P p (Q e.fst (m n))
    (T p (omegaParent o e.fst) (b n) (m n) (X n))) e

def childTriple (n : TreeN) (e : E) : F :=
  C p (P p (Q e.fst (m n)) (T p e.fst (m n) (l n) (X n))) e

def childDoubleTriple (n : TreeN) (e : E) : F :=
  C p (P p (Q e.fst (m n)) (T p e.fst (m n) (l n) (T p e.fst (m n) (l n) (X n)))) e

private theorem parent_distinct (v : N) : omegaParent o v ≠ v := by
  intro he
  have ht := omegaStep_parent o v
  rw [he] at ht
  exact omega_step_ne_self o v _ ht

theorem signs_on_same_row (hb : Growing b) (hm : ∀ n, L (b n) (m n))
    (hl : ∀ n, L (m n) (l n)) (hx : conv p X x) (v : N) (c : TreeN) :
    TreeR.ConvergesTo (fun n => upperRead p b m X n (v,c)) (C p x (v,c)) ∧
    TreeR.ConvergesTo (fun n => childTriple p m l X n (v,c)) (-C p x (v,c)) ∧
    TreeR.ConvergesTo (fun n => childDoubleTriple p m l X n (v,c)) (C p x (v,c)) := by
  have mg := GlobalConflict.second_grows b m hb hm
  have hu := GlobalConflict.read p (omegaParent o v) v b m m hb mg hm X x hx c
  have hc := GlobalConflict.read p v v m l m mg mg hl X x hx c
  have hh := GlobalConflict.cube_limit p v m l mg hl X x hx
  have hd := GlobalConflict.read p v v m l m mg mg hl _ _ hh c
  have hs : row v v = true := decide_eq_true rfl
  rw [sign,ite_eq_right (show ¬ row (omegaParent o v) v = true from
    fun h => parent_distinct v (of_decide_eq_true h))] at hu
  rw [hs,sign,ite_eq_left rfl] at hc
  rw [coord] at hd
  change TreeR.ConvergesTo _ (sign (row v v) (sign (row v v) _)) at hd
  rw [hs,sign,sign,ite_eq_left rfl,ite_eq_left rfl,neg_neg] at hd
  exact ⟨hu,hc,hd⟩

private theorem half_twice (q : F) : r * (t * q) = q := by
  rw [omegaRealTwo_mul_eq_add,left_distrib,← right_distrib,MeanResponse.half_sum,one_mul]

def halfSquare (d : F) : F := (r * d) * (r * d)

def tripleCost (es : List E) (n : TreeN) : F :=
  SComplex.sumRL es (fun e => halfSquare (upperRead p b m X n e + -childTriple p m l X n e))

def doubleTripleCost (es : List E) (n : TreeN) : F :=
  SComplex.sumRL es
    (fun e => halfSquare (upperRead p b m X n e + -childDoubleTriple p m l X n e))

theorem finite_triple_cost (hb : Growing b) (hm : ∀ n, L (b n) (m n))
    (hl : ∀ n, L (m n) (l n)) (hx : conv p X x) (es : List E) :
    TreeR.ConvergesTo (tripleCost p b m l X es)
      (SComplex.sumRL es (fun e => C p x e * C p x e)) := by
  apply omegaRealListSum_converges
  rintro ⟨v,c⟩ _
  have hd := GlobalConflict.limit p b m l X x hb hm hl hx v c
  have hc := TreeR.converges_mul (omegaRealConverges_constant r) hd
  rw [half_twice] at hc
  exact TreeR.converges_mul hc hc

private theorem finite_zero (es : List E) : SComplex.sumRL es (fun _ => (𝟘 : F)) = 𝟘 := by
  induction es with
  | nil => rfl
  | cons e es ih => rw [SComplex.sumRL_cons,ih,add_zero]

theorem finite_double_triple_cost (hb : Growing b) (hm : ∀ n, L (b n) (m n))
    (hl : ∀ n, L (m n) (l n)) (hx : conv p X x) (es : List E) :
    TreeR.ConvergesTo (doubleTripleCost p b m l X es) 𝟘 := by
  rw [← finite_zero es]
  apply omegaRealListSum_converges
  rintro ⟨v,c⟩ _
  have hz := GlobalConflict.doubled_child p b m l X x hb hm hl hx v c
  have hc := TreeR.converges_mul (omegaRealConverges_constant r) hz
  rw [mul_zero] at hc
  have hq := TreeR.converges_mul hc hc
  rw [zero_mul] at hq
  exact hq

theorem common_limit_readings_iff (hb : Growing b) (hm : ∀ n, L (b n) (m n))
    (hl : ∀ n, L (m n) (l n)) (hx : conv p X x) (Y : TreeN → H p) (y : H p)
    (hy : conv p Y y) :
    (∀ v c, ∃ d : F,
      TreeR.ConvergesTo (fun n => D p v (b n) (m n) (l n) (X n) c) d ∧
      TreeR.ConvergesTo (fun n => D p v (b n) (m n) (l n) (Y n) c) d) ↔ x = y := by
  constructor
  · intro h
    apply r164EdgeCoord_ext p
    rintro ⟨v,c⟩
    obtain ⟨d,hX,hY⟩ := h v c
    have hu := TreeR.limit_unique (GlobalConflict.limit p b m l X x hb hm hl hx v c) hX
    have hv := TreeR.limit_unique (GlobalConflict.limit p b m l Y y hb hm hl hy v c) hY
    have he := congrArg (fun f : F => r * f) (hu.trans hv.symm)
    change r * (t * C p x (v,c)) = r * (t * C p y (v,c)) at he
    rw [half_twice,half_twice] at he
    exact he
  · rintro rfl v c
    exact ⟨t * C p x (v,c),GlobalConflict.limit p b m l X x hb hm hl hx v c,
      GlobalConflict.limit p b m l Y x hb hm hl hy v c⟩

end LocalStar.Rootless.SharedRowDiscrepancy
