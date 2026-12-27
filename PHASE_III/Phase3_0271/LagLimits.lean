import Phase3_0271.LagLengths
import Phase3_0271.LagExperiment
import Phase3_0271.CosUnique

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEPrototype.ReturnStep
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open CNNA.PaperEPrototype CNNA.PaperELagCoding
open CNNA.PaperECarry CNNA.PaperEAngle
open LocalStar.Rootless.PortBridge
open CNNA.PaperELimit CNNA.PaperFOutletLimit
namespace CNNA.PaperELag

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "H" => c109Half
local notation "L" => TreeN.PathLE
local notation "Lt" => TreeN.PathLT
local notation "num" => (TreeR.natR : TreeN → F)

set_option maxHeartbeats 110000
set_option maxRecDepth 1200

def phi := A (qconst threeQuarterQ)
def seven := s (s (s (s (s TreeN.two))))
def C1 := H*(𝟙 + -phi + -beta)
def C2 := H*(num seven*phi + beta + -𝟙)

theorem mean_zero : Mean (event o) 𝟘 :=
  (Mean.const 𝟘).congr (fun k => (zero_lag k).symm)

theorem mean_one : Mean (event u) C1 := by
  have t := ((Mean.const 𝟙).plus (dip_mean o).negate).plus (high_mean u).negate
  have a : Mean (paired (event u)) (𝟙 + -beta + -D u) :=
    t.congr (fun n => (lag_one n).symm)
  rw [add_right_comm,phi_eq] at a
  exact a.unpair (event_bdd _)

theorem times_seven (x : F) : x+x+x+x+x+x+x = num seven*x := by
  rw [seven,next_num,next_num,next_num,next_num,next_num,show TreeN.two=s u from rfl,
    next_num,TreeR.natR_one]
  rw [right_distrib,right_distrib,right_distrib,right_distrib,right_distrib,right_distrib]
  rw [one_mul]

theorem mean_two : Mean (event TreeN.two) C2 := by
  let k := TreeN.two
  let m := s (s k)
  let r := s (s m)
  have a := (high_mean u).plus (high_mean k)
  have b := (a.plus (high_mean (s k))).plus (high_mean m)
  have t := ((b.plus (high_mean (s m))).plus (high_mean r)).plus (high_mean (s r))
  have p := ((t.plus (dip_mean k)).plus (dip_mean r)).plus (dip_mean m).negate
  have v := p.plus (Mean.const (-𝟙))
  rw [times_seven,phi_eq,add_assoc (_+beta) beta (-beta),add_neg_cancel,add_zero] at v
  apply Mean.unpair _ (event_bdd _)
  apply paired_offset _ (event_bdd _)
  apply v.congr
  intro n
  unfold even odd
  have a2 : TreeN.two+n+(TreeN.two+n)=s (s (s (s (n+n)))) := by
    change s (s n) + s (s n) = _
    rw [TreeN.succ_add,TreeN.succ_add,TreeN.add_succ,TreeN.add_succ]
  rw [a2]
  exact (lag_two n).symm

theorem theorem_eight :
    TreeR.ConvergesTo (average (event o)) 𝟘 ∧
    TreeR.ConvergesTo (average (event u)) (H*(𝟙 + -phi + -beta)) ∧
    TreeR.ConvergesTo (average (event TreeN.two)) (H*(num seven*phi + beta + -𝟙)) :=
  ⟨mean_zero.converges,mean_one.converges,mean_two.converges⟩

def measured (m : TreeN → Bool) (n : TreeN) :=
  ofQ (Wired.binv n) * num (countMarks m n)

local notation "N" => OmegaNode o

theorem on_ideal (p : N) (l : TreeN) (x : F) (h : Mean (event l) x)
    (m : TreeN → Bool) (hm : ∀ n, Observed p ideal l n m) :
    TreeR.ConvergesTo (measured m) x := by
  have e : average (event l) = measured m := by
    funext n
    rw [average,measured,total_ideal p l n m (hm n)]
  rw [← e]
  exact h.converges

def closeCount (m : TreeN → Bool) (n : TreeN) (x : F) (k : TreeN) :=
  measured m n ≤ x + ofQ (eps k) ∧ x ≤ measured m n + ofQ (eps k)

theorem finite_realization (p : N) (k : TreeN) :
    ∃ n₀, ∀ n, L n₀ n → ∃ j₀, ∀ j, L j₀ j →
      let q := launch p cubicWindow j
      (∀ l, L l TreeN.two → Observed p q l n (mark l)) ∧
      (∀ m, Observed p q o n m → closeCount m n 𝟘 k) ∧
      (∀ m, Observed p q u n m → closeCount m n C1 k) ∧
      (∀ m, Observed p q TreeN.two n m → closeCount m n C2 k) := by
  obtain ⟨n₀,h₀⟩ := mean_zero.converges k
  obtain ⟨n₁,h₁⟩ := mean_one.converges k
  obtain ⟨n₂,h₂⟩ := mean_two.converges k
  refine ⟨TreeN.maxN n₀ (TreeN.maxN n₁ n₂),fun n hn => ?_⟩
  obtain ⟨K,hK⟩ := finite_cubic p n TreeN.two
  refine ⟨K,fun j hj => ?_⟩
  have t := hK j hj
  have a := TreeN.le_of_maxN_le_right hn
  dsimp only
  refine ⟨?_,fun m hm => ?_,fun m hm => ?_,fun m hm => ?_⟩
  · intro l hl
    exact (t l hl).1
  · have e := ((t o (TreeN.zero_le _)).2 m hm).2
    have r := h₀ n (TreeN.le_of_maxN_le_left hn)
    unfold closeCount measured
    rw [← e]
    exact r
  · have e := ((t u (TreeN.le_succ u)).2 m hm).2
    have r := h₁ n (TreeN.le_of_maxN_le_left a)
    unfold closeCount measured
    rw [← e]
    exact r
  · have e := ((t TreeN.two (TreeN.le_refl _)).2 m hm).2
    have r := h₂ n (TreeN.le_of_maxN_le_right a)
    unfold closeCount measured
    rw [← e]
    exact r

end CNNA.PaperELag
