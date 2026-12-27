import Phase3_0267.WriteCounter

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant
open LocalStar.Rootless.PortBridge LocalStar.Rootless.RegisterExistingComplex
namespace CNNA.PaperETemporal

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "u" => TreeN.one
local notation "g" => apparatus
local notation "mouth" => (ffBufferRead apparatus.node apparatus.arity apparatus.out)
local notation "other" => (ffRecordForeign g u)
private abbrev portRoot : N := (mouth).root
local notation "root" => portRoot

def port (p : N) (x y : F) :=
    omegaHaarSpectralPlane p mouth other (ffFoilAdjacentNormalizer o) (ffLateralOut p g o) x y

theorem actual_port (p : N) (k : TreeN) :
    omegaHaarCompletion_responseIterate p mouth other k (port p 𝟙 𝟘) =
      omegaHaarCompletion_rebase root p (ffFoilAdjacentChart root o apparatus.out (z k).1 (z k).2) := by
  have hc (x y : F) : omegaHaarCompletion_rebase root p
      (ffFoilAdjacentChart root o apparatus.out x y) = port p x y := port_native_chart_rebase p g x y
  rw [hc]
  induction k with
  | nil =>
    have hz : z o = r173RotationOne := phase_power apparatus.out o
    change port p 𝟙 𝟘 = port p (z o).1 (z o).2
    rw [hz]
    rfl
  | cons d k ih =>
    cases d
    change omegaHaarCompletion_responseIterate p mouth other (s k) (port p 𝟙 𝟘) =
      port p (z (s k)).1 (z (s k)).2
    rw [omegaHaarCompletion_responseIterate_succ,ih,advance apparatus.out]
    exact port_native_rotor p g (z k).1 (z k).2

def fineRun (w : TreeN → Quad) : TreeN → TreeN × Quad
  | [] => (o,qconst 𝟘)
  | _::n =>
    let q := fineRun w n
    let r := twoWrites q.2 (portion earlyQ (w n)) (portion lateQ (w n))
    (q.1 + r.1,r.2)

private theorem fine_eq (w : TreeN → Quad)
    (h : ∀ n, refined w n = countStep (CNNA.PaperFNativeBinary.run 𝟘 w n).2 (w n))
    (n : TreeN) : fineRun w n = CNNA.PaperFNativeBinary.run 𝟘 w n := by
  induction n with
  | nil => rfl
  | cons d n ih =>
    cases d
    rw [fineRun,ih]
    have hh := h n
    unfold refined at hh
    rw [hh]
    rfl

theorem fine_history (k : TreeN) :
    fineRun weight k = CNNA.PaperFNativeBinary.run 𝟘 weight k ∧
    fineRun counterWeight k = CNNA.PaperFNativeBinary.run 𝟘 counterWeight k :=
  ⟨fine_eq weight (fun n => (native_refinement apparatus.out n).1) k,
    fine_eq counterWeight (fun n => (native_refinement apparatus.out n).2) k⟩

theorem fine_total (n : TreeN) :
    (fineRun weight (s n)).1 + (fineRun counterWeight (s n)).1 = n := by
  rw [(fine_history _).1,(fine_history _).2]
  exact total_after_zero apparatus.out n

theorem input_binding (p : N) (k : TreeN) :
    let a := (z k).1+(z k).2
    let b := (z k).1 + -(z k).2
    let en := omegaHaarCompletion_energy p (ffDRPSourceOnly p g u a b)
    let w := fresh p g u a b
    𝟘 < en ∧
    omegaRealTwo * square (w false TreeN.two) = en*eval (portion earlyQ (weight k)) ∧
    omegaRealTwo * square (w false (s TreeN.two)) = en*eval (portion lateQ (weight k)) ∧
    omegaRealTwo * square (w true TreeN.two) = en*eval (portion earlyQ (counterWeight k)) ∧
    omegaRealTwo * square (w true (s TreeN.two)) = en*eval (portion lateQ (counterWeight k)) := by
  dsimp only
  rw [portion_eval,portion_eval,portion_eval,portion_eval]
  exact weighted_writes p k

theorem blank_to_empty (p : N) (a b : F) (i : Bool) (k : TreeN) :
    let w := if i then counterWeight else weight
    let t := trace p g u a b i o
    omegaRealTwo * tally t k = eval (fineRun w o).2 := by
  have h : tally (trace p g u a b i o) k = 𝟘 := by
    induction k with
    | nil => rfl
    | cons d k ih =>
      cases d
      have hh : trace p g u a b i o k = 𝟘 := blank p g u rfl a b i k
      change tally (trace p g u a b i o) k + square (trace p g u a b i o k) = 𝟘
      rw [ih,hh,square,zero_mul,add_zero]
  change omegaRealTwo * tally (trace p g u a b i o) k = eval (qconst 𝟘)
  rw [h,mul_zero,eval_const,ofQ_zero]

end CNNA.PaperETemporal
