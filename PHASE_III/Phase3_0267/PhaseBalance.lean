import Phase3_0267.SeedInvariant
import Phase3_0250.CL160NativeSamplingMoment
import Phase3_0267.BornBridge
import Phase3_0267.ExistingComplex

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant
namespace CNNA.PaperETemporal

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "S" => r162SqrtSevenReal
local notation "M" => r173RotationMul
local notation "rot" => ffFoilAdjacentCoord o
local notation "child" => Child (r248Arity o)

def z (n : TreeN) := phasePoint (phaseOrbit n)
def v (n : TreeN) := (M (z n) (z (s n))).1
def residue (n : TreeN) := eval (run 𝟘 weight (s n)).2
def potential (n : TreeN) := v n + S * residue n
def pulse (w : TreeN → Quad) (n : TreeN) :=
    (countStep (run 𝟘 w (s n)).2 (w (s n))).1
def centered (w : TreeN → Quad) (n : TreeN) : F :=
    ofQ (natCast (pulse w n)) + -c109Half

theorem pulse_pair (j : child) (n : TreeN) :
    (pulse weight n = TreeN.one ∧ pulse counterWeight n = o) ∨
    (pulse weight n = o ∧ pulse counterWeight n = TreeN.one) :=
  each_after_zero j n

theorem advance (j : child) (n : TreeN) : z (s n) = M rot (z n) :=
  phaseStep_native j (phaseOrbit n)

theorem retreat (j : child) (n : TreeN) : z n = M (r173RotationInv rot) (z (s n)) := by
  rw [advance j, ← r173Rotation_mul_assoc, r173Rotation_mul_comm _ rot,
    r173Rotation_mul_inv _ (c109_coord_unit o j), r173Rotation_mul_comm, r173Rotation_mul_one]

private theorem harmonic_poly (a q x y : F) :
    (a + -(-q*(y*x+x*y))) + -(a + -(q*(y*x+x*y))) = ((q+q)+(q+q))*(x*y) := by
  let A := PE.var o
  let B := PE.var (s o)
  let X := PE.var (s (s o))
  let Y := PE.var (s (s (s o)))
  exact polyCheck_sound (lookup [a,q,x,y]) (show polyCheck
    ((A + -(-B*(Y*X+X*Y))) + -(A + -(B*(Y*X+X*Y)))) (((B+B)+(B+B))*(X*Y)) = true
    from by decide +kernel)

theorem harmonic_drop (j : child) (n : TreeN) :
    v n + -v (s n) = S * ((z (s n)).1 * (z (s n)).2) := by
  let u := z (s n)
  have hp : v n = (M (r173RotationInv rot) (M u u)).1 := by
    unfold v
    rw [retreat j n,r173Rotation_mul_assoc]
  have hq : v (s n) = (M rot (M u u)).1 := by
    unfold v
    rw [advance j (s n),r173Rotation_mul_comm (z (s n)),r173Rotation_mul_assoc]
  rw [hp,hq]
  change ((rot).1*(M u u).1 + -(-(rot).2*(u.2*u.1+u.1*u.2))) +
    -((rot).1*(M u u).1 + -((rot).2*(u.2*u.1+u.1*u.2))) = _
  rw [harmonic_poly,binary_second j,← right_distrib,← ofQ_add,quarter_double,
    ← right_distrib,← ofQ_add,half_double,ofQ_one,one_mul]

private theorem ledger_poly (a b t r u d h e : F)
    (ha : a + -b = t * e) (hb : d + u = r + (h + e)) :
    t*(d + -h) = (a+t*r) + -(b+t*u) := by
  have hh : d + -h = (r + -u) + e := by
    have hh := congrArg (fun x : F => x + -u) hb
    change d + u + -u = r + (h + e) + -u at hh
    rw [add_assoc,add_neg_cancel,add_zero] at hh
    rw [hh]
    let R := PE.var o
    let U := PE.var (s o)
    let H := PE.var (s (s o))
    let E := PE.var (s (s (s o)))
    exact polyCheck_sound (lookup [r,u,h,e]) (show polyCheck
      ((R+(H+E)+ -U)+ -H) ((R + -U)+E) = true from by decide +kernel)
  rw [hh,left_distrib,← ha,left_distrib,mul_neg,neg_add,add_add_add_comm,
    add_comm (t*r),add_comm (-(t*u))]

theorem single_balance (j : child) (n : TreeN) :
    S * centered weight n = potential n + -potential (s n) := by
  apply ledger_poly _ _ _ _ _ _ _ _ (harmonic_drop j n)
  have h := countStep_ledger (run 𝟘 weight (s n)).2 (weight (s n))
  rw [weight_eval] at h
  exact h

theorem phase_bounds (j : child) (n : TreeN) : v n ≤ 𝟙 ∧ -v n ≤ 𝟙 := by
  have h := PaperFNativeSampling.unit_coord_bounds (M (z n) (z (s n)))
    (r173Rotation_mul_unit _ _ (phase_unit j n) (phase_unit j (s n)))
  exact ⟨h.1,h.2.1⟩

theorem rest_bounds (j : child) (n : TreeN) : 𝟘 ≤ residue n ∧ residue n ≤ 𝟙 :=
  run_bounds 𝟘 weight ⟨TOField.le_refl _,TOField.le_of_lt TOField.zero_lt_one⟩
    (fun m => (weights_bounds j m).1) (s n)

theorem root_gt_two : (𝟙 : F)+𝟙 < S := by
  let t : Quad := (-(𝟙+𝟙),𝟙)
  have h : 𝟘 ≤ eval t := of_decide_eq_true (inst := decideNonneg t) (by decide +kernel)
  have hn : eval t ≠ 𝟘 := by
    intro he
    exact TOField.ne_of_lt (TOField.zero_lt_one (K := QStar)) (eval_injective_zero _ _ he).2.symm
  have hh := TreeR.add_lt_add_right ((𝟙 : F)+𝟙) (eval_strict_pos t h hn)
  rw [add_comm (𝟘 : F),add_comm (eval t)] at hh
  change _ + 𝟘 < _ + (ofQ (-(𝟙+𝟙)) + ofQ 𝟙*S) at hh
  rwa [ofQ_neg,ofQ_add,ofQ_one,one_mul,← add_assoc,add_neg_cancel,zero_add,add_zero] at hh

theorem drop_bound (j : child) (n m : TreeN) :
    potential n + -potential m < S + S := by
  have hr := (rest_bounds j n).2
  have hu := TreeR.neg_le_neg (rest_bounds j m).1
  rw [neg_zero] at hu
  have hd := TreeR.add_le_add hr hu
  rw [add_zero] at hd
  have ht := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt r162SqrtSevenReal_pos) hd
  rw [mul_one,left_distrib,mul_neg] at ht
  have hv := TreeR.add_le_add (phase_bounds j n).1 (phase_bounds j m).2
  unfold potential
  rw [neg_add,add_add_add_comm]
  exact TreeR.lt_of_le_of_lt (TreeR.add_le_add hv ht) (TreeR.add_lt_add_right S root_gt_two)

end CNNA.PaperETemporal
