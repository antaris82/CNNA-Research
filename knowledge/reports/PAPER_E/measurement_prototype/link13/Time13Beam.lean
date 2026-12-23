import Clock11Scale

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEFront CNNA.SixArm CNNA.OmegaCellTreeN CNNA.DotDetectorPairTap
open CNNA.PaperEClock CNNA.PaperESpace CNNA.PaperEPadding
namespace CNNA.PaperERadar

local notation "F" => TreeR QStar
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "N" => OmegaNode TreeN.zero
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "C" => r173RotationCoord
local notation "U" => r173RotationOne
local notation "num" => (TreeR.natR : TreeN → F)
local notation "V" => R175Coordinates
local notation "L" => TreeN.PathLE
local notation "lt" => TreeN.PathLT
local notation "Z" => TreeZ.ofN
local notation "portAt" => CNNA.PaperESpace.port
local notation "side" => CNNA.PaperEPadding.mode

set_option maxHeartbeats 600000
set_option maxRecDepth 8192
variable {p : N} (r : Setup p)


def Spot (x : H p) (j : TreeZ) (i : Bool) (a : F) : Prop :=
  side (cell p r.c x j) i = a ∧
  (∀ l, l ≠ j → side (cell p r.c x l) i = 𝟘) ∧
  ∀ l, side (cell p r.c x l) (!i) = 𝟘

def rayMode (i : Bool) (a : F) : C := if i then (a,𝟘) else (𝟘,a)

theorem initial (j : TreeZ) (i : Bool) (a : F) :
    Spot r (atom p r.c j (rayMode i a)) j i a := by
  refine ⟨?_,?_,?_⟩
  · rw [atom_same]; cases i <;> rfl
  · intro l hl
    rw [atom_off p r.c j _ _ hl]; cases i <;> rfl
  intro l
  by_cases h : l = j
  · rw [h,atom_same]; cases i <;> rfl
  rw [atom_off p r.c j _ _ h]; cases i <;> rfl

theorem undo (j : TreeZ) (i : Bool) (n : TreeN) :
    portAt (portAt j i n) (!i) n = j := by
  cases i <;> simp only [CNNA.PaperESpace.port,Bool.not_false,Bool.not_true,Bool.false_eq_true,
    ite_false,ite_true,add_assoc,add_neg_cancel,neg_add_cancel,add_zero]

theorem there (j : TreeZ) (i : Bool) {n m : TreeN} :
    portAt j i n = portAt j i m ↔ n=m := by
  constructor
  · intro h
    cases i
    · change j + -Z n = j + -Z m at h
      have hh := congrArg Neg.neg (CRing.add_left_cancel h)
      rw [neg_neg,neg_neg] at hh
      exact TreeZ.ofN_injective hh
    · exact TreeZ.ofN_injective (CRing.add_left_cancel (show j+Z n = j+Z m from h))
  · intro h; rw [h]

theorem here (j : TreeZ) (i : Bool) (n : TreeN) : portAt j i n = j ↔ n=o := by
  have h : portAt j i o = j := by
    cases i <;> simp only [CNNA.PaperESpace.port,Bool.false_eq_true,ite_false,ite_true,
      TreeZ.ofN_zero,neg_zero,add_zero]
  exact (show portAt j i n = j ↔ portAt j i n = portAt j i o by rw [h]).trans (there _ _)

theorem address (j : TreeZ) (i : Bool) (n m : TreeN) :
    portAt (portAt j i n) i m = portAt j i (n+m) := by
  cases i <;> simp only [CNNA.PaperESpace.port,Bool.false_eq_true,ite_false,ite_true,
    TreeZ.ofN_add,neg_add,add_assoc]

theorem read_field (x : H p) (l : TreeZ) (i : Bool) (n : TreeN) :
    side (cell p r.c (travel r.T x n) l) i = side (cell p r.c x (portAt l (!i) n)) i := by
  cases i
  · have e := congrArg Prod.snd (CNNA.PaperEFront.transport r.hh x l n)
    exact e
  · have e := congrArg Prod.fst (CNNA.PaperEFront.transport r.hh x l n)
    exact e

theorem advance {x : H p} {j : TreeZ} {i : Bool} {a : F}
    (h : Spot r x j i a) (n : TreeN) :
    Spot r (travel r.T x n) (portAt j i n) i a := by
  refine ⟨by rw [read_field,undo,h.1],?_,fun l => (read_field r x l (!i) n).trans (h.2.2 _)⟩
  intro l hl
  rw [read_field]
  apply h.2.1
  intro he
  have e := congrArg (fun z => portAt z i n) he
  have ho := undo l (!i) n
  rw [Bool.not_not] at ho
  exact hl (ho.symm.trans e)

def mirror (j : TreeZ) := gate p r.c 𝟘 quarter j

theorem visible (j : TreeZ) (x : H p) :
    cell p r.c (mirror r j x) j = r173RotationMul quarter (cell p r.c x j) :=
  gate_same p r.c 𝟘 quarter j x

theorem transparent (j : TreeZ) (x : H p) {l : TreeZ} (h : l ≠ j) :
    cell p r.c (mirror r j x) l = cell p r.c x l :=
  gate_off p r.c 𝟘 quarter quarter_unit h x

theorem passes {x : H p} {j l : TreeZ} {i : Bool} {a : F}
    (h : Spot r x j i a) (hj : j ≠ l) : Spot r (mirror r l x) j i a := by
  have all (v : TreeZ) : cell p r.c (mirror r l x) v = cell p r.c x v := by
    by_cases hv : v=l
    · have hp : cell p r.c x l = (𝟘,𝟘) := by
        cases i
        · exact Prod.ext (h.2.2 l) (h.2.1 l (Ne.symm hj))
        · exact Prod.ext (h.2.1 l (Ne.symm hj)) (h.2.2 l)
      rw [hv,visible,hp]
      simp only [quarter,r173RotationMul,mul_zero,neg_zero,zero_add]
    exact transparent r l x hv
  unfold Spot
  simp only [all]
  exact h

def reversed (i : Bool) (a : F) := if i then a else -a

theorem bounces {x : H p} {j : TreeZ} {i : Bool} {a : F}
    (h : Spot r x j i a) : Spot r (mirror r j x) j (!i) (reversed i a) := by
  have e : cell p r.c (mirror r j x) j = rayMode (!i) (reversed i a) := by
    have hh : cell p r.c x j = rayMode i a := by
      cases i
      · exact Prod.ext (h.2.2 j) h.1
      · exact Prod.ext h.1 (h.2.2 j)
    rw [visible,hh]
    cases i <;> simp only [quarter,rayMode,reversed,r173RotationMul,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,ite_true,ite_false,zero_mul,one_mul,neg_zero,zero_add,add_zero]
  refine ⟨by rw [e];cases i <;> rfl,?_,?_⟩
  · intro v hv; rw [transparent r j x hv,h.2.2]
  intro v
  by_cases hv : v=j
  · rw [hv,e]; cases i <;> rfl
  rw [transparent r j x hv,Bool.not_not,h.2.1 _ hv]

end CNNA.PaperERadar
