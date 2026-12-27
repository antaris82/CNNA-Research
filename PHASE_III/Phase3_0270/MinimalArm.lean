import Phase3_0270.ArmSignal

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperETemporal CNNA.PaperELimit LocalStar.Rootless.PortBridge
namespace CNNA.PaperEPrototype.SingleArm

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "C" => r173RotationCoord
local notation "H" => c109Half
local notation "O" => ffFoilAdjacentCoord o
local notation "M" => r173RotationMul

def probe (i : Bool) (x : F) : C := if i then (-x,O.2) else (O.2,x)

def doubled := O.1+O.1

private theorem scale_probe (i : Bool) (x : F) :
    capacity (probe i x) = H*(x*x + O.2*O.2) := by
  cases i
  · exact congrArg (fun z : F => H*z) (add_comm _ _)
  · change H*(-x*(-x)+O.2*O.2) = _
    rw [neg_mul,mul_neg,neg_neg]

private theorem pos_second : 𝟘 < O.2 := by
  rw [binary_second apparatus.out]
  apply TreeR.mul_pos _ r162SqrtSevenReal_pos
  rw [← ofQ_zero]
  apply TreeR.ofQ_lt_ofQ
  decide +kernel

theorem different_sizes (i : Bool) :
    𝟘 < capacity (probe i 𝟘) ∧ capacity (probe i 𝟘) < capacity (probe i doubled) := by
  have hd : 𝟘 < -doubled := by
    rw [doubled,binary_first,← ofQ_add,← ofQ_neg,← ofQ_zero]
    apply TreeR.ofQ_lt_ofQ
    decide +kernel
  have hp := TreeR.mul_pos hd hd
  rw [neg_mul,mul_neg,neg_neg] at hp
  rw [scale_probe,scale_probe,zero_mul,zero_add]
  refine ⟨TreeR.mul_pos c109_half_pos (TreeR.mul_pos pos_second pos_second),?_⟩
  apply TreeR.mul_lt_mul_of_pos_left c109_half_pos
  have ht := TreeR.add_lt_add_right (O.2*O.2) hp
  rwa [zero_add] at ht

private theorem probe_before (i : Bool) (x : F) : sample i (probe i x) = O.2 := by
  cases i <;> rfl

private theorem probe_after (i : Bool) (x : F) :
    sample i (M O (probe i x)) = O.1*O.2 + -(O.2*x) := by
  cases i
  · rfl
  · change O.2*(-x) + O.1*O.2 = _
    rw [mul_neg,add_comm]

private theorem equal_rows (i : Bool) :
    weightAt i (probe i 𝟘) o = weightAt i (probe i doubled) o ∧
    weightAt i (probe i 𝟘) (s o) = weightAt i (probe i doubled) (s o) := by
  constructor
  · rw [weightAt,weightAt,turn_zero,turn_zero,deposit,deposit,probe_before,probe_before]
  · rw [weightAt,weightAt,turn_succ,turn_succ,turn_zero,turn_zero,deposit,deposit,probe_after,probe_after,
      mul_zero,neg_zero,add_zero,doubled,left_distrib O.2 O.1 O.1,mul_comm O.2 O.1,neg_add,← add_assoc,add_neg_cancel,
      zero_add,neg_mul,mul_neg (O.1*O.2),neg_neg]

theorem two_match (p : N) (i : Bool) (h : TreeN → TreeN) :
    twoRows p (probe i 𝟘) i h o = twoRows p (probe i doubled) i h o := by
  obtain ⟨h0,h1⟩ := equal_rows i
  rw [twoRows,twoRows,row_eq,row_eq,row_eq,row_eq,h0,h1]

theorem two_insufficient (p : N) (i : Bool) (h : TreeN → TreeN) :
    ¬∃ f : C → F, ∀ q : C, 𝟘 < capacity q → f (twoRows p q i h o) = capacity q := by
  rintro ⟨f,hf⟩
  obtain ⟨h0,h1⟩ := different_sizes i
  have he := congrArg f (two_match p i h)
  rw [hf _ h0,hf _ (TreeR.lt_trans h0 h1)] at he
  rw [he] at h1
  exact TreeR.lt_irrefl _ h1

end CNNA.PaperEPrototype.SingleArm
