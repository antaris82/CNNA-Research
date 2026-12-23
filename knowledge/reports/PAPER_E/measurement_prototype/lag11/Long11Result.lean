import Cert11Returns
import Long11Sparse
import LagFrame

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEPrototype.ReturnStep
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open CNNA.PaperEPrototype CNNA.PaperELagCoding
open CNNA.PaperECarry CNNA.PaperEAngle
open LocalStar.Rootless.PortBridge
open CNNA.PaperELimit CNNA.PaperFOutletLimit
namespace CNNA.PaperELag.Long

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "H" => c109Half
local notation "p" => D u
local notation "num" => (TreeR.natR : TreeN → F)
set_option maxHeartbeats 130000
set_option maxRecDepth 8192

def C100 := D lag100 + gap
def C752 := D lag752 + D lag752

theorem mean100 : Mean (event lag100) C100 :=
  nearMean (twice twentyFive) cert100.1 (Or.inr ⟨cert100.2,rfl⟩)

theorem mean752 : Mean (event lag752) C752 :=
  nearMean (twice (twice (twice fortySeven))) cert752.1 (Or.inl ⟨cert752.2,rfl⟩)

def armA (i : TreeN) := num (pulse weight i)
def armB (i : TreeN) := num (pulse counterWeight i)

theorem boundedArms : Bdd armA ∧ Bdd armB := by
  have t (i : TreeN) : (𝟘 ≤ armA i ∧ armA i ≤ 𝟙) ∧ (𝟘 ≤ armB i ∧ armB i ≤ 𝟙) := by
    unfold armA armB
    have e := TreeR.le_of_lt (TreeR.zero_lt_one (K:=QStar))
    rcases pulse_pair apparatus.out i with ⟨a,b⟩|⟨a,b⟩ <;>
      rw [a,b,TreeR.natR_one,show num o = 𝟘 from rfl]
    · exact ⟨⟨e,TreeR.le_refl _⟩,TreeR.le_refl _,e⟩
    exact ⟨⟨TreeR.le_refl _,e⟩,e,TreeR.le_refl _⟩
  exact ⟨fun i => (t i).1,fun i => (t i).2⟩

theorem armMeans : Mean armA H ∧ Mean armB H := by
  have t : Mean (paired armA) 𝟙 := by
    have m := (Mean.const 𝟙).plus ((dip_mean o).plus (dip_mean TreeN.two).negate)
    rw [add_neg_cancel,add_zero] at m
    apply m.congr
    intro i
    have cp : armA (s (i+i)) = 𝟙 + -armB (s (i+i)) := complement _ _ (pulse_sum _)
    rw [paired,even,odd,cp]
    unfold armA armB
    have e := even_pulse i
    have v := odd_pulse i
    change num (pulse weight _) = _ at e
    change num (pulse counterWeight _) = _ at v
    rw [e,v,add_left_comm (bit _+bit _) 𝟙,add_comm (bit (cut _)) (bit (dip _)),
      add_sub_add_right]
    rfl
  have a := t.unpair boundedArms.1
  rw [mul_one] at a
  refine ⟨a,?_⟩
  have b := (Mean.const 𝟙).plus a.negate
  have ee : 𝟙 + -H = H := by rw [← c109_half_double,add_assoc,add_neg_cancel,add_zero]
  rw [ee] at b
  apply b.congr
  intro i
  exact (complement _ _ (show armB i + armA i = 𝟙 by rw [add_comm];exact pulse_sum i)).symm

theorem marginals (l : TreeN) :
    Mean armB H ∧ Mean (fun i => armA (i+l)) H := by
  refine ⟨armMeans.2,armMeans.1.replace (K:=num l) ?_⟩
  intro n
  have e : (fun i => armA (i+l)) = (fun i => armA (l+i)) :=
    funext (fun i => congrArg armA (TreeN.add_comm _ _))
  rw [e]
  exact boundary boundedArms.1 _ _

theorem normalization (x : F) : (H*H)*ratio x = x := by
  rw [ratio,right_distrib,right_distrib,one_mul,mul_assoc,half_cancel,half_cancel]

theorem exact_limits :
    TreeR.ConvergesTo (average (event lag100)) C100 ∧
    TreeR.ConvergesTo (average (event lag752)) C752 ∧
    TreeR.ConvergesTo (average (fourFold (event lag100))) (ratio C100) ∧
    TreeR.ConvergesTo (average (fourFold (event lag752))) (ratio C752) :=
  ⟨mean100.converges,mean752.converges,(scaled mean100).converges,(scaled mean752).converges⟩

theorem sparse_limits {e f g : TreeN → Bool} (ez : Mean (flag e) 𝟘)
    (sf : Supported lag100 f e) (sg : Supported lag752 g e) :
    TreeR.ConvergesTo (average (flag f)) C100 ∧
    TreeR.ConvergesTo (average (flag g)) C752 :=
  ⟨(sparseMean sf ez mean100).converges,(sparseMean sg ez mean752).converges⟩

theorem transformed (root : OmegaNode o) (Λ : Frames) (age : Ages)
    (f g : TreeN → Bool)
    (a : ∀ i, f i = true ↔ pairAt root ideal Λ age lag100 i)
    (b : ∀ i, g i = true ↔ pairAt root ideal Λ age lag752 i) :
    TreeR.ConvergesTo (measured f) C100 ∧ TreeR.ConvergesTo (measured g) C752 :=
  ⟨frame_limit root Λ age _ _ mean100 _ a,frame_limit root Λ age _ _ mean752 _ b⟩

end CNNA.PaperELag.Long
