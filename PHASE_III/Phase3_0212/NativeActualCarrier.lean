import Phase3_0212.NativeCompositionCore
import RESEARCH_R249_GENERAL_BLOCKS.R249_BlockPairing
-- CL-27 (claim 5552422826914b14a2b3864e80670f31): accepted candidate NativeActualCarrier.lean, body verbatim, intra-candidate imports renamed to Phase3_0212; integrated as native module Phase3_0212.NativeActualCarrier.

open CSR CRing TField TOField TreeR
open LocalStar.Rootless

namespace LocalStar.CNNA27

abbrev NativeTable (b : TreeN) := Child (E (E b)) → QStar

abbrev Balanced (b : TreeN) := {a : NativeTable b // FinSum.sumC (E (E b)) a = 𝟘}

abbrev Augmented (b : TreeN) := QStar × Balanced b

def augmentedAdd {b : TreeN} (x y : Augmented b) : Augmented b :=
  ⟨x.1+y.1, ⟨fun i => x.2.val i+y.2.val i, by
    rw [FinSum.sumC_add (E (E b)) x.2.val y.2.val,x.2.property,y.2.property,zero_add]⟩⟩

def augmentedUnit (b : TreeN) : Augmented b :=
  ⟨𝟙,⟨fun _ => 𝟘,FinSum.sumC_zero _⟩⟩

def actualNativeBlock (o : OmegaNode TreeN.zero) (b : TreeN) (w : R248Word b)
    (x : Balanced b) : R174Vector o :=
  r249Block o b w (omegaFiniteSectorAmplitudeExtend b x.val)

private theorem extended_balance (b : TreeN) (x : Balanced b) :
    FinSum.sumC (r248Arity b) (fun c => omegaFiniteSectorAmplitudeExtend b x.val c.idx) = 𝟘 :=
  (FinSum.sumC_congr (fun c => congrFun (omegaFiniteSectorAmplitudeTable_extend b x.val) c)).trans x.property

theorem actual_native_pair (o : OmegaNode TreeN.zero) (b : TreeN) (w : R248Word b)
    (x y : Balanced b) :
    omegaHaarCompletion_pair o (actualNativeBlock o b w x) (actualNativeBlock o b w y) =
      TreeR.ofQ ((𝟙 + -inv (r249P b))*ChildModule.dot x.val y.val) := by
  unfold actualNativeBlock
  rw [r249_block_pair_same o b w _ _ (extended_balance b x) (extended_balance b y)]
  apply congrArg TreeR.ofQ
  unfold ChildModule.dot
  apply congrArg (fun s : QStar => (𝟙 + -inv (r249P b))*s)
  apply FinSum.sumC_congr
  intro c
  have hx : omegaFiniteSectorAmplitudeExtend b x.val c.idx = x.val c := congrFun (omegaFiniteSectorAmplitudeTable_extend b x.val) c
  have hy : omegaFiniteSectorAmplitudeExtend b y.val c.idx = y.val c := congrFun (omegaFiniteSectorAmplitudeTable_extend b y.val) c
  rw [hx,hy]

theorem actual_native_block_injective (o : OmegaNode TreeN.zero) (b : TreeN) (w : R248Word b) :
    Function.Injective (actualNativeBlock o b w) := by
  intro x y he
  apply Subtype.ext
  funext c
  have hh := congrArg (fun v => omegaHaarCompletion_pair o v (r249Eval o b w c)) he
  unfold actualNativeBlock at hh
  rw [r249_eval_pair o b w c _ (extended_balance b x),
      r249_eval_pair o b w c _ (extended_balance b y)] at hh
  have hx : omegaFiniteSectorAmplitudeExtend b x.val c.idx = x.val c := congrFun (omegaFiniteSectorAmplitudeTable_extend b x.val) c
  have hy : omegaFiniteSectorAmplitudeExtend b y.val c.idx = y.val c := congrFun (omegaFiniteSectorAmplitudeTable_extend b y.val) c
  rw [hx,hy] at hh
  exact TreeR.ofQ_injective hh

def actualNativeNorm (o : OmegaNode TreeN.zero) (b : TreeN) (w : R248Word b)
    (x : Augmented b) : TreeR QStar :=
  TreeR.ofQ (x.1*x.1) +
    omegaHaarCompletion_pair o (actualNativeBlock o b w x.2) (actualNativeBlock o b w x.2)

theorem actual_native_norm (o : OmegaNode TreeN.zero) (b : TreeN) (w : R248Word b)
    (x : Augmented b) :
    actualNativeNorm o b w x =
      TreeR.ofQ (x.1*x.1 + (𝟙 + -inv (r249P b))*ChildModule.dot x.2.val x.2.val) := by
  rw [actualNativeNorm, actual_native_pair, TreeR.ofQ_add]

structure NativeActualComposition (o : OmegaNode TreeN.zero) (b : TreeN) (w : R248Word b) where
  mul : Augmented b → Augmented b → Augmented b
  oneLeft : ∀ x, mul (augmentedUnit b) x = x
  oneRight : ∀ x, mul x (augmentedUnit b) = x
  addLeft : ∀ x y z, mul (augmentedAdd x y) z = augmentedAdd (mul x z) (mul y z)
  addRight : ∀ x y z, mul x (augmentedAdd y z) = augmentedAdd (mul x y) (mul x z)
  multi : ∀ x y, actualNativeNorm o b w (mul x y) = actualNativeNorm o b w x * actualNativeNorm o b w y

structure NativeGramChart (o : OmegaNode TreeN.zero) (b : TreeN) (w : R248Word b) where
  forward : NativeTable b → Augmented b
  backward : Augmented b → NativeTable b
  backward_forward : ∀ x, backward (forward x) = x
  forward_backward : ∀ x, forward (backward x) = x
  unit : forward (basisF (Z (E b))) = augmentedUnit b
  add : ∀ x y, forward (fun i => x i+y i) = augmentedAdd (forward x) (forward y)
  norm : ∀ x, actualNativeNorm o b w (forward x) = TreeR.ofQ (Q (r249M b) x)

theorem native_transport_composition (o : OmegaNode TreeN.zero) (b : TreeN) (w : R248Word b)
    (H : NativeGramChart o b w) (c : NativeActualComposition o b w) :
    Nonempty (Composition (E b) (r249M b)) := by
  let m := fun x y => H.backward (c.mul (H.forward x) (H.forward y))
  have hm : ∀ x y, H.forward (m x y) = c.mul (H.forward x) (H.forward y) :=
    fun x y => H.forward_backward _
  have hinj : ∀ {x y}, H.forward x = H.forward y → x=y := fun e => by
    have hh := congrArg H.backward e
    simpa only [H.backward_forward] using hh
  refine ⟨⟨m,?_,?_,?_,?_,?_⟩⟩
  · intro x
    apply hinj
    rw [hm,H.unit,c.oneLeft]
  · intro x
    apply hinj
    rw [hm,H.unit,c.oneRight]
  · intro x y z
    apply hinj
    rw [hm,H.add,c.addLeft,H.add,hm,hm]
  · intro x y z
    apply hinj
    rw [hm,H.add,c.addRight,H.add,hm,hm]
  · intro x y
    apply TreeR.ofQ_injective
    rw [TreeR.ofQ_mul,← H.norm,← H.norm,← H.norm,hm]
    exact c.multi _ _

end LocalStar.CNNA27
