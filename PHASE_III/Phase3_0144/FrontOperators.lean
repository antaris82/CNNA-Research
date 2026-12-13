import Phase3_0142.FrontShadow
import Phase3_0143.ConcreteOutput
import Phase3_0107.ModeLadder
import RESEARCH_R251_GEOMETRIC_CLASSIFICATION.R251_SectorGeometry

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

local notation "Node" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "WordB" => R248Word TreeN.zero
local notation "P" => omegaHaarCompletion_reminimize
local notation "ip" => omegaHaarCompletion_pair
local notation "ad" => omegaHaarCompletion_add
local notation "sc" => omegaHaarCompletion_scale
local notation "J" => omegaHaarCompletion_rebase
local notation "Zc" => p3daBinaryChild
local notation "Oc" => cnnaBinaryOne

theorem p3eu_front_add (o g : Node) (d n : TreeN) (w : WordB) (x y : H g) :
    p3frontGlobal o g d (ad g x y) n w =
      ad g (p3frontGlobal o g d x n w) (p3frontGlobal o g d y n w) := by
  induction n generalizing w with
  | nil => exact omegaHaarCompletion_reminimize_add g _ x y
  | cons z n ih =>
    cases z
    change ad g (p3frontGlobal o g d (ad g x y) n (Zc::w)) (p3frontGlobal o g d (ad g x y) n (Oc::w)) =
      ad g (ad g (p3frontGlobal o g d x n (Zc::w)) (p3frontGlobal o g d x n (Oc::w)))
        (ad g (p3frontGlobal o g d y n (Zc::w)) (p3frontGlobal o g d y n (Oc::w)))
    rw [ih, ih]
    let A := p3frontGlobal o g d x n (Zc::w)
    let B := p3frontGlobal o g d y n (Zc::w)
    let C := p3frontGlobal o g d x n (Oc::w)
    let D := p3frontGlobal o g d y n (Oc::w)
    change ad g (ad g A B) (ad g C D) = ad g (ad g A C) (ad g B D)
    rw [omegaHaarCompletion_add_assoc g A B (ad g C D), ← omegaHaarCompletion_add_assoc g B C D,
      omegaHaarCompletion_add_comm g B C, omegaHaarCompletion_add_assoc g C B D,
      ← omegaHaarCompletion_add_assoc g A C (ad g B D)]

theorem p3eu_front_scale (o g : Node) (d n : TreeN) (w : WordB) (a : TreeR QStar) (x : H g) :
    p3frontGlobal o g d (sc g a x) n w = sc g a (p3frontGlobal o g d x n w) := by
  induction n generalizing w with
  | nil => exact omegaHaarCompletion_reminimize_scale g _ x a
  | cons z n ih =>
    cases z
    change ad g (p3frontGlobal o g d (sc g a x) n (Zc::w)) (p3frontGlobal o g d (sc g a x) n (Oc::w)) =
      sc g a (ad g (p3frontGlobal o g d x n (Zc::w)) (p3frontGlobal o g d x n (Oc::w)))
    rw [ih, ih, omegaHaarCompletion_scale_add]

theorem p3eu_front_zero (o g : Node) (d n : TreeN) (w : WordB) :
    p3frontGlobal o g d (omegaHaarCompletion_zero g) n w = omegaHaarCompletion_zero g := by
  induction n generalizing w with
  | nil => exact omegaHaarCompletion_reminimize_zero g _
  | cons z n ih =>
    cases z
    rw [p3frontGlobal, ih, ih, omegaHaarCompletion_zero_add]

theorem p3eu_front_symm (o g : Node) (d n : TreeN) (w : WordB) (x y : H g) :
    ip g (p3frontGlobal o g d x n w) y = ip g x (p3frontGlobal o g d y n w) := by
  induction n generalizing w with
  | nil => exact omegaHaarCompletion_reminimize_selfAdjoint g _ x y
  | cons z n ih =>
    cases z
    change ip g (ad g (p3frontGlobal o g d x n (Zc::w)) (p3frontGlobal o g d x n (Oc::w))) y =
      ip g x (ad g (p3frontGlobal o g d y n (Zc::w)) (p3frontGlobal o g d y n (Oc::w)))
    rw [omegaHaarCompletion_pair_add_left, omegaHaarCompletion_pair_add_right, ih, ih]

theorem p3eu_front_child_nested (o : Node) (d : TreeN) (w : WordB) (c : Child (r248Arity TreeN.zero)) :
    OmegaHaarAnchorLE (r249Deep o TreeN.zero d (c::w)) (r249Deep o TreeN.zero d w) := by
  refine ⟨TreeN.le_refl _, (omegaSelectedWordReach_iff_image TreeN.zero _ _ _).mpr ⟨r248WordIncl TreeN.zero d (TreeN.zero_le _) [c], ?_⟩⟩
  change omegaDescend TreeN.zero (omegaSelectedWordNode TreeN.zero o w)
    (ArityEmbedding.wordOmega (r248WordIncl TreeN.zero d (TreeN.zero_le _) [c])) =
      omegaSelectedWordNode TreeN.zero o (c::w)
  rw [r248C_wordOmega_incl]
  exact (omegaSelectedWordNode_appL TreeN.zero o [c] w).symm

theorem p3eu_front_inside (o g : Node) (d n : TreeN) (w : WordB) (a : OmegaHaarAnchorIndex)
    (ha : OmegaHaarAnchorLE (r249Deep o TreeN.zero d w) a) (x : H g) :
    P g a (p3frontGlobal o g d x n w) = p3frontGlobal o g d x n w := by
  induction n generalizing w with
  | nil => exact omegaHaarCompletion_reminimize_nested_up g _ _ ha x
  | cons z n ih =>
    cases z
    have h0 := omegaHaarAnchorLE_trans _ _ _ (p3eu_front_child_nested o d w Zc) ha
    have h1 := omegaHaarAnchorLE_trans _ _ _ (p3eu_front_child_nested o d w Oc) ha
    rw [p3frontGlobal, omegaHaarCompletion_reminimize_add, ih _ h0, ih _ h1]

theorem p3eu_front_absorbs (o g : Node) (d n : TreeN) (w : WordB) (a : OmegaHaarAnchorIndex)
    (ha : OmegaHaarAnchorLE (r249Deep o TreeN.zero d w) a) (x : H g) :
    p3frontGlobal o g d (P g a x) n w = p3frontGlobal o g d x n w := by
  apply omegaHaarCompletion_pair_ext g
  intro y
  rw [← p3eu_front_symm, ← omegaHaarCompletion_reminimize_selfAdjoint,
    p3eu_front_inside o g d n w a ha, p3eu_front_symm]

theorem p3eu_front_siblings_disjoint (o : Node) (d : TreeN) (w : WordB)
    (c f : Child (r248Arity TreeN.zero)) (hne : c ≠ f) :
    R251EdgeDisjoint (r249Deep o TreeN.zero d (c::w)) (r249Deep o TreeN.zero d (f::w)) := by
  intro e
  letI := omegaConeDecidable (omegaSelectedWordNode TreeN.zero o (f::w)) e.1
  by_cases he : OmegaInCone TreeN.zero (omegaSelectedWordNode TreeN.zero o (f::w)) e.1
  · left
    intro n hn
    exact r249C_sibling_disjoint o TreeN.zero c f w hne e.1 (r227_cut_parent_in_cone _ _ _ e hn) he
  · right
    intro n hn
    exact he (r227_cut_parent_in_cone _ _ _ e hn)

theorem p3eu_front_siblings_zero (o g : Node) (d n m : TreeN) (w : WordB)
    (c f : Child (r248Arity TreeN.zero)) (hne : c ≠ f) (x : H g) :
    p3frontGlobal o g d (p3frontGlobal o g d x m (f::w)) n (c::w) = omegaHaarCompletion_zero g := by
  let a := r249Deep o TreeN.zero d (c::w)
  let b := r249Deep o TreeN.zero d (f::w)
  let v := p3frontGlobal o g d x m (f::w)
  have hv : P g b v = v := p3eu_front_inside o g d m (f::w) b (omegaHaarAnchorLE_refl _) x
  have hz : P g a v = omegaHaarCompletion_zero g := by
    calc
      _ = P g a (P g b v) := congrArg (P g a) hv.symm
      _ = _ := omegaHaarCompletion_reminimize_disjoint_zero g a b v (p3eu_front_siblings_disjoint o d w c f hne)
  calc
    _ = p3frontGlobal o g d (P g a v) n (c::w) :=
      (p3eu_front_absorbs o g d n (c::w) a (omegaHaarAnchorLE_refl _) v).symm
    _ = _ := by rw [hz, p3eu_front_zero]

theorem p3eu_front_product_child (o g : Node) (d n m : TreeN) (w : WordB) (x : H g) :
    p3frontGlobal o g d (p3frontGlobal o g d x m (Zc::w)) (UnitChild.only::n) w =
      p3frontGlobal o g d (p3frontGlobal o g d x m (Zc::w)) n (Zc::w) := by
  have hne : Oc ≠ Zc := by intro h; cases h
  rw [p3frontGlobal, p3eu_front_siblings_zero o g d n m w Oc Zc hne, omegaHaarCompletion_add_zero]

theorem p3eu_front_product (o g : Node) (d n m : TreeN) (w : WordB)
    (h : TreeN.PathLE n m) (x : H g) :
    p3frontGlobal o g d (p3frontGlobal o g d x m w) n w = p3frontGlobal o g d x m w := by
  induction n generalizing m w with
  | nil => exact p3eu_front_inside o g d m w _ (omegaHaarAnchorLE_refl _) x
  | cons z n ih =>
    cases z
    cases m with
    | nil => cases h
    | cons t m =>
      cases t
      have hm : TreeN.PathLE n m := by cases h with | succ_le _ _ hh => exact hh
      have hne : Zc ≠ Oc := by intro hh; cases hh
      have hne' : Oc ≠ Zc := Ne.symm hne
      change ad g (p3frontGlobal o g d (ad g (p3frontGlobal o g d x m (Zc::w)) (p3frontGlobal o g d x m (Oc::w))) n (Zc::w))
        (p3frontGlobal o g d (ad g (p3frontGlobal o g d x m (Zc::w)) (p3frontGlobal o g d x m (Oc::w))) n (Oc::w)) =
          ad g (p3frontGlobal o g d x m (Zc::w)) (p3frontGlobal o g d x m (Oc::w))
      rw [p3eu_front_add, p3eu_front_add,
        p3eu_front_siblings_zero o g d n m w Zc Oc hne,
        p3eu_front_siblings_zero o g d n m w Oc Zc hne',
        omegaHaarCompletion_add_zero, omegaHaarCompletion_zero_add,
        ih m (Zc::w) hm, ih m (Oc::w) hm]

theorem p3eu_front_idem (o g : Node) (d n : TreeN) (w : WordB) (x : H g) :
    p3frontGlobal o g d (p3frontGlobal o g d x n w) n w = p3frontGlobal o g d x n w :=
  p3eu_front_product o g d n n w (TreeN.le_refl _) x

theorem p3eu_front_pair_off (o g : Node) (d n : TreeN) (u w : WordB) (hne : u ≠ w) :
    ip g (J o g (p3daBinaryMode o u))
      (p3frontGlobal o g d (J o g (p3daBinaryMode o w)) (TreeN.succ n) w) = 𝟘 := by
  let x := J o g (p3daBinaryMode o u)
  let y := p3frontGlobal o g d (J o g (p3daBinaryMode o w)) (TreeN.succ n) w
  have hx : P g (r249Base o TreeN.zero) x = x := by
    unfold x
    rw [← omegaHaarCompletion_reminimize_rebase, p3da_binary_mode_fixed]
  calc
    _ = ip g (P g (r249Base o TreeN.zero) x) y := congrArg (fun t => ip g t y) hx.symm
    _ = ip g x (P g (r249Base o TreeN.zero) y) := omegaHaarCompletion_reminimize_selfAdjoint g _ _ _
    _ = _ := by
      unfold x y
      rw [p3front_node_global o g d (TreeN.zero_le _) n w,
        omegaHaarCompletion_pair_scale_right, r252_rebase_pair, p3da_binary_mode_orth o u w hne, mul_zero]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3eu_front_add
#print axioms LocalStar.Rootless.p3eu_front_scale
#print axioms LocalStar.Rootless.p3eu_front_zero
#print axioms LocalStar.Rootless.p3eu_front_symm
#print axioms LocalStar.Rootless.p3eu_front_child_nested
#print axioms LocalStar.Rootless.p3eu_front_inside
#print axioms LocalStar.Rootless.p3eu_front_absorbs
#print axioms LocalStar.Rootless.p3eu_front_siblings_disjoint
#print axioms LocalStar.Rootless.p3eu_front_siblings_zero
#print axioms LocalStar.Rootless.p3eu_front_product_child
#print axioms LocalStar.Rootless.p3eu_front_product
#print axioms LocalStar.Rootless.p3eu_front_idem
#print axioms LocalStar.Rootless.p3eu_front_pair_off
