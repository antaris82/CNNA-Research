import Phase3_0147.LaneGeometry

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

local notation "Node" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "ip" => omegaHaarCompletion_pair
local notation "Z" => omegaHaarCompletion_zero
local notation "zf" => p3daBinaryChild
local notation "four" => TreeN.succ TreeN.one
local notation "QW" => R248Word four
local notation "QCut" => (fun o w => r249Deep o four four w)
local notation "oZ" => (fun z : TreeZ => (OmegaNode.spine z : Node))
local notation "emit" => ([zf,zf] : R248Word TreeN.zero)

def p3slZero : Child (r248Arity four) := ⟨TreeN.zero,TreeN.zero_lt_succ _⟩
def p3slTwo : Child (r248Arity four) :=
  ⟨four, TreeN.lt_succ_of_le (TreeN.le_add four TreeN.one)⟩
def p3slWord : QW := [p3slTwo,p3slZero,p3slZero]
def p3slSeed (z : TreeZ) : H (oZ z) := r249Eval (oZ z) four p3slWord p3slZero

theorem p3sl_seed_unit (z : TreeZ) : ip (oZ z) (p3slSeed z) (p3slSeed z) = 𝟙 :=
  r249_eval_unit _ _ _ _

theorem p3sl_Q_child (o : Node) (w : QW) (a : Child (r248Arity four)) :
    OmegaHaarAnchorLE (QCut o (a::w)) (QCut o w) := by
  refine ⟨TreeN.le_refl _, (omegaSelectedWordReach_iff_image _ _ _ _).mpr ⟨[a],rfl⟩⟩

theorem p3sl_side_fixed (z : TreeZ) : P (oZ z) (QCut (oZ z) p3slWord) (p3slSeed z) = p3slSeed z := by
  unfold p3slSeed r249Eval r249Block
  apply r228_block_fixed_in_ancestor
  · exact r249_amp_balanced _ _
  · exact ⟨TreeN.le_refl _,.origin⟩

theorem p3sl_seed_in_Q (z : TreeZ) :
    P (oZ z) (r249Deep (oZ z) TreeN.zero four emit) (p3slSeed z) = p3slSeed z := by
  change P (oZ z) (QCut (oZ z) [p3slZero,p3slZero]) (p3slSeed z) = _
  have h := p3sl_Q_child (oZ z) [p3slZero,p3slZero] p3slTwo
  change OmegaHaarAnchorLE (QCut (oZ z) p3slWord) (QCut (oZ z) [p3slZero,p3slZero]) at h
  calc
    _ = P (oZ z) (QCut (oZ z) [p3slZero,p3slZero])
      (P (oZ z) (QCut (oZ z) p3slWord) (p3slSeed z)) :=
        congrArg _ (p3sl_side_fixed z).symm
    _ = _ := (omegaHaarCompletion_reminimize_nested_up _ _ _ h _).trans (p3sl_side_fixed z)

theorem p3sl_binary_word_label_lt (w : R248Word TreeN.zero) (a : TreeN)
    (hh : a ∈ ArityEmbedding.wordOmega w) : TreeN.PathLT a four := by
  induction w with
  | nil => cases hh
  | cons c w ih =>
    change a ∈ c.idx :: ArityEmbedding.wordOmega w at hh
    rcases List.mem_cons.mp hh with h | h
    · rw [h]; exact c.lt
    · exact ih h

theorem p3sl_held_side_disjoint (z : TreeZ) :
    R251EdgeDisjoint (r249Deep (oZ z) TreeN.zero TreeN.zero [zf]) (QCut (oZ z) p3slWord) := by
  let root := omegaSelectedWordNode TreeN.zero (oZ z) [zf]
  let a := r249Deep (oZ z) TreeN.zero TreeN.zero [zf]
  let b := QCut (oZ z) p3slWord
  apply r251_disjoint_of_no_reach a b
  · intro h
    obtain ⟨w,hw⟩ := (omegaSelectedWordReach_iff_image _ _ _ _).mp h
    have hh : omegaDescend TreeN.zero root (ArityEmbedding.wordOmega w) =
        omegaDescend TreeN.zero root [four,TreeN.zero] := hw
    have he := omegaDescend_word_injective _ _ _ _ hh
    have hlt := p3sl_binary_word_label_lt w four (by rw [he]; exact List.mem_cons_self)
    exact TreeN.not_lt_of_le (TreeN.le_refl _) hlt
  · intro h
    obtain ⟨w,hw⟩ := (omegaSelectedWordReach_iff_image _ _ _ _).mp h
    change omegaSelectedWordNode TreeN.zero
      (omegaSelectedWordNode TreeN.zero root ([p3slTwo,p3slZero] : QW)) w = root at hw
    rw [← omegaSelectedWordNode_appL] at hw
    have he : appL w ([p3slTwo,p3slZero] : QW) = [] :=
      omegaSelectedWordNode_injective _ _ _ [] hw
    cases (WordAlg.appL_eq_nil_both he).2

theorem p3sl_seed_veto (z : TreeZ) :
    ip (oZ z) (P (oZ z) (r249Deep (oZ z) TreeN.zero four emit) (p3daBinaryMode (oZ z) [zf])) (p3slSeed z) = 𝟘 := by
  rw [omegaHaarCompletion_reminimize_selfAdjoint,p3sl_seed_in_Q]
  have hy : P (oZ z) (r249Deep (oZ z) TreeN.zero TreeN.zero [zf]) (p3daBinaryMode (oZ z) [zf]) =
      p3daBinaryMode (oZ z) [zf] := by
    unfold p3daBinaryMode r249Eval r249Block
    apply r228_block_fixed_in_ancestor
    · exact r249_amp_balanced _ _
    · exact ⟨TreeN.le_refl _,.origin⟩
  rw [← p3sl_side_fixed z,← hy]
  exact omegaHaarCompletion_reminimize_disjoint_pair_zero _ _ _ _ _ (p3sl_held_side_disjoint z)

theorem p3sl_seed_output (z : TreeZ) : p3slOutput z (p3slSeed z) = p3slSeed z :=
  p3sl_output_fixed z _ (p3sl_seed_in_Q z) (p3sl_seed_veto z)


def p3slOne : Child (r248Arity four) :=
  ⟨TreeN.one, TreeN.lt_succ_of_le (TreeN.le_add TreeN.one four)⟩

theorem p3sl_Q_sibling_disjoint (o : Node) (w : QW) (a b : Child (r248Arity four))
    (hne : a ≠ b) : R251EdgeDisjoint (QCut o (a::w)) (QCut o (b::w)) := by
  intro e
  let q := QCut o (a::w)
  rcases r251_reach_or_not q.root e.1 (r248Arity q.b) with hi | hn
  · right
    intro n he
    obtain ⟨u,hu⟩ := (omegaSelectedWordReach_iff_image _ _ _ _).mp hi
    exact r249C_sibling_disjoint o four a b w hne e.1
      ⟨ArityEmbedding.wordOmega u, hu⟩ (r227_cut_parent_in_cone _ _ n e he)
  · exact Or.inl (fun n he => hn (r251_edge_source_reach q e n he))

theorem p3sl_seed_dark_child (z : TreeZ) (a : Child (r248Arity four)) (hne : a ≠ p3slTwo) :
    P (oZ z) (QCut (oZ z) [a,p3slZero,p3slZero]) (p3slSeed z) = Z (oZ z) := by
  have hh := p3sl_Q_sibling_disjoint (oZ z) [p3slZero,p3slZero] a p3slTwo hne
  calc
    _ = P (oZ z) (QCut (oZ z) [a,p3slZero,p3slZero])
      (P (oZ z) (QCut (oZ z) p3slWord) (p3slSeed z)) :=
        congrArg _ (p3sl_side_fixed z).symm
    _ = _ := omegaHaarCompletion_reminimize_disjoint_zero _ _ _ _ hh

theorem p3sl_zero_ne : p3slZero ≠ p3slTwo := by intro h; cases congrArg Child.idx h
theorem p3sl_one_ne : p3slOne ≠ p3slTwo := by intro h; cases congrArg Child.idx h

theorem p3sl_seed_front_zero (z : TreeZ) (n : TreeN) :
    p3frontGlobal (oZ z) (oZ z) four (p3slSeed z) (TreeN.succ n) emit = Z (oZ z) := by
  have hl : P (oZ z) (r249Deep (oZ z) TreeN.zero four (zf::emit)) (p3slSeed z) = Z (oZ z) :=
    p3sl_seed_dark_child z p3slZero p3sl_zero_ne
  have hr : P (oZ z) (r249Deep (oZ z) TreeN.zero four (cnnaBinaryOne::emit)) (p3slSeed z) = Z (oZ z) :=
    p3sl_seed_dark_child z p3slOne p3sl_one_ne
  change omegaHaarCompletion_add (oZ z)
    (p3frontGlobal (oZ z) (oZ z) four (p3slSeed z) n (zf::emit))
    (p3frontGlobal (oZ z) (oZ z) four (p3slSeed z) n (cnnaBinaryOne::emit)) = _
  have hl' := p3pf_absorbs (oZ z) (oZ z) four n (zf::emit) _ ⟨TreeN.le_refl _,.origin⟩ (p3slSeed z)
  have hr' := p3pf_absorbs (oZ z) (oZ z) four n (cnnaBinaryOne::emit) _ ⟨TreeN.le_refl _,.origin⟩ (p3slSeed z)
  dsimp only at hl' hr'
  rw [← hl',← hr',hl,hr]
  have hz1 := p3pf_zero (oZ z) (oZ z) four n (zf::emit)
  have hz2 := p3pf_zero (oZ z) (oZ z) four n (cnnaBinaryOne::emit)
  dsimp only at hz1 hz2
  rw [hz1,hz2,omegaHaarCompletion_add_zero]

theorem p3sl_seed_word_fixed (z : TreeZ) (n : TreeN) :
    p3pfWord (oZ z) (oZ z) four (TreeN.succ n) emit (p3slSeed z) = p3slSeed z := by
  rw [p3pf_word_step]
  unfold p3pfFlip
  dsimp only
  rw [p3sl_seed_front_zero]
  apply omegaHaarCompletion_pair_ext (oZ z)
  intro x
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_zero_right,mul_zero,neg_zero,add_zero]

theorem p3sl_seed_main_binary_orth (z : TreeZ) :
    ip (oZ z) (p3daBinaryMode (oZ z) emit) (p3slSeed z) = 𝟘 := by
  have hh := r228_block_fixed_in_ancestor (oZ z) (r249Base (oZ z) TreeN.zero)
    (r249Deep (oZ z) TreeN.zero TreeN.zero [zf]) emit _
    (r249_amp_balanced TreeN.zero zf)
    ⟨TreeN.le_refl _, (omegaSelectedWordReach_iff_image _ _ _ _).mpr ⟨[zf],rfl⟩⟩
  change P (oZ z) (r249Deep (oZ z) TreeN.zero TreeN.zero [zf]) (p3daBinaryMode (oZ z) emit) = p3daBinaryMode (oZ z) emit at hh
  calc
    _ = ip (oZ z)
      (P (oZ z) (r249Deep (oZ z) TreeN.zero TreeN.zero [zf]) (p3daBinaryMode (oZ z) emit))
      (P (oZ z) (QCut (oZ z) p3slWord) (p3slSeed z)) := by rw [hh,p3sl_side_fixed]
    _ = _ := omegaHaarCompletion_reminimize_disjoint_pair_zero _ _ _ _ _ (p3sl_held_side_disjoint z)

theorem p3sl_seed_converter_fixed (z : TreeZ) : p3cvT (oZ z) emit (p3slSeed z) = p3slSeed z := by
  have ha : p3cvA (oZ z) emit (p3slSeed z) = p3slSeed z := by
    unfold p3cvA
    dsimp only
    rw [p3sl_seed_word_fixed,p3sl_seed_word_fixed,p3sl_seed_word_fixed]
  have hb : p3cvB (oZ z) emit (p3slSeed z) = p3slSeed z := by
    unfold p3cvB
    dsimp only
    have ho := p3sl_seed_word_fixed z TreeN.zero
    change p3pfWord (oZ z) (oZ z) four TreeN.one emit (p3slSeed z) = _ at ho
    rw [ho,p3sl_seed_word_fixed,p3sl_seed_word_fixed]
  apply p3cv_word_passes
  · rw [← ha,p3cv_A_pair,p3sl_seed_main_binary_orth]
  · rw [← hb,p3cv_B_pair,p3sl_seed_main_binary_orth]

theorem p3sl_seed_main_entry_orth (z : TreeZ) :
    ip (oZ z) (p3csEmitted z TreeN.zero) (p3slSeed z) = 𝟘 := by
  change ip (oZ z) (p3cvT (oZ z) emit (p3daBinaryMode (oZ z) emit)) (p3slSeed z) = _
  rw [← p3sl_seed_converter_fixed z,p3cs_T_pair,p3sl_seed_main_binary_orth]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3sl_seed_unit
#print axioms LocalStar.Rootless.p3sl_Q_child
#print axioms LocalStar.Rootless.p3sl_side_fixed
#print axioms LocalStar.Rootless.p3sl_seed_in_Q
#print axioms LocalStar.Rootless.p3sl_binary_word_label_lt
#print axioms LocalStar.Rootless.p3sl_held_side_disjoint
#print axioms LocalStar.Rootless.p3sl_seed_veto
#print axioms LocalStar.Rootless.p3sl_seed_output
#print axioms LocalStar.Rootless.p3sl_Q_sibling_disjoint
#print axioms LocalStar.Rootless.p3sl_seed_dark_child
#print axioms LocalStar.Rootless.p3sl_zero_ne
#print axioms LocalStar.Rootless.p3sl_one_ne
#print axioms LocalStar.Rootless.p3sl_seed_front_zero
#print axioms LocalStar.Rootless.p3sl_seed_word_fixed
#print axioms LocalStar.Rootless.p3sl_seed_main_binary_orth
#print axioms LocalStar.Rootless.p3sl_seed_converter_fixed
#print axioms LocalStar.Rootless.p3sl_seed_main_entry_orth
