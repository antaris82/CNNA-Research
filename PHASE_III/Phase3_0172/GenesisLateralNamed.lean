import Phase3_0172.GenesisLateralWindow

open CSR CRing TreeR TOField ListOps
namespace LocalStar.Rootless

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "K" => OmegaHaarNamedEnergyCauchy
local notation "J" => omegaHaarNamedEnergy_class
local notation "B" => omegaHaarCompletion_pair
local notation "D" => omegaHaarCompletion_difference
local notation "E" => r181ResponseEval
local notation "q" => r248Arity
local notation "C" => ffBufferCycle
local notation "W" => ffBufferStep
local notation "M" => ffBufferMode
local notation "st" => r181ResponseStar

def ffNamedEnergyScalar (p : N) (x : K p) : CSeq QStar :=
  let d := omegaPrimitiveTruncation_supData p _ (omegaHaarNamedEnergyLimit_truncation p x)
  CSeq.ofRegular d.u d.isRegular_u

theorem ff_named_energy_scalar (p : N) (x : K p) :
    TreeR.mkR (ffNamedEnergyScalar p x) = omegaHaarCompletion_energy p (J p x) := rfl

def ffNamedPairScalar (p : N) (x y : K p) : CSeq QStar :=
  mulSeq (constSeq omegaHalfQ)
    (addSeq (addSeq (ffNamedEnergyScalar p (omegaHaarNamedSum p x y))
      (negSeq (ffNamedEnergyScalar p x))) (negSeq (ffNamedEnergyScalar p y)))

theorem ff_named_pair_scalar (p : N) (x y : K p) :
    TreeR.mkR (ffNamedPairScalar p x y) = B p (J p x) (J p y) := rfl

def ffNamedDifference (p : N) (x y : K p) : K p :=
  omegaHaarNamedSum p x (omegaHaarNamedNeg p y)

theorem ff_named_difference (p : N) (x y : K p) :
    J p (ffNamedDifference p x y) = D p (J p x) (J p y) := rfl

def ffNamedDyad (p : N) (x y z : K p) : K p :=
  omegaHaarNamedScale p (ffNamedPairScalar p y z) x

theorem ff_named_dyad (p : N) (x y z : K p) :
    J p (ffNamedDyad p x y z) = p3jrDyad p (J p x) (J p y) (J p z) := rfl

def ffNamedBlock (p v : N) (b : TreeN) (i : P3jrIndex b) : K p :=
  omegaHaarNamedEnergyRebase v p (omegaHaarNamedStage_constant v
    (omegaHaarFiniteNamedStage ⟨v,b⟩ (r228BlockPot b i.tail (r249Amplitude b i.head))
      (omegaHaarWordPot_balanced _)))

theorem ff_named_block (p v : N) (b : TreeN) (i : P3jrIndex b) :
    J p (ffNamedBlock p v b i) = M p v b i := rfl

private theorem ff_named_block_unit (p v : N) (b : TreeN) (i : P3jrIndex b) :
    B p (M p v b i) (M p v b i) = 𝟙 := by
  unfold ffBufferMode p3jbBlock
  rw [r252_rebase_pair,r249_eval_unit]

def ffNamedSwap (p v : N) (b : TreeN) (i j : P3jrIndex b) (x : K p) : K p :=
  let d := ffNamedDifference p (ffNamedBlock p v b i) (ffNamedBlock p v b j)
  ffNamedDifference p x (ffNamedDyad p d d x)

theorem ff_named_swap (p v : N) (b : TreeN) (i j : P3jrIndex b) (x : K p) :
    J p (ffNamedSwap p v b i j x) = E p (ffBufferSwap p v b i j) (J p x) := by
  rw [ff_buffer_eval_swap p v b i j _ (ff_named_block_unit p v b i)]
  unfold ffNamedSwap ffJointSwap
  rw [ff_named_difference,ff_named_dyad,ff_named_difference,ff_named_block,ff_named_block]

theorem ff_named_swap_star (p v : N) (b : TreeN) (i j : P3jrIndex b) (x : K p) :
    J p (ffNamedSwap p v b i j x) = E p (st (ffBufferSwap p v b i j)) (J p x) := by
  rw [ff_named_swap]
  apply omegaHaarCompletion_pair_ext p
  intro y
  rw [← r181ResponseStar_pair,ff_buffer_eval_swap p v b i j y (ff_named_block_unit p v b i),
    ff_buffer_eval_swap p v b i j _ (ff_named_block_unit p v b i),ff_joint_swap_selfAdjoint]

def ffNamedCycle (p v : N) (b : TreeN) (a : TreeN → P3jrIndex b) : TreeN → K p → K p
  | [], x => x
  | _::l, x => ffNamedSwap p v b (a o) (a (s l)) (ffNamedCycle p v b a l x)

def ffNamedCycleStar (p v : N) (b : TreeN) (a : TreeN → P3jrIndex b) : TreeN → K p → K p
  | [], x => x
  | _::l, x => ffNamedCycleStar p v b a l (ffNamedSwap p v b (a o) (a (s l)) x)

theorem ff_named_cycle (p v : N) (b : TreeN) (a : TreeN → P3jrIndex b) (l : TreeN) (x : K p) :
    J p (ffNamedCycle p v b a l x) = E p (C p v b a l) (J p x) := by
  induction l with
  | nil => rfl
  | cons h l ih =>
    cases h
    change J p (ffNamedSwap p v b (a o) (a (s l)) (ffNamedCycle p v b a l x)) =
      E p (ffBufferSwap p v b (a o) (a (s l))) (E p (C p v b a l) (J p x))
    rw [ff_named_swap,ih]

theorem ff_named_cycle_star (p v : N) (b : TreeN) (a : TreeN → P3jrIndex b) (l : TreeN) (x : K p) :
    J p (ffNamedCycleStar p v b a l x) = E p (st (C p v b a l)) (J p x) := by
  induction l generalizing x with
  | nil => rfl
  | cons h l ih =>
    cases h
    change J p (ffNamedCycleStar p v b a l (ffNamedSwap p v b (a o) (a (s l)) x)) =
      E p (st (C p v b a l)) (E p (st (ffBufferSwap p v b (a o) (a (s l)))) (J p x))
    rw [ih,ff_named_swap_star]

def ffNamedWindow (p v : N) (b : TreeN) (c d : Child (q b)) (l : TreeN) (x : K p) : K p :=
  ffNamedSwap p v b (ffBufferWord b c o) (ffBufferWord b d l)
    (ffNamedCycle p v b (ffBufferWord b c) l (ffNamedCycleStar p v b (ffBufferWord b d) l x))

def ffNamedWindowStar (p v : N) (b : TreeN) (c d : Child (q b)) (l : TreeN) (x : K p) : K p :=
  ffNamedCycle p v b (ffBufferWord b d) l (ffNamedCycleStar p v b (ffBufferWord b c) l
    (ffNamedSwap p v b (ffBufferWord b c o) (ffBufferWord b d l) x))

theorem ff_named_window (p v : N) (b : TreeN) (c d : Child (q b)) (l : TreeN) (x : K p) :
    J p (ffNamedWindow p v b c d l x) = E p (W p v b c d l) (J p x) := by
  unfold ffNamedWindow
  rw [ff_named_swap,ff_named_cycle,ff_named_cycle_star]
  rfl

theorem ff_named_window_star (p v : N) (b : TreeN) (c d : Child (q b)) (l : TreeN) (x : K p) :
    J p (ffNamedWindowStar p v b c d l x) = E p (st (W p v b c d l)) (J p x) := by
  unfold ffNamedWindowStar
  rw [ff_named_cycle,ff_named_cycle_star,ff_named_swap_star]
  change E p (C p v b (ffBufferWord b d) l) _ =
    E p (st (st (C p v b (ffBufferWord b d) l))) _
  rw [r181ResponseStar_involutive]

structure FFLateralSite where
  z : TreeZ
  height : TreeN
  side : height ≠ o
  address : Word TreeN
  arity : TreeN
  out : Child (q arity)
  inlet : Child (q arity)
  separate : out.idx ≠ inlet.idx

def FFLateralSite.node (g : FFLateralSite) : N :=
  OmegaNode.side g.z g.height g.side g.address

def ffWindowDirection (p : N) (g : FFLateralSite) (reverse : Bool) (l : TreeN) : R181ResponseExpr :=
  let T := W p g.node g.arity g.out g.inlet l
  if reverse then st T else T

def ffNamedDirection (p : N) (g : FFLateralSite) (reverse : Bool) (x : K p) (l : TreeN) : K p :=
  if reverse then ffNamedWindowStar p g.node g.arity g.out g.inlet l x
  else ffNamedWindow p g.node g.arity g.out g.inlet l x

theorem ff_named_direction (p : N) (g : FFLateralSite) (r : Bool) (x : K p) (l : TreeN) :
    J p (ffNamedDirection p g r x l) = E p (ffWindowDirection p g r l) (J p x) := by
  cases r
  · exact ff_named_window p g.node g.arity g.out g.inlet l x
  · exact ff_named_window_star p g.node g.arity g.out g.inlet l x

def ffNamedDirectionMod (p : N) (x : K p) (k : TreeN) : TreeN :=
  ffTailNamedModulus p x (s (s k))

theorem ff_named_direction_cauchy (p : N) (g : FFLateralSite) (r : Bool) (x : K p) :
    OmegaPinnedRealEnergyCauchy (fun l => omegaHaarNamedEnergyLimit p (ffNamedDirection p g r x l))
      (ffNamedDirectionMod p x) := by
  apply (r73_haarCauchy_iff_sqDist p (fun l => J p (ffNamedDirection p g r x l))
    (ffNamedDirectionMod p x)).2
  intro k l m hl hm
  rw [ff_named_direction,ff_named_direction]
  have h := ff_window_named_cauchy_both p x g.z g.height g.side g.address g.arity g.out g.inlet g.separate k l m hl hm
  cases r
  · exact h.1
  · exact h.2

def ffNamedDirectionLimit (p : N) (g : FFLateralSite) (r : Bool) (x : K p) : K p :=
  omegaHaarNamedDiagonal p (ffNamedDirection p g r x) (ffNamedDirectionMod p x)
    (ff_named_direction_cauchy p g r x)

theorem ff_named_direction_limit (p : N) (g : FFLateralSite) (r : Bool) (x : K p) :
    OmegaHaarCompletionConverges p (fun l => E p (ffWindowDirection p g r l) (J p x))
      (J p (ffNamedDirectionLimit p g r x)) := by
  have he : (fun l => J p (ffNamedDirection p g r x l)) =
      fun l => E p (ffWindowDirection p g r l) (J p x) :=
    funext (ff_named_direction p g r x)
  rw [← he]
  exact omegaHaarNamedDiagonal_strong p _ _ (ff_named_direction_cauchy p g r x)

def ffLateralLimit (p : N) (g : FFLateralSite) (r : Bool) : H p → H p :=
  Quotient.lift (fun x => J p (ffNamedDirectionLimit p g r x)) (by
    intro x y he
    have hh := Quotient.sound he
    change J p x = J p y at hh
    have hy := ff_named_direction_limit p g r y
    rw [← hh] at hy
    exact omegaHaarCompletion_limit_unique p _ _ _ (ff_named_direction_limit p g r x) hy)

theorem ff_lateral_limit (p : N) (g : FFLateralSite) (r : Bool) (x : H p) :
    OmegaHaarCompletionConverges p (fun l => E p (ffWindowDirection p g r l) x)
      (ffLateralLimit p g r x) := by
  refine Quotient.inductionOn x ?_
  intro n
  exact ff_named_direction_limit p g r n

local notation "L" => ffLateralLimit
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "P" => omegaHaarCompletion_reminimize
local notation "En" => omegaHaarCompletion_energy
local notation "Sq" => r73HaarSqDist

theorem ff_lateral_limit_add (p : N) (g : FFLateralSite) (r : Bool) (x y : H p) :
    L p g r (A p x y) = A p (L p g r x) (L p g r y) :=
  p3h_limit_add p _ _ _ _ _ _ (ff_lateral_limit p g r x) (ff_lateral_limit p g r y)
    (ff_lateral_limit p g r (A p x y)) (fun l => r181ResponseEval_add p (ffWindowDirection p g r l) x y)

theorem ff_lateral_limit_scale (p : N) (g : FFLateralSite) (r : Bool) (a : TreeR QStar) (x : H p) :
    L p g r (S p a x) = S p a (L p g r x) :=
  p3h_limit_scale p a _ _ _ _ (ff_lateral_limit p g r x)
    (ff_lateral_limit p g r (S p a x)) (fun l => r181ResponseEval_scale p (ffWindowDirection p g r l) a x)

private theorem ff_lateral_stage_energy (p : N) (g : FFLateralSite) (r : Bool) (l : TreeN) (x : H p) :
    En p (E p (ffWindowDirection p g r l) x) = En p x := by
  have hh := ff_window_step_energy p g.node g.arity g.out g.inlet
    (fun h => g.separate (congrArg Child.idx h)) l x
  cases r
  · exact hh.1
  · exact hh.2

theorem ff_lateral_limit_energy (p : N) (g : FFLateralSite) (r : Bool) (x : H p) :
    En p (L p g r x) = En p x := by
  have h := p3g_strong_energy_converges p _ _ (ff_lateral_limit p g r x)
  rw [show (fun l => En p (E p (ffWindowDirection p g r l) x)) = fun _ => En p x from
    funext (fun l => ff_lateral_stage_energy p g r l x)] at h
  exact TreeR.limit_unique h (omegaRealConverges_constant (En p x))

private theorem ff_lateral_sqdist_diag (p : N) (x : H p) : Sq p x x = 𝟘 := by
  have h : D p x x = Z p := (omegaHaarCompletion_difference_zero_iff p x x).2 rfl
  unfold r73HaarSqDist
  rw [h,← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_zero_right]

private theorem ff_lateral_limit_eventually (p : N) (g : FFLateralSite) (r : Bool) (x y : H p)
    (l : TreeN) (h : ∀ m, TreeN.PathLE l m → E p (ffWindowDirection p g r m) x = y) :
    L p g r x = y := by
  apply omegaHaarCompletion_limit_unique p _ _ _ (ff_lateral_limit p g r x)
  apply (r73_haarConverges_iff_sqDist p _ _).2
  intro k
  refine ⟨l,fun m hm => ?_⟩
  rw [h m hm,ff_lateral_sqdist_diag,← TreeR.ofQ_zero]
  exact TreeR.ofQ_le_ofQ (eps_nonneg k)

def ffLateralOut (p : N) (g : FFLateralSite) (j : TreeN) : H p :=
  M p g.node g.arity (ffBufferWord g.arity g.out j)

def ffLateralIn (p : N) (g : FFLateralSite) (j : TreeN) : H p :=
  M p g.node g.arity (ffBufferWord g.arity g.inlet j)

theorem ff_lateral_limit_arrows (p : N) (g : FFLateralSite) (j : TreeN) :
    L p g false (ffLateralIn p g o) = ffLateralOut p g o ∧
    L p g false (ffLateralOut p g j) = ffLateralOut p g (s j) ∧
    L p g false (ffLateralIn p g (s j)) = ffLateralIn p g j ∧
    L p g true (ffLateralOut p g o) = ffLateralIn p g o ∧
    L p g true (ffLateralOut p g (s j)) = ffLateralOut p g j ∧
    L p g true (ffLateralIn p g j) = ffLateralIn p g (s j) := by
  have hh : g.out ≠ g.inlet := fun he => g.separate (congrArg Child.idx he)
  have f (m : TreeN) (hm : TreeN.PathLE (s j) m) :=
    ff_buffer_back_on_arms p g.node g.arity g.out g.inlet hh m j (TreeN.lt_of_succ_le hm)
  exact ⟨ff_lateral_limit_eventually p g false _ _ o
      (fun m _ => ff_buffer_admit p g.node g.arity g.out g.inlet hh m),
    ff_lateral_limit_eventually p g false _ _ (s j)
      (fun m hm => ff_buffer_outgoing p g.node g.arity g.out g.inlet hh m j (TreeN.lt_of_succ_le hm)),
    ff_lateral_limit_eventually p g false _ _ (s j)
      (fun m hm => ff_buffer_incoming p g.node g.arity g.out g.inlet hh m j (TreeN.lt_of_succ_le hm)),
    ff_lateral_limit_eventually p g true _ _ (s j) (fun m hm => (f m hm).2.1),
    ff_lateral_limit_eventually p g true _ _ (s j) (fun m hm => (f m hm).1),
    ff_lateral_limit_eventually p g true _ _ (s j) (fun m hm => (f m hm).2.2)⟩

theorem ff_lateral_limit_record (p : N) (g : FFLateralSite) (j : TreeN) :
    let detector := ffBufferRead g.node g.arity g.out
    let x := ffLateralIn p g o
    let y := cnnaMemory_iter p (L p g false) (s j) x
    P p detector x = Z p ∧ P p detector y = y ∧ En p y = 𝟙 := by
  have hy : cnnaMemory_iter p (L p g false) (s j) (ffLateralIn p g o) = ffLateralOut p g j := by
    induction j with
    | nil => exact (ff_lateral_limit_arrows p g o).1
    | cons h j ih =>
      cases h
      change L p g false (cnnaMemory_iter p (L p g false) (s j) (ffLateralIn p g o)) = _
      rw [ih]
      exact (ff_lateral_limit_arrows p g j).2.1
  dsimp only
  rw [hy]
  refine ⟨ff_buffer_read_cross p g.node g.arity g.out g.inlet g.separate o,
    ff_buffer_read_same p g.node g.arity g.out j,?_⟩
  rw [← omegaHaarCompletion_pair_self]
  exact (ff_buffer_arm_gram p g.node g.arity g.out).1 j

private theorem ff_lateral_eval_difference (p : N) (T : R181ResponseExpr) (x y : H p) :
    E p T (D p x y) = D p (E p T x) (E p T y) := by
  apply omegaHaarCompletion_pair_ext p
  intro k
  have hh := r181ResponseStar_pair p (st T)
  rw [r181ResponseStar_involutive] at hh
  rw [← hh k _,omegaHaarCompletion_pair_difference_right,hh,hh,omegaHaarCompletion_pair_difference_right]

private theorem ff_lateral_stage_sqdist (p : N) (g : FFLateralSite) (r : Bool) (l : TreeN) (x y : H p) :
    Sq p (E p (ffWindowDirection p g r l) x) (E p (ffWindowDirection p g r l) y) = Sq p x y := by
  unfold r73HaarSqDist
  rw [← ff_lateral_eval_difference,ff_lateral_stage_energy]

private theorem ff_lateral_stage_inverse (p : N) (g : FFLateralSite) (r : Bool) (l : TreeN) (x : H p) :
    E p (ffWindowDirection p g (!r) l) (E p (ffWindowDirection p g r l) x) = x := by
  have h := ff_buffer_step_inverse p g.node g.arity g.out g.inlet
    (fun h => g.separate (congrArg Child.idx h)) l x
  cases r
  · exact h.1
  · exact h.2

theorem ff_lateral_limit_inverse (p : N) (g : FFLateralSite) (r : Bool) (x : H p) :
    L p g (!r) (L p g r x) = x := by
  let y := L p g r x
  apply omegaHaarCompletion_limit_unique p _ _ _ (ff_lateral_limit p g (!r) y)
  apply (r73_haarConverges_iff_sqDist p _ _).2
  intro k
  obtain ⟨l,hl⟩ := (r73_haarConverges_iff_sqDist p _ _).1 (ff_lateral_limit p g r x) k
  refine ⟨l,fun m hm => ?_⟩
  let T := ffWindowDirection p g r m
  let R := ffWindowDirection p g (!r) m
  change Sq p x (E p R y) ≤ _
  calc
    Sq p x (E p R y) = Sq p (E p R (E p T x)) (E p R y) := by
      rw [ff_lateral_stage_inverse p g r m x]
    _ = Sq p (E p T x) y := ff_lateral_stage_sqdist p g (!r) m _ _
    _ = Sq p y (E p T x) := p3g_sqdist_symm p _ _
    _ ≤ _ := hl m hm

theorem ff_lateral_limit_inlet_dark_after_entry (p : N) (g : FFLateralSite) (j : TreeN) :
    P p (ffBufferRead g.node g.arity g.inlet)
      (cnnaMemory_iter p (L p g false) (s j) (ffLateralIn p g o)) = Z p := by
  have hy : cnnaMemory_iter p (L p g false) (s j) (ffLateralIn p g o) = ffLateralOut p g j := by
    induction j with
    | nil => exact (ff_lateral_limit_arrows p g o).1
    | cons h j ih =>
      cases h
      change L p g false (cnnaMemory_iter p (L p g false) (s j) (ffLateralIn p g o)) = _
      rw [ih]
      exact (ff_lateral_limit_arrows p g j).2.1
  rw [hy]
  exact ff_buffer_read_cross p g.node g.arity g.inlet g.out (Ne.symm g.separate) j

#print axioms LocalStar.Rootless.ff_named_pair_scalar
#print axioms LocalStar.Rootless.ff_named_dyad
#print axioms LocalStar.Rootless.ff_named_block
#print axioms LocalStar.Rootless.ff_named_window
#print axioms LocalStar.Rootless.ff_named_window_star
#print axioms LocalStar.Rootless.ff_named_direction_cauchy
#print axioms LocalStar.Rootless.ff_named_direction_limit
#print axioms LocalStar.Rootless.ffLateralLimit
#print axioms LocalStar.Rootless.ff_lateral_limit
#print axioms LocalStar.Rootless.ff_lateral_limit_add
#print axioms LocalStar.Rootless.ff_lateral_limit_scale
#print axioms LocalStar.Rootless.ff_lateral_limit_energy
#print axioms LocalStar.Rootless.ff_lateral_limit_arrows
#print axioms LocalStar.Rootless.ff_lateral_limit_record
#print axioms LocalStar.Rootless.ff_lateral_limit_inverse
#print axioms LocalStar.Rootless.ff_lateral_limit_inlet_dark_after_entry

end LocalStar.Rootless
