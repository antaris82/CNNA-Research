import Phase3_0187.GenesisDRPSourceCalibration
import RESEARCH_R237_GENESIS_DYNAMICS.R237_HeightResponse
import RESEARCH_R249_GENERAL_BLOCKS.R249_AncestorMatrix

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.CausalRead

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "four" => s (s TreeN.two)

def center (g : FFLateralSite) (b : Bool) (j : TreeN) : N :=
  let L := ffDRPRegisterLane g b
  omegaSelectedWordNode o L.node (ffBufferWord L.arity L.out j).tail

theorem mode_at_center (p : N) (g : FFLateralSite) (b : Bool) (j : TreeN) :
    let L := ffDRPRegisterLane g b
    ffDRPRegisterMode p g b j =
      r248Ancestor p (center g b j) L.arity
        (r249Amplitude L.arity (ffBufferWord L.arity L.out j).head) := by
  let L := ffDRPRegisterLane g b
  let w := ffBufferWord L.arity L.out j
  let A := r249Amplitude L.arity w.head
  have ha := r249_amp_balanced L.arity w.head
  have e : r249Block L.node L.arity w.tail A =
      r248Ancestor L.node (center g b j) L.arity A :=
    (r228_block_reanchor L.node (r249Base L.node L.arity) w.tail A ha).trans
      (r249_ancestor_rebase L.node _ L.arity A ha).symm
  change omegaHaarCompletion_rebase L.node p (r249Block L.node L.arity w.tail A) =
      r248Ancestor p (center g b j) L.arity A
  rw [e,r248Ancestor,omegaHaarCompletion_rebase_comp]
  rfl

theorem centers_start_at_cut (g : FFLateralSite) (b : Bool) :
    center g b o = (ffDRPRegisterCut g b).root := rfl

theorem center_step (g : FFLateralSite) (b : Bool) (j : TreeN) :
    center g b (s j) = omegaStep o (center g b j) o := rfl

theorem read_address (p : N) (g : FFLateralSite) (x : H p) (b : Bool) (j : TreeN) :
    ffDRPRecordCoordinates p g x b j =
      ofQ (eps (K := QStar) TreeN.one) *
        omegaHaarCompletion_pair p (ffDRPRegisterPacket p g b (ffDRPBurstAge j)) x := by
  unfold ffDRPRecordCoordinates
  apply congrArg (fun z => ofQ (eps (K := QStar) TreeN.one) *
      omegaHaarCompletion_pair p (ffDRPRegisterPacket p g b z) x)
  induction j with
  | nil => rfl
  | cons i j ih =>
    cases i
    rw [ffDRPBurstAge,← ih]
    rfl

private theorem to_cut (g : FFLateralSite) (b : Bool) (j : TreeN) :
    omegaParentIter o (center g b j) j = center g b o := by
  induction j with
  | nil => rfl
  | cons i j ih =>
    cases i
    change omegaParentIter o (center g b (s j)) (s j) = _
    rw [center_step,omegaParentIter_step,ih]

private theorem from_cut (g : FFLateralSite) (b : Bool) (j : TreeN) :
    OmegaInCone o (center g b o) (center g b j) := by
  rw [← to_cut g b j]
  exact omegaParentIter_inCone _ _

private theorem to_fork (g : FFLateralSite) (b : Bool) (j : TreeN) :
    omegaParentIter o (center g b j) (s j) = g.node := by
  rw [omegaParentIter_succ,to_cut]
  cases b
  · exact omegaParent_step o g.node TreeN.two
  · exact omegaParent_step o g.node four

private theorem opposite_minimal (g : FFLateralSite) (j k : TreeN) (a : N)
    (hx : OmegaInCone o a (center g false j)) (hy : OmegaInCone o a (center g true k)) :
    OmegaInCone o a g.node := by
  have hnot : ¬ OmegaInCone o (center g false o) (center g true k) :=
    fun h => omega_distinct_child_cones o g.node TreeN.two four (by decide)
      (center g true k) ⟨h,from_cut g true k⟩
  have hn : ¬ OmegaInCone o (center g false o) a :=
    fun h => hnot (omegaConfluentCone_trans _ _ _ h hy)
  cases r191Cone_common_ancestor_comparable _ _ _ hx (from_cut g false j) with
  | inl ha =>
    change OmegaInCone o a (omegaStep o g.node TreeN.two) at ha
    cases omega_inCone_step_back_or_root o a g.node TreeN.two ha with
    | inl h => exact h
    | inr h =>
      have he : center g false o = a := h
      rw [← he] at hy
      exact (hnot hy).elim
  | inr ha => exact (hn ha).elim

theorem opposite_arms (g : FFLateralSite) (j k : TreeN) :
    let x := center g false j
    let y := center g true k
    omegaComputedConfluent x y = g.node ∧
      omegaDownSteps x y = s j ∧ omegaUpSteps x y = s k := by
  let x := center g false j
  let y := center g true k
  let t : OmegaConfluentPath x y :=
    { meet := g.node, leftLength := s j, rightLength := s k
      leftAt := to_fork g false j, rightAt := to_fork g true k
      minimal := opposite_minimal g j k }
  exact ⟨omegaConfluentPath_meet_unique x y (omegaComputedConfluentPath x y) t,
    omegaConfluentPath_lengths_unique x y (omegaComputedConfluentPath x y) t⟩

theorem same_arm (g : FFLateralSite) (b : Bool) (j k : TreeN) :
    let x := center g b j
    let y := center g b (k+j)
    omegaDownSteps x y = o ∧ omegaUpSteps x y = k := by
  let x := center g b j
  let y := center g b (k+j)
  have he : omegaParentIter o (center g b (k+j)) k = center g b j := by
    induction k with
    | nil => rfl
    | cons i k ih =>
      cases i
      change omegaParentIter o (center g b (s k+j)) (s k) = _
      rw [TreeN.succ_add,center_step,omegaParentIter_step,ih]
  let t : OmegaConfluentPath x y :=
    { meet := x, leftLength := o, rightLength := k
      leftAt := rfl, rightAt := he, minimal := fun _ h _ => h }
  exact omegaConfluentPath_lengths_unique x y (omegaComputedConfluentPath x y) t

def defect (x y : N) : TreeZ :=
  let u := omegaHeight o y + -omegaHeight o x
  let v := TreeZ.ofN (omegaComputedDistance x y)
  u*u + -(v*v)

private theorem negative_multiple (j k : TreeN) :
    let z := TreeZ.ofN (s j) * TreeZ.ofN (s k)
    TreeZ.LT (-((z+z)+(z+z))) 𝟘 := by
  dsimp only
  rw [← TreeZ.ofN_mul,← TreeZ.ofN_add,← TreeZ.ofN_add]
  let a := (s j)*(s k)
  have hp := TreeN.mul_pos (TreeN.zero_lt_succ j) (TreeN.zero_lt_succ k)
  have hq := TreeN.add_pos_left (a+a) (TreeN.add_pos_left a hp)
  intro h
  have hh := TreeZ.neg_le_neg h
  rw [neg_neg,neg_zero,← TreeZ.ofN_zero] at hh
  exact TreeZ.ofN_lt_ofN hq hh

theorem opposite_clocks (g : FFLateralSite) (j k : TreeN) :
    let x := center g false j
    let y := center g true k
    let z := TreeZ.ofN (s j) * TreeZ.ofN (s k)
    omegaHeight o y + -omegaHeight o x = TreeZ.ofN k + -TreeZ.ofN j ∧
    omegaComputedDistance x y = s j + s k ∧
    (∀ a, omegaGreenDipoleQuadratic a x y = natCast (s j + s k)) ∧
    defect x y = -((z+z)+(z+z)) ∧ TreeZ.LT (defect x y) 𝟘 := by
  obtain ⟨_,hd,hu⟩ := opposite_arms g j k
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · rw [r237_height_interval,hd,hu]
    change TreeZ.ofN (TreeN.one + k) + -TreeZ.ofN (TreeN.one + j) = _
    rw [TreeZ.ofN_add,TreeZ.ofN_add,neg_add,add_add_add_comm,add_neg_cancel,zero_add]
  · rw [omegaResponseClock_steps,hd,hu]
  · intro a
    rw [omegaResponseClock_green,hd,hu]
  · unfold defect
    rw [r237_height_response_square_defect,hd,hu]
    exact ⟨rfl,negative_multiple j k⟩

theorem same_clocks (g : FFLateralSite) (b : Bool) (j k : TreeN) :
    let x := center g b j
    let y := center g b (k+j)
    omegaHeight o y + -omegaHeight o x = TreeZ.ofN k ∧
    omegaComputedDistance x y = k ∧
    (∀ a, omegaGreenDipoleQuadratic a x y = natCast k) ∧
    defect x y = 𝟘 := by
  obtain ⟨hd,hu⟩ := same_arm g b j k
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · rw [r237_height_interval,hd,hu,TreeZ.ofN_zero,neg_zero,add_zero]
  · rw [omegaResponseClock_steps,hd,hu,TreeN.zero_add]
  · intro a
    rw [omegaResponseClock_green,hd,hu,TreeN.zero_add]
  · unfold defect
    rw [r237_height_response_square_defect,hd,TreeZ.ofN_zero,zero_mul,zero_add,zero_add,neg_zero]

def lead (g : FFLateralSite) (b : Bool) (j : TreeN) : N :=
  center g b (ffDRPBurstAge j)

theorem age_add (j k : TreeN) : ffDRPBurstAge (k+j) = (k+k) + ffDRPBurstAge j := by
  induction k with
  | nil => rfl
  | cons i k ih =>
    cases i
    change ffDRPBurstAge (s k+j) = (s k+s k) + ffDRPBurstAge j
    rw [TreeN.succ_add]
    change s (s (ffDRPBurstAge (k+j))) = _
    rw [ih,TreeN.succ_add,TreeN.add_succ,TreeN.succ_add,TreeN.succ_add]

private theorem older (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (x : H p) (b : Bool) (j n k : TreeN) :
    ffDRPRecordCoordinates p g (ffDRPProtectedRounds p g f x (k+n)) b (k+j) =
    ffDRPRecordCoordinates p g (ffDRPProtectedRounds p g f x n) b j := by
  induction k with
  | nil => rfl
  | cons i k ih =>
    cases i
    change ffDRPRecordCoordinates p g (ffDRPProtectedRounds p g f x (s k+n)) b (s k+j) = _
    rw [TreeN.succ_add,ff_drp_protected_rounds_succ,ff_drp_exact_regional_update p g h]
    exact ih

theorem transport (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (x : H p) (b : Bool) (j n k : TreeN) :
    let u := lead g b j
    let v := lead g b (k+j)
    ffDRPRecordCoordinates p g (ffDRPProtectedRounds p g f x (k+n)) b (k+j) =
      ffDRPRecordCoordinates p g (ffDRPProtectedRounds p g f x n) b j ∧
    omegaHeight o v + -omegaHeight o u = TreeZ.ofN (k+k) ∧
    omegaComputedDistance u v = k+k ∧ defect u v = 𝟘 := by
  refine ⟨older p g h f x b j n k,?_⟩
  dsimp only [lead]
  rw [age_add]
  obtain ⟨hh,hr,_,he⟩ := same_clocks g b (ffDRPBurstAge j) (k+k)
  exact ⟨hh,hr,he⟩

theorem read_after_write (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (x : H p) (b : Bool) (n j : TreeN) :
    ffDRPRecordCoordinates p g (ffDRPProtectedRounds p g f x (j+s n)) b j =
      ffDRPSourceCoordinate p g (ffDRPProtectedRounds p g f x n) b := by
  have e := older p g h f x b o (s n) j
  rw [TreeN.add_zero,ff_drp_protected_rounds_succ,ff_drp_exact_regional_update p g h] at e
  exact e

theorem lag_geometry (g : FFLateralSite) (k j : TreeN) :
    let u := lead g false (j+k)
    let v := lead g true j
    omegaHeight o u = omegaHeight o v + TreeZ.ofN (k+k) ∧
    omegaComputedDistance u v = s (ffDRPBurstAge (j+k)) + s (ffDRPBurstAge j) ∧
    TreeZ.LT (defect u v) 𝟘 := by
    obtain ⟨he,hr,_,_,hd⟩ := opposite_clocks g (ffDRPBurstAge (j+k)) (ffDRPBurstAge j)
    refine ⟨?_,hr,hd⟩
    rw [TreeN.add_comm j k,age_add,TreeZ.ofN_add,neg_add,
        add_comm (-TreeZ.ofN (k+k)),← add_assoc,add_neg_cancel,zero_add] at he
    dsimp only [lead]
    rw [TreeN.add_comm j k,age_add]
    apply CRing.add_left_cancel (a := -omegaHeight o (center g false ((k+k)+ffDRPBurstAge j)))
    rw [neg_add_cancel,← add_assoc,add_comm (-omegaHeight _ _),he,neg_add_cancel]

theorem lag_from_height (g : FFLateralSite) (k j t : TreeN) :
    omegaHeight o (lead g false (j+k)) =
      omegaHeight o (lead g true j) + TreeZ.ofN (t+t) ↔ k = t := by
  rw [(lag_geometry g k j).1]
  constructor
  · intro he
    have hu := TreeZ.ofN_injective (CRing.add_left_cancel he)
    apply TreeN.mul_left_cancel (k := TreeN.two) (TreeN.zero_lt_succ _)
    rw [TreeN.two,TreeN.succ_mul,TreeN.succ_mul,TreeN.one_mul,TreeN.one_mul,hu]
  · intro he
    rw [he]

theorem lag_response_growth (g : FFLateralSite) (k j : TreeN) :
    omegaComputedDistance (lead g false (s j+k)) (lead g true (s j)) =
      four + omegaComputedDistance (lead g false (j+k)) (lead g true j) := by
  rw [(lag_geometry g k (s j)).2.1,(lag_geometry g k j).2.1,TreeN.succ_add]
  change s (s (s (ffDRPBurstAge (j+k)))) + s (s (s (ffDRPBurstAge j))) = _
  rw [TreeN.add_succ,TreeN.add_succ]
  rfl

theorem lag_read (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (x : H p) (n k j : TreeN) :
    let w := ffDRPProtectedRounds p g f x (j+s (k+n))
    let u := lead g false (j+k)
    let v := lead g true j
    ffDRPRecordCoordinates p g w false (j+k) =
      ffDRPSourceCoordinate p g (ffDRPProtectedRounds p g f x n) false ∧
    ffDRPRecordCoordinates p g w true j =
      ffDRPSourceCoordinate p g (ffDRPProtectedRounds p g f x (k+n)) true ∧
    omegaHeight o u = omegaHeight o v + TreeZ.ofN (k+k) ∧
    omegaComputedDistance u v = s (ffDRPBurstAge (j+k)) + s (ffDRPBurstAge j) ∧
    TreeZ.LT (defect u v) 𝟘 := by
  refine ⟨?_,read_after_write p g h f x true (k+n) j,?_⟩
  · rw [← TreeN.add_succ,← TreeN.add_assoc]
    exact read_after_write p g h f x false n (j+k)
  · exact lag_geometry g k j

end LocalStar.Rootless.CausalRead
