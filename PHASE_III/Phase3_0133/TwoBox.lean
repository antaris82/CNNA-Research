import Phase3_0133.BoxWrite
import Phase3_0118.RegionalAccess

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "R" => omegaHaarCompletion_reflection
local notation "N" => omegaHaarCompletion_neg
local notation "Z" => omegaHaarCompletion_zero
local notation "E" => omegaHaarCompletion_energy
local notation "J" => omegaHaarCompletion_rebase
local notation "d" => (fun t => r249Deep t TreeN.zero TreeN.one [cnnaBinaryOne])
local notation "k" => (fun t w => r249Deep t TreeN.zero TreeN.zero w)
local notation "m" => (fun t => r249Base t TreeN.one)

def p3dotBoxAt (g t : OmegaNode TreeN.zero) (x : H g) : H g :=
  R g (d t) (R g (k t []) (R g (k t [p3daBinaryChild]) (R g (k t [cnnaBinaryOne]) x)))

def p3dotBoxSeed (g t : OmegaNode TreeN.zero) : H g := J t g (p3dotBoxBlank t)

private theorem childIn (t : OmegaNode TreeN.zero) (c : Child (r248Arity TreeN.zero))
    (p : TreeN) (hp : TreeN.PathLE p TreeN.one) :
    OmegaHaarAnchorLE (r249Deep t TreeN.zero p [c]) (m t) :=
  ⟨hp, OmegaSelectedWordReach.next t OmegaSelectedWordReach.origin
    (omegaHaarStageChildIncl TreeN.zero TreeN.one (TreeN.zero_le _) c)⟩

private theorem macroRoot (t : OmegaNode TreeN.zero) : OmegaHaarAnchorLE (k t []) (m t) :=
  ⟨TreeN.zero_le _, OmegaSelectedWordReach.origin⟩

theorem p3dot_box_at_rebase (g t : OmegaNode TreeN.zero) (x : H t) :
    p3dotBoxAt g t (J t g x) = J t g (p3dotBoxStep t x) := by
  rw [p3dot_box_word]
  unfold p3dotBoxAt
  simp only [omegaHaarCompletion_reflection_rebase]

theorem p3dot_box_at_seed_blank (g t : OmegaNode TreeN.zero) :
    P g (d t) (p3dotBoxSeed g t) = Z g := by
  unfold p3dotBoxSeed
  rw [← omegaHaarCompletion_reminimize_rebase, p3dot_box_blank, r252_rebase_zero]

theorem p3dot_box_at_seed_fixed (g t : OmegaNode TreeN.zero) :
    P g (m t) (p3dotBoxSeed g t) = p3dotBoxSeed g t := by
  unfold p3dotBoxSeed
  rw [← omegaHaarCompletion_reminimize_rebase]
  apply congrArg (J t g)
  have he : P t (m t) (p3daBinaryMode t []) = p3daBinaryMode t [] := by
    have h := omegaHaarCompletion_reminimize_nested_up t (k t []) (m t) (macroRoot t)
      (p3daBinaryMode t [])
    change P t (m t) (P t (r249Base t TreeN.zero) (p3daBinaryMode t [])) =
      P t (r249Base t TreeN.zero) (p3daBinaryMode t []) at h
    rw [p3da_binary_mode_fixed] at h
    exact h
  unfold p3dotBoxBlank p3dotBoxCoord
  rw [omegaHaarCompletion_reminimize_add, omegaHaarCompletion_reminimize_scale,
    omegaHaarCompletion_reminimize_scale, he,
    omegaHaarCompletion_reminimize_nested_up t (d t) (m t)
      (childIn t cnnaBinaryOne TreeN.one (TreeN.le_refl _))]

private theorem reflectMacro (g t : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (ha : OmegaHaarAnchorLE a (m t)) (x : H g) :
    P g (m t) (R g a x) = R g a (P g (m t) x) := by
  unfold omegaHaarCompletion_reflection
  rw [omegaHaarCompletion_reminimize_difference, omegaHaarCompletion_reminimize_scale,
    omegaHaarCompletion_reminimize_nested_up g a (m t) ha,
    omegaHaarCompletion_reminimize_nested_down g a (m t) ha]

theorem p3dot_box_at_macro_commute (g t : OmegaNode TreeN.zero) (x : H g) :
    P g (m t) (p3dotBoxAt g t x) = p3dotBoxAt g t (P g (m t) x) := by
  unfold p3dotBoxAt
  rw [reflectMacro g t _ (childIn t cnnaBinaryOne TreeN.one (TreeN.le_refl _)),
    reflectMacro g t _ (macroRoot t),
    reflectMacro g t _ (childIn t p3daBinaryChild TreeN.zero (TreeN.zero_le _)),
    reflectMacro g t _ (childIn t cnnaBinaryOne TreeN.zero (TreeN.zero_le _))]

theorem p3dot_box_at_exterior_fixed (g t : OmegaNode TreeN.zero) (x : H g)
    (h : P g (m t) x = Z g) : p3dotBoxAt g t x = x := by
  have hn (a : OmegaHaarAnchorIndex) (ha : OmegaHaarAnchorLE a (m t)) : R g a x = N g x := by
    apply (p3acc_reflection_neg_iff g a x).mpr
    rw [← omegaHaarCompletion_reminimize_nested_down g a (m t) ha x, h,
      omegaHaarCompletion_reminimize_zero]
  have hnn (a : OmegaHaarAnchorIndex) (ha : OmegaHaarAnchorLE a (m t)) : R g a (N g x) = x := by
    rw [← hn a ha, omegaHaarCompletion_reflection_involution]
  unfold p3dotBoxAt
  rw [hn _ (childIn t cnnaBinaryOne TreeN.zero (TreeN.zero_le _)),
    hnn _ (childIn t p3daBinaryChild TreeN.zero (TreeN.zero_le _)),
    hn _ (macroRoot t), hnn _ (childIn t cnnaBinaryOne TreeN.one (TreeN.le_refl _))]

def p3dotBoxAtTwice (g t : OmegaNode TreeN.zero) (x : H g) : H g :=
  p3dotBoxAt g t (p3dotBoxAt g t x)

def p3dotTwinWord (g a b : OmegaNode TreeN.zero) (x : H g) : H g :=
  p3dotBoxAtTwice g b (p3dotBoxAtTwice g a x)

private theorem localTwice (g t : OmegaNode TreeN.zero) (x : H g) (hx : P g (m t) x = x) :
    P g (m t) (p3dotBoxAtTwice g t x) = p3dotBoxAtTwice g t x := by
  unfold p3dotBoxAtTwice
  rw [p3dot_box_at_macro_commute, p3dot_box_at_macro_commute, hx]

private theorem foreignMacro (g a b : OmegaNode TreeN.zero) (h : R251EdgeDisjoint (m a) (m b))
    (x : H g) (hx : P g (m b) x = x) : P g (m a) x = Z g := by
  rw [← hx, omegaHaarCompletion_reminimize_disjoint_zero g _ _ _ h]

private theorem foreignRead (g a b : OmegaNode TreeN.zero) (h : R251EdgeDisjoint (m a) (m b))
    (x : H g) (hx : P g (m b) x = x) : P g (d a) x = Z g := by
  rw [← omegaHaarCompletion_reminimize_nested_down g (d a) (m a)
    (childIn a cnnaBinaryOne TreeN.one (TreeN.le_refl _)) x, foreignMacro g a b h x hx,
    omegaHaarCompletion_reminimize_zero]

private theorem foreignTwice (g a b : OmegaNode TreeN.zero) (h : R251EdgeDisjoint (m a) (m b))
    (x : H g) (hx : P g (m b) x = x) : p3dotBoxAtTwice g a x = x := by
  unfold p3dotBoxAtTwice
  rw [p3dot_box_at_exterior_fixed g a x (foreignMacro g a b h x hx),
    p3dot_box_at_exterior_fixed g a x (foreignMacro g a b h x hx)]

theorem p3dot_twin_blank (g a b : OmegaNode TreeN.zero) (h : R251EdgeDisjoint (m a) (m b)) :
    P g (d a) (p3dotBoxSeed g a) = Z g ∧ P g (d b) (p3dotBoxSeed g a) = Z g ∧
    P g (d a) (p3dotBoxSeed g b) = Z g ∧ P g (d b) (p3dotBoxSeed g b) = Z g :=
  ⟨p3dot_box_at_seed_blank g a, foreignRead g b a (fun e => (h e).symm) _ (p3dot_box_at_seed_fixed g a),
    foreignRead g a b h _ (p3dot_box_at_seed_fixed g b), p3dot_box_at_seed_blank g b⟩

theorem p3dot_twin_local (g a b : OmegaNode TreeN.zero) (h : R251EdgeDisjoint (m a) (m b)) :
    p3dotTwinWord g a b (p3dotBoxSeed g a) = p3dotBoxAtTwice g a (p3dotBoxSeed g a) ∧
    p3dotTwinWord g a b (p3dotBoxSeed g b) = p3dotBoxAtTwice g b (p3dotBoxSeed g b) := by
  constructor
  · unfold p3dotTwinWord
    exact foreignTwice g b a (fun e => (h e).symm) _ (localTwice g a _ (p3dot_box_at_seed_fixed g a))
  · unfold p3dotTwinWord
    rw [foreignTwice g a b h _ (p3dot_box_at_seed_fixed g b)]

theorem p3dot_twin_wrong_zero (g a b : OmegaNode TreeN.zero) (h : R251EdgeDisjoint (m a) (m b)) :
    P g (d b) (p3dotTwinWord g a b (p3dotBoxSeed g a)) = Z g ∧
    P g (d a) (p3dotTwinWord g a b (p3dotBoxSeed g b)) = Z g := by
  rw [(p3dot_twin_local g a b h).1, (p3dot_twin_local g a b h).2]
  exact ⟨foreignRead g b a (fun e => (h e).symm) _ (localTwice g a _ (p3dot_box_at_seed_fixed g a)),
    foreignRead g a b h _ (localTwice g b _ (p3dot_box_at_seed_fixed g b))⟩

theorem p3dot_box_at_write_energy (g t : OmegaNode TreeN.zero) :
    E g (P g (d t) (p3dotBoxAtTwice g t (p3dotBoxSeed g t))) =
      E t (P t (d t) (p3dotBoxStep t (p3dotBoxStep t (p3dotBoxBlank t)))) := by
  unfold p3dotBoxAtTwice p3dotBoxSeed
  rw [p3dot_box_at_rebase, p3dot_box_at_rebase,
    ← omegaHaarCompletion_reminimize_rebase, omegaHaarCompletion_energy_rebase]

theorem p3dot_twin_right_reads (g a b : OmegaNode TreeN.zero) (h : R251EdgeDisjoint (m a) (m b)) :
    E g (P g (d a) (p3dotTwinWord g a b (p3dotBoxSeed g a))) =
      E a (P a (d a) (p3dotBoxStep a (p3dotBoxStep a (p3dotBoxBlank a)))) ∧
    E g (P g (d b) (p3dotTwinWord g a b (p3dotBoxSeed g b))) =
      E b (P b (d b) (p3dotBoxStep b (p3dotBoxStep b (p3dotBoxBlank b)))) := by
  rw [(p3dot_twin_local g a b h).1, (p3dot_twin_local g a b h).2]
  exact ⟨p3dot_box_at_write_energy g a, p3dot_box_at_write_energy g b⟩

theorem p3dot_twin_siblings (r : OmegaNode TreeN.zero) :
    R251EdgeDisjoint (m ((k r [p3daBinaryChild]).root)) (m ((k r [cnnaBinaryOne]).root)) := by
  let a := (k r [p3daBinaryChild]).root
  let b := (k r [cnnaBinaryOne]).root
  intro edge
  letI := omegaConeDecidable a edge.1
  by_cases ha : OmegaInCone TreeN.zero a edge.1
  · right
    intro n hn
    have hne : p3daBinaryChild ≠ cnnaBinaryOne := by intro hh; cases congrArg Child.idx hh
    exact r249C_sibling_disjoint r TreeN.zero p3daBinaryChild cnnaBinaryOne [] hne edge.1 ha
      (r227_cut_parent_in_cone _ _ _ edge hn)
  · exact Or.inl (fun n hn => ha (r227_cut_parent_in_cone _ _ _ edge hn))

theorem p3dot_twin_detector_channel (g t : OmegaNode TreeN.zero) (x : H g) :
    r185VectorState g x (p3cxResponseLast g (d t) (m t)) = E g (P g (d t) x) :=
  p3ei_detector_last_inner g (d t) (m t)
    (childIn t cnnaBinaryOne TreeN.one (TreeN.le_refl _)) x

theorem p3dot_twin_retention (g a b : OmegaNode TreeN.zero) (x : H g)
    (w : List OmegaHaarAnchorIndex)
    (ha : ∀ t, InL t w → p3accBoundaryAlphabet (d a) t)
    (hb : ∀ t, InL t w → p3accBoundaryAlphabet (d b) t) :
    let y := p3dotTwinWord g a b x
    let z := r181ResponseEval g (p3dkPrimitiveWordExpr w) y
    E g (P g (d a) z) = E g (P g (d a) y) ∧
      E g (P g (d b) z) = E g (P g (d b) y) := by
  dsimp only
  constructor
  · rw [p3acc_boundary_word_commute g (d a) w ha, ← omegaHaarCompletion_pair_self,
      p3dk_primitive_word_pair, omegaHaarCompletion_pair_self]
  · rw [p3acc_boundary_word_commute g (d b) w hb, ← omegaHaarCompletion_pair_self,
      p3dk_primitive_word_pair, omegaHaarCompletion_pair_self]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3dot_box_at_rebase
#print axioms LocalStar.Rootless.p3dot_box_at_seed_blank
#print axioms LocalStar.Rootless.p3dot_box_at_seed_fixed
#print axioms LocalStar.Rootless.p3dot_box_at_macro_commute
#print axioms LocalStar.Rootless.p3dot_box_at_exterior_fixed
#print axioms LocalStar.Rootless.p3dot_twin_blank
#print axioms LocalStar.Rootless.p3dot_twin_local
#print axioms LocalStar.Rootless.p3dot_twin_wrong_zero
#print axioms LocalStar.Rootless.p3dot_box_at_write_energy
#print axioms LocalStar.Rootless.p3dot_twin_right_reads
#print axioms LocalStar.Rootless.p3dot_twin_siblings

#print axioms LocalStar.Rootless.p3dot_twin_detector_channel
#print axioms LocalStar.Rootless.p3dot_twin_retention
