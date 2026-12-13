import Phase3_0164.GenesisCrossCutCoupling

open CSR CRing TField TOField TreeR LocalStar.PolyId
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "R" => TreeR QStar
local notation "s" => TreeN.succ
local notation "z" => TreeN.zero
local notation "C" => omegaHaarCompletion_commutator
local notation "F" => TreeR.ofQ

private def v0 : PE := PE.var z
private def v1 : PE := PE.var (s z)
private def v2 : PE := PE.var (s (s z))
private def v3 : PE := PE.var (s (s (s z)))

private theorem ffSwapCert : polyCheck
    ((v0 + -v1) + -(v2 + -v3))
    ((v0 + -v2) + -(v1 + -v3)) = true := by decide +kernel

theorem ff_arity_stage_child_difference (o u v : N) (p j : TreeN) (x : H o) :
    ffStageAgainstCell o u v p (s j) x =
      D o (C o ⟨u,p⟩ ⟨v,s j⟩ x) (C o ⟨u,p⟩ ⟨v,j⟩ x) := by
  change D o
    (P o ⟨u,p⟩ (D o (P o ⟨v,s j⟩ x) (P o ⟨v,j⟩ x)))
    (D o (P o ⟨v,s j⟩ (P o ⟨u,p⟩ x)) (P o ⟨v,j⟩ (P o ⟨u,p⟩ x))) = _
  rw [omegaHaarCompletion_reminimize_difference]
  apply omegaHaarCompletion_pair_ext o
  intro t
  unfold omegaHaarCompletion_commutator
  simp only [omegaHaarCompletion_pair_difference_right]
  exact polyCheck_sound (ρ := lookup [B o t (P o ⟨u,p⟩ (P o ⟨v,s j⟩ x)),
    B o t (P o ⟨u,p⟩ (P o ⟨v,j⟩ x)), B o t (P o ⟨v,s j⟩ (P o ⟨u,p⟩ x)),
    B o t (P o ⟨v,j⟩ (P o ⟨u,p⟩ x))]) ffSwapCert

def ffArityWedge (o : N) (η θ x : H o) : H o :=
  D o (S o (B o θ x) η) (S o (B o x η) θ)


private theorem ffWedgeCertWide : polyCheck
    ((v0*v2 + -(v3*(PE.var (s (s (s (s z))))))) +
      -((v1*v2)+ -(v3*(PE.var (s (s (s (s (s z)))))))))
    (((v0 + -v1)*v2) + -(v3*((PE.var (s (s (s (s z))))) + -(PE.var (s (s (s (s (s z))))))))) = true := by decide +kernel

theorem ff_arity_wedge_profile_difference (o : N) (η a b x : H o) :
    D o (ffArityWedge o η a x) (ffArityWedge o η b x) =
      ffArityWedge o η (D o a b) x := by
  apply omegaHaarCompletion_pair_ext o
  intro t
  unfold ffArityWedge
  simp only [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_left,
    omegaHaarCompletion_pair_scale_right]
  exact polyCheck_sound (ρ := lookup [B o a x,B o b x,B o t η,B o x η,B o t a,B o t b]) ffWedgeCertWide

theorem ff_arity_stage_increment_dyad (o : N) (p j : TreeN) (h : TreeN.PathLT p j)
    (c : Child (r248Arity p)) (x : H o) :
    let v := omegaStep z o c.idx
    let η := r249Eta o p [c]
    ffStageAgainstCell o o v p (s j) x =
      ffArityWedge o η (ffFlagCell o v (s j) η) x := by
  dsimp only
  rw [ff_arity_stage_child_difference]
  change D o (C o (r249Base o p) (r249Deep o p (s j) [c]) x)
    (C o (r249Base o p) (r249Deep o p j [c]) x) = _
  rw [ff_cross_eta_dyad o p (s j) (TreeN.lt_of_lt_of_le h (TreeN.le_of_lt (TreeN.lt_succ_self j))) c x,
    ff_cross_eta_dyad o p j h c x]
  exact ff_arity_wedge_profile_difference o _ _ _ x

theorem ff_arity_stage_energy (o : N) (p q : TreeN) (h : TreeN.PathLE p q)
    (c : Child (r248Arity p)) :
    let η := r249Eta o p [c]
    let ξ := P o (r249Deep o p q [c]) η
    B o ξ ξ = F (r249Lambda p q TreeN.one) := by
  dsimp only
  let η := r249Eta o p [c]
  let a := r249Base o p
  let d := r249Deep o p q [c]
  have hn := p3cy_adjacent_angle_unit o p c
  rw [← omegaHaarCompletion_pair_self] at hn
  change B o (P o d η) (P o d η) = _
  calc
    _ = B o η (P o d (P o d η)) := omegaHaarCompletion_reminimize_selfAdjoint o d η _
    _ = B o η (P o d η) := congrArg (B o η) (omegaHaarCompletion_reminimize_idem o d η)
    _ = B o (P o a η) (P o d η) := by rw [r249_eta_fixed]
    _ = B o η (P o a (P o d η)) := omegaHaarCompletion_reminimize_selfAdjoint o a η _
    _ = _ := by
      rw [omegaHaarAngleMode_product o a d (F (r249Lambda p q TreeN.one)) η
        (r249_eta_angleMode o p q h [c]),omegaHaarCompletion_pair_scale_right,hn,mul_one]

theorem ff_arity_increment_energy (o : N) (p j : TreeN) (h : TreeN.PathLE p j)
    (c : Child (r248Arity p)) :
    let v := omegaStep z o c.idx
    let η := r249Eta o p [c]
    ffFlagCellEnergy o v η (s j) =
      F (r249Lambda p (s j) TreeN.one) + -F (r249Lambda p j TreeN.one) := by
  dsimp only
  rw [ff_flag_cell_difference]
  change B o (P o (r249Deep o p (s j) [c]) (r249Eta o p [c])) (P o (r249Deep o p (s j) [c]) (r249Eta o p [c])) +
    -B o (P o (r249Deep o p j [c]) (r249Eta o p [c])) (P o (r249Deep o p j [c]) (r249Eta o p [c])) = _
  rw [ff_arity_stage_energy o p (s j) (TreeN.le_trans h (TreeN.le_of_lt (TreeN.lt_succ_self j))) c,
    ff_arity_stage_energy o p j h c]

theorem ff_arity_first_increment_dyad (o : N) (p : TreeN) (c : Child (r248Arity p)) (x : H o) :
    let v := omegaStep z o c.idx
    let η := r249Eta o p [c]
    ffStageAgainstCell o o v p (s p) x = ffArityWedge o η (ffFlagCell o v (s p) η) x := by
  dsimp only
  let v := omegaStep z o c.idx
  let η := r249Eta o p [c]
  have h : OmegaHaarAnchorLE ⟨v,p⟩ ⟨o,p⟩ := p3gp_anchor_le o p c.idx c.lt
  have hc : C o ⟨o,p⟩ ⟨v,p⟩ x = omegaHaarCompletion_zero o := by
    unfold omegaHaarCompletion_commutator
    rw [omegaHaarCompletion_reminimize_nested_up _ _ _ h,omegaHaarCompletion_reminimize_nested_down _ _ _ h]
    exact (omegaHaarCompletion_difference_zero_iff _ _ _).mpr rfl
  have hz : P o ⟨v,p⟩ η = omegaHaarCompletion_zero o := by
    change P o (r249Deep o p p [c]) (r249Eta o p [c]) = _
    rw [ff_cross_unit_eta_eval]
    exact p3qm_below_zero o p [c] [] (r249Amplitude p c) (r249_amp_balanced p c)
      (fun a ha => by cases a <;> cases ha)
  have he : ffFlagCell o v (s p) η = P o ⟨v,s p⟩ η := by
    change D o (P o ⟨v,s p⟩ η) (P o ⟨v,p⟩ η) = _
    rw [hz,p3gp_difference_zero_right]
  change ffStageAgainstCell o o v p (s p) x = ffArityWedge o η (ffFlagCell o v (s p) η) x
  rw [ff_arity_stage_child_difference,hc,p3gp_difference_zero_right,he]
  exact ff_cross_eta_dyad o p (s p) (TreeN.lt_succ_self p) c x

theorem ff_arity_prefix_energy (o : N) (p j : TreeN) (h : TreeN.PathLE p j)
    (c : Child (r248Arity p)) :
    let v := omegaStep z o c.idx
    let η := r249Eta o p [c]
    ffFlagSum (ffFlagCellEnergy o v η) j = F (r249Lambda p j TreeN.one) := by
  dsimp only
  rw [ff_flag_energy_telescope]
  exact ff_arity_stage_energy o p j h c

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_arity_stage_child_difference
#print axioms LocalStar.Rootless.ff_arity_wedge_profile_difference
#print axioms LocalStar.Rootless.ff_arity_stage_increment_dyad
#print axioms LocalStar.Rootless.ff_arity_stage_energy
#print axioms LocalStar.Rootless.ff_arity_increment_energy

#print axioms LocalStar.Rootless.ff_arity_first_increment_dyad
#print axioms LocalStar.Rootless.ff_arity_prefix_energy
