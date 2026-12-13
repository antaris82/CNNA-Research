import Phase3_0164.GenesisFlagCoupling
import Phase3_0151.CrossedDyads

open CSR CRing TField TOField TreeR LocalStar.PolyId
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "D" => omegaHaarCompletion_difference
local notation "J" => omegaHaarCompletion_add
local notation "Z" => omegaHaarCompletion_zero
local notation "R" => TreeR QStar
local notation "s" => TreeN.succ
local notation "z" => TreeN.zero

def ffStageAgainstCell (o u v : N) (i j : TreeN) (x : H o) : H o :=
  D o (P o ⟨u,i⟩ (ffFlagCell o v j x)) (ffFlagCell o v j (P o ⟨u,i⟩ x))

private theorem ffCellD (o v : N) (j : TreeN) (x y : H o) :
    ffFlagCell o v j (D o x y) = D o (ffFlagCell o v j x) (ffFlagCell o v j y) := by
  apply omegaHaarCompletion_pair_ext o
  intro t
  rw [← ff_flag_cell_selfAdjoint o v j t (D o x y),omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_difference_right,ff_flag_cell_selfAdjoint o v j t x,
    ff_flag_cell_selfAdjoint o v j t y]


private def v0 : PE := PE.var z
private def v1 : PE := PE.var (s z)
private def v2 : PE := PE.var (s (s z))
private def v3 : PE := PE.var (s (s (s z)))

private theorem ffSwapCert : polyCheck
    ((v0 + -v1) + -(v2 + -v3))
    ((v0 + -v2) + -(v1 + -v3)) = true := by decide +kernel

theorem ff_cross_stage_difference (o u v : N) (i j : TreeN) (x : H o) :
    ffFlagComm o u v (s i) j x =
      D o (ffStageAgainstCell o u v (s i) j x) (ffStageAgainstCell o u v i j x) := by
  change D o
    (D o (P o ⟨u,s i⟩ (ffFlagCell o v j x)) (P o ⟨u,i⟩ (ffFlagCell o v j x)))
    (ffFlagCell o v j (D o (P o ⟨u,s i⟩ x) (P o ⟨u,i⟩ x))) = _
  rw [ffCellD]
  unfold ffStageAgainstCell
  apply omegaHaarCompletion_pair_ext o
  intro t
  simp only [omegaHaarCompletion_pair_difference_right]
  exact polyCheck_sound (ρ := lookup [B o t (P o ⟨u,s i⟩ (ffFlagCell o v j x)),
    B o t (P o ⟨u,i⟩ (ffFlagCell o v j x)), B o t (ffFlagCell o v j (P o ⟨u,s i⟩ x)),
    B o t (ffFlagCell o v j (P o ⟨u,i⟩ x))]) ffSwapCert

private theorem ffNormCert : polyCheck
    (((v0 + -v1) + -(v2 + -v3)) + ((v0 + v1) + (v2 + v3)))
    ((v0+v0)+(v3+v3)) = true := by decide +kernel

private theorem ffNormD (o : N) (x y : H o) :
    B o (D o x y) (D o x y) ≤ (B o x x+B o x x)+(B o y y+B o y y) := by
  have he : B o (D o x y) (D o x y) + B o (J o x y) (J o x y) =
      (B o x x+B o x x)+(B o y y+B o y y) := by
    simp only [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
      omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right]
    exact polyCheck_sound (ρ := lookup [B o x x,B o y x,B o x y,B o y y]) ffNormCert
  have h := TreeR.add_le_add_left (B o (D o x y) (D o x y)) (omegaHaarCompletion_pair_nonneg o (J o x y))
  rw [add_zero,he] at h
  exact h

theorem ff_cross_stage_cell_bound (o u v : N) (i j : TreeN) (x : H o) :
    let a := ffStageAgainstCell o u v (s i) j x
    let d := ffStageAgainstCell o u v i j x
    B o (ffFlagComm o u v (s i) j x) (ffFlagComm o u v (s i) j x) ≤
      (B o a a+B o a a)+(B o d d+B o d d) := by
  dsimp only
  rw [ff_cross_stage_difference]
  exact ffNormD o _ _

private def ffBudget (x : R) : R := (x+x)+(x+x)

private theorem ffBudget_add (x y : R) : ffBudget x + ffBudget y = ffBudget (x+y) := by
  unfold ffBudget
  rw [add_add_add_comm (x+x) (x+x) (y+y) (y+y),add_add_add_comm x x y y]

private theorem ffRowBound (a c : TreeN → R)
    (h0 : a z = c z) (hp : ∀ i, 𝟘 ≤ c i)
    (hs : ∀ i, a (s i) ≤ (c (s i)+c (s i))+(c i+c i)) (m : TreeN) :
    ffFlagSum a m + (c m+c m) ≤ ffBudget (ffFlagSum c m) := by
  induction m with
  | nil =>
    change a z + (c z+c z) ≤ ffBudget (c z)
    rw [h0]
    have h := TreeR.add_le_add_right (c z+c z) (TreeR.add_le_add_right (c z) (hp z))
    rw [zero_add] at h
    exact h
  | cons h m ih =>
    cases h
    change (ffFlagSum a m + a (s m))+(c (s m)+c (s m)) ≤ ffBudget (ffFlagSum c m+c (s m))
    have ht := TreeR.add_le_add_left (ffFlagSum a m) (hs m)
    have ht := TreeR.add_le_add_right (c (s m)+c (s m)) ht
    have hh : (ffFlagSum a m+((c (s m)+c (s m))+(c m+c m)))+(c (s m)+c (s m)) =
        (ffFlagSum a m+(c m+c m))+ffBudget (c (s m)) := by
      unfold ffBudget
      rw [add_comm (c (s m)+c (s m)) (c m+c m), ← add_assoc (ffFlagSum a m) (c m+c m),
        add_assoc (ffFlagSum a m+(c m+c m))]
    rw [hh] at ht
    exact le_trans ht (ffBudget_add _ _ ▸ TreeR.add_le_add_right (ffBudget (c (s m))) ih)

theorem ff_cross_stage_row_bound (o u v : N) (m j : TreeN) (x : H o) :
    ffFlagSum (fun i => B o (ffFlagComm o u v i j x) (ffFlagComm o u v i j x)) m ≤
      ffBudget (ffFlagSum (fun i => B o (ffStageAgainstCell o u v i j x) (ffStageAgainstCell o u v i j x)) m) := by
  let a := fun i => B o (ffFlagComm o u v i j x) (ffFlagComm o u v i j x)
  let c := fun i => B o (ffStageAgainstCell o u v i j x) (ffStageAgainstCell o u v i j x)
  have hc (i : TreeN) : 𝟘 ≤ c i := omegaHaarCompletion_pair_nonneg o _
  have h := ffRowBound a c rfl hc (fun i => ff_cross_stage_cell_bound o u v i j x) m
  have ha := TreeR.add_le_add_left (ffFlagSum a m) (TreeR.add_le_add_right (c m) (hc m))
  have hb := TreeR.add_le_add_left (ffFlagSum a m) (hc m)
  rw [zero_add] at ha
  rw [add_zero] at hb
  exact le_trans (le_trans hb ha) h

private theorem ffCellZero (o u : N) (i : TreeN) : ffFlagCell o u i (Z o) = Z o := by
  cases i with
  | nil => exact omegaHaarCompletion_reminimize_zero o ⟨u,z⟩
  | cons h k =>
    cases h
    change D o (P o ⟨u,s k⟩ (Z o)) (P o ⟨u,k⟩ (Z o)) = Z o
    rw [omegaHaarCompletion_reminimize_zero,omegaHaarCompletion_reminimize_zero]
    exact (omegaHaarCompletion_difference_zero_iff _ _ _).mpr rfl

private theorem ffBaseFix (o u : N) (x : H o) (hf : P o ⟨u,z⟩ x = x) (i : TreeN) :
    P o ⟨u,i⟩ x = x := by
  have h : OmegaHaarAnchorLE ⟨u,z⟩ ⟨u,i⟩ := ⟨TreeN.zero_le i,.origin⟩
  calc
    _ = P o ⟨u,i⟩ (P o ⟨u,z⟩ x) := congrArg (P o ⟨u,i⟩) hf.symm
    _ = P o ⟨u,z⟩ x := omegaHaarCompletion_reminimize_nested_up o _ _ h x
    _ = _ := hf

theorem ff_cross_past_binary_dark (o u v : N) (x : H o)
    (hu : P o ⟨u,z⟩ x = x) (hv : P o ⟨v,z⟩ x = x) (i j : TreeN) :
    ffFlagComm o u v i j x = Z o := by
  have hcell (w : N) (hw : P o ⟨w,z⟩ x = x) (k : TreeN) : ffFlagCell o w (s k) x = Z o := by
    change D o (P o ⟨w,s k⟩ x) (P o ⟨w,k⟩ x) = Z o
    rw [ffBaseFix _ _ _ hw,ffBaseFix _ _ _ hw]
    exact (omegaHaarCompletion_difference_zero_iff _ _ _).mpr rfl
  have hb (w : N) (hw : P o ⟨w,z⟩ x = x) : ffFlagCell o w z x = x := hw
  unfold ffFlagComm
  apply (omegaHaarCompletion_difference_zero_iff _ _ _).mpr
  cases i with
  | nil =>
    cases j with
    | nil =>
      change ffFlagCell o u z (ffFlagCell o v z x) = ffFlagCell o v z (ffFlagCell o u z x)
      rw [hb v hv,hb u hu,hb v hv]
    | cons h k =>
      cases h
      change ffFlagCell o u z (ffFlagCell o v (s k) x) = ffFlagCell o v (s k) (ffFlagCell o u z x)
      rw [hcell v hv,ffCellZero,hb u hu,hcell v hv]
  | cons h k =>
    cases h
    cases j with
    | nil =>
      change ffFlagCell o u (s k) (ffFlagCell o v z x) = ffFlagCell o v z (ffFlagCell o u (s k) x)
      rw [hb v hv,hcell u hu,ffCellZero]
    | cons h l =>
      cases h
      change ffFlagCell o u (s k) (ffFlagCell o v (s l) x) = ffFlagCell o v (s l) (ffFlagCell o u (s k) x)
      rw [hcell v hv,hcell u hu,ffCellZero,ffCellZero]

local notation "S" => omegaHaarCompletion_scale

theorem ff_cross_unit_eta_eval (o : N) (b : TreeN) (c : Child (r248Arity b)) :
    r249Eta o b [c] = r249Eval o b [] c := by
  rw [r249_eta_cons]
  change J o (S o (TreeR.ofQ (inv (r249P b))) (Z o)) (r249Eval o b [] c) = _
  rw [omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_zero_add]

theorem ff_cross_eta_profile (o : N) (b d : TreeN) (h : TreeN.PathLE b d) (c : Child (r248Arity b)) :
    P o (r249Deep o b d [c]) (r249Eta o b [c]) = r249Profile o b d h [c] := by
  rw [ff_cross_unit_eta_eval]
  change P o (r249Deep o b d [c]) (r249Block o b [] (r249Amplitude b c)) = _
  have hh := r249_Q_ancestor o b d h [] c [] (r249Amplitude b c) (r249_amp_balanced b c)
  change P o (r249Deep o b d [c]) (r249Block o b [] (r249Amplitude b c)) = _ at hh
  rw [hh]
  change S o (TreeR.ofQ (r249Amplitude b c c.idx * omegaNoteDecay (s b) z)) (r249Profile o b d h [c]) = _
  rw [r249_amp_selected,omegaNoteDecay_zero,one_mul,TreeR.ofQ_one,omegaHaarCompletion_scale_one]

theorem ff_cross_eta_dyad (o : N) (b d : TreeN) (h : TreeN.PathLT b d) (c : Child (r248Arity b)) (x : H o) :
    let a := r249Base o b
    let q := r249Deep o b d [c]
    let eta := r249Eta o b [c]
    let xi := P o q eta
    omegaHaarCompletion_commutator o a q x =
      D o (S o (B o xi x) eta) (S o (B o x eta) xi) := by
  dsimp only
  have hn := p3cy_adjacent_angle_unit o b c
  rw [← omegaHaarCompletion_pair_self,r249_eta_norm] at hn
  have hk := r249C_kappa b c []
  rw [hn,mul_one] at hk
  have hm : P o (r249Deep o b b [c]) (r249Eta o b [c]) = Z o := by
    rw [ff_cross_unit_eta_eval]
    exact p3qm_below_zero o b [c] [] (r249Amplitude b c) (r249_amp_balanced b c)
      (fun v hv => by cases v <;> cases hv)
  have hf : p3qdFeed o b d c [] (r249Eta o b [c]) = P o (r249Deep o b d [c]) (r249Eta o b [c]) := by
    unfold p3qdFeed
    rw [r249_eta_fixed,hm,p3gp_difference_zero_right]
  rw [p3qd_commutator_dyads o b d c [] h,hk,hf,one_mul,one_mul]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_cross_stage_difference
#print axioms LocalStar.Rootless.ff_cross_stage_cell_bound
#print axioms LocalStar.Rootless.ff_cross_stage_row_bound
#print axioms LocalStar.Rootless.ff_cross_past_binary_dark

#print axioms LocalStar.Rootless.ff_cross_unit_eta_eval
#print axioms LocalStar.Rootless.ff_cross_eta_profile
#print axioms LocalStar.Rootless.ff_cross_eta_dyad
