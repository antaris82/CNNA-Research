import Phase3_0091.SpectralTrace

open CSR CRing TField TOField ListOps
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (b : TreeN)
local notation "q" => (TreeN.succ b)
local notation "hq" => (natCast_pos (K := QStar) (TreeN.zero_lt_succ b))

theorem p3cp_block_coordinates (a : Child q → QStar)
    (ha : FinSum.sumC q a = 𝟘) (c : Child q) :
    a c = FinSum.sumC b (fun j => a (Child.shift UnitChild.only j) *
      p3coContrastAmplitude b j c.idx) := by
  have h : ChildModule.InS a := ha
  have he := congrFun (ChildModule.tv_span (c := UnitChild.only) (bp := b) a h) c
  change a c = FinSum.sumC b (fun j => a (Child.shift UnitChild.only j) *
    ChildModule.tv UnitChild.only b j c) at he
  refine he.trans (FinSum.sumC_congr (fun j => ?_))
  rw [p3co_contrast_at b j c]

theorem p3cp_contrast_nonzero_energy (u : Word (Child q)) (j : Child b) :
    omegaHaarWeightedPair (p3coContrastMode b u j) (p3coContrastMode b u j) ≠ 𝟘 := by
  intro h
  have hz := omegaHaarWeightedForm_definite q hq (p3coContrastMode b u j) h
    (Child.shift UnitChild.only j :: u)
  rw [p3co_contrast_mode_read b u j] at hz
  exact one_ne_zero' hz

theorem p3cp_contrast_energy_exact (u : Word (Child q)) (j : Child b) :
    omegaHaarFiniteEnergyPair (p3coContrastMode b u j) (p3coContrastMode b u j) =
      omegaHaarEnergyRate q (Word.depth u) *
        omegaHaarWeightedPair (p3coContrastMode b u j) (p3coContrastMode b u j) := by
  unfold p3coContrastMode
  exact omegaHaarFiniteEnergyPair_block_test hq u _ (p3co_contrast_balanced b j) _


theorem p3cp_contrast_value (u : Word (Child q)) (j : Child b) (w : Word (Child q)) :
    (p3coContrastMode b u j).fn w = omegaHaarBlockValue u (p3coContrastAmplitude b j) w :=
  omegaHaarBlockCodePot_values hq u _ (p3co_contrast_balanced b j) w

theorem p3cp_block_mode_expansion (u : Word (Child q)) (A : TreeN → QStar)
    (ha : FinSum.sumC q (fun c => A c.idx) = 𝟘) (w : Word (Child q)) :
    omegaHaarBlockValue u A w = FinSum.sumC b (fun j =>
      A (Child.shift UnitChild.only j).idx * (p3coContrastMode b u j).fn w) := by
  cases w with
  | nil =>
    change 𝟘 = _
    rw [FinSum.sumC_congr (g := fun _ => 𝟘) (fun j => by
      rw [p3cp_contrast_value b u j]; change A (Child.shift UnitChild.only j).idx * 𝟘 = 𝟘
      exact mul_zero _),FinSum.sumC_zero]
  | cons c v =>
    by_cases h : v = u
    · subst v
      rw [omegaHaarBlockValue_child u A c]
      refine (p3cp_block_coordinates b (fun d => A d.idx) ha c).trans ?_
      apply FinSum.sumC_congr
      intro j
      rw [p3cp_contrast_value b u j,omegaHaarBlockValue_child u _ c]
    · have hzero (F : TreeN → QStar) : omegaHaarBlockValue u F (c::v) = 𝟘 := by
        change (if v = u then F c.idx else 𝟘) = 𝟘
        rw [ite_eq_right h]
      rw [hzero A,FinSum.sumC_congr (g := fun _ => 𝟘) (fun j => by
        rw [p3cp_contrast_value b u j,hzero,mul_zero]),FinSum.sumC_zero]

def p3cpModeExpansion (L : List (Word (Child q))) (a : Word (Child q) → Child b → QStar)
    (w : Word (Child q)) : QStar :=
  sumL L (fun u => FinSum.sumC b (fun j => a u j * (p3coContrastMode b u j).fn w))

theorem p3cp_mode_expansion_read (L : List (Word (Child q))) (hL : NodupL L)
    (a : Word (Child q) → Child b → QStar) (u : Word (Child q)) (hu : InL u L) (k : Child b) :
    p3cpModeExpansion b L a (Child.shift UnitChild.only k :: u) = a u k := by
  unfold p3cpModeExpansion
  have he : sumL L (fun v => FinSum.sumC b (fun j => a v j *
      (p3coContrastMode b v j).fn (Child.shift UnitChild.only k :: u))) =
      sumL L (fun v => pt u v * a v k) := by
    apply sumL_congr
    intro v _
    by_cases h : u = v
    · subst v
      rw [pt_self,one_mul]
      refine (FinSum.sumC_congr (g := fun j => a u j * FinSum.delta k 𝟙 j) (fun j => ?_)).trans
        (LocalStar.sumC_mul_delta k (a u))
      rw [p3cp_contrast_value b u j,omegaHaarBlockValue_child u _ (Child.shift UnitChild.only k),
        p3co_contrast_at b j (Child.shift UnitChild.only k),ChildModule.tv_at_shift]
    · rw [pt_ne (fun e => h e.symm),zero_mul]
      rw [FinSum.sumC_congr (g := fun _ => 𝟘) (fun j => by
        rw [p3cp_contrast_value b v j]
        change a v j * (if u = v then p3coContrastAmplitude b j (Child.shift UnitChild.only k).idx else 𝟘) = 𝟘
        rw [ite_eq_right h,mul_zero]),FinSum.sumC_zero]
  rw [he]
  exact sumL_pt_mem hL hu (fun v => a v k)

end

theorem p3cp_balanced_mode_expansion (b : TreeN) (p : FinPot (TreeN.succ (TreeN.succ b)))
    (hp : OmegaHaarFiniteBalanced p) (h0 : p.fn [] = 𝟘) (w : Word (Child (TreeN.succ (TreeN.succ b)))) :
    p3cpModeExpansion (TreeN.succ b) (omegaHaarCoefficientList _ p)
      (fun u j => p.fn (Child.shift UnitChild.only j :: u)) w = p.fn w := by
  unfold p3cpModeExpansion
  have he : sumL (omegaHaarCoefficientList _ p) (fun u => FinSum.sumC (TreeN.succ b)
      (fun j => p.fn (Child.shift UnitChild.only j :: u) * (p3coContrastMode (TreeN.succ b) u j).fn w)) =
      sumL (omegaHaarCoefficientList _ p) (fun u => omegaHaarBlockValue u (omegaHaarCodeAmplitude b p u) w) := by
    apply sumL_congr
    intro u _
    refine (FinSum.sumC_congr (g := fun j => omegaHaarCodeAmplitude b p u (Child.shift UnitChild.only j).idx *
      (p3coContrastMode (TreeN.succ b) u j).fn w) (fun j => ?_)).trans ?_
    · rw [omegaHaarCodeAmplitude_at b p u (Child.shift UnitChild.only j)]
    · exact (p3cp_block_mode_expansion (TreeN.succ b) u _ (omegaHaarCodeAmplitude_balanced b p hp u) w).symm
  rw [he]
  cases w with
  | nil => rw [omegaHaarBlockValue_sum_nil,h0]
  | cons c u => exact omegaHaarBlockValue_sum_cons b p c u

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3cp_block_coordinates
#print axioms LocalStar.Rootless.p3cp_contrast_nonzero_energy
#print axioms LocalStar.Rootless.p3cp_contrast_energy_exact
#print axioms LocalStar.Rootless.p3cp_contrast_value
#print axioms LocalStar.Rootless.p3cp_block_mode_expansion
#print axioms LocalStar.Rootless.p3cpModeExpansion
#print axioms LocalStar.Rootless.p3cp_mode_expansion_read
#print axioms LocalStar.Rootless.p3cp_balanced_mode_expansion
