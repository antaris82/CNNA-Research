import Unit16LPlane
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperERegeneration LocalStar.Rootless.Run2B05
namespace CNNA.PaperEUnit.Limits
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "Z" => omegaHaarCompletion_zero
local notation "R" => ffDRPPhaseReady
local notation "Q" => ffDRPPhaseRecord
local notation "V" => R180ComplexVector
local notation "C" => r173RotationCoord
local notation "L" => ffLateralLimit
local notation "I" => ffDRPRegisterSite
local notation "J" => c109Half
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
local notation "X" => PE.var o
local notation "Y" => PE.var (s o)
local notation "W" => PE.var (s (s o))
local notation "M" => PE.var (s (s (s o)))
local notation "T" => PE.var (s (s (s (s o))))
local notation "K" => kernel

variable {p : N} (g : FFLateralSite) {n : TreeN} {f : H p → Bank p n}

def Test (lit rest : Bank p n → Bank p n → F) :=
    Channels p n lit rest ∧ (∀ x, 𝟘 ≤ lit x x) ∧ (∀ x, 𝟘 ≤ rest x x)

theorem cubic_tradeoff (hf : Protocol p n f) {r t : F}
    (h : r*r+t*t=𝟙) (hr : 𝟘 < r) (ht : 𝟘 < t)
    {lit rest : Bank p n → Bank p n → F} (hc : Test lit rest) :
    let x := f (R p g)
    let y := f (cell p g r t)
    let a := cost r t
    let b := beta r t (target r) (residual r)
    let level := lamp p g (renew p g 𝟙 (cell p g r t))
    a*b*(lit y y+ -level) ≤ target r*residual r*(lit x x + -(a*a)) := by
  obtain ⟨hu,pc,pd,pa,pb⟩ := lower_data h hr ht
  obtain ⟨hv,ho,hm,_⟩ := frame h hu
  rw [cube_cell p g h hr ht]
  exact tangent hc.1 (norm_live g hf (ready_live p g)) (norm_live g hf (live_cell p g h))
    (hc.2.1 _) (hc.2.2 _) (hc.2.1 _) (hc.2.2 _) _ _ _ _ hv hu
    ((point g hf r t).trans ho.symm)
    (TreeR.le_of_lt (TreeR.mul_pos pa pc)) (TreeR.le_of_lt (TreeR.mul_pos pb pd))
    (by rw [cost,hm];exact ht)

theorem leakage (hf : Protocol p n f) {r t : F}
    (h : r*r+t*t=𝟙) (hr : 𝟘 < r) (ht : 𝟘 < t)
    {lit rest : Bank p n → Bank p n → F} (hc : Test lit rest)
    (goal : lamp p g (renew p g 𝟙 (cell p g r t)) ≤ lit (f (cell p g r t)) (f (cell p g r t))) :
    cost r t * cost r t ≤ lit (f (R p g)) (f (R p g)) := by
  obtain ⟨_,pc,pd,pa,pb⟩ := lower_data h hr ht
  have he := cubic_tradeoff g hf h hr ht hc
  exact by_diff (drop_pos (TreeR.mul_pos pc pd) (TreeR.le_trans
    (r84C_mul_nonneg (TreeR.le_of_lt (TreeR.mul_pos pa pb)) (diff_nn goal)) he))

theorem test_line (v : Bank p n) (hv : K p n v v = 𝟙) :
    Test (Detector.rejected p n v) (Detector.accepted p n v) := by
  have he := Detector.realize p n v hv
  refine ⟨⟨?_,he.no,he.yes⟩,fun x => Detector.nonnegative p n _,fun x => Detector.nonnegative p n _⟩
  intro x y
  rw [add_comm,he.split]

theorem line_value (hf : Protocol p n f) (v w : H p) (hv : K p n (f v) (f v) = 𝟙) :
    Detector.rejected p n (f v) (f w) (f w) = K p n (f v) (f w)*K p n (f v) (f w) := by
  have he : Detector.imag p n (f v) (f w) = 𝟘 := by
    rw [Detector.imag,gram hf]
    exact mul_zero _
  rw [Detector.rejected,Detector.onto_kernel p n _ hv,Detector.onto_pair,he,mul_zero,add_zero]

theorem sharp (hf : Protocol p n f) {r t : F}
    (h : r*r+t*t=𝟙) (hr : 𝟘 < r) (ht : 𝟘 < t) :
    ∃ lit rest : Bank p n → Bank p n → F,
       Test lit rest ∧ lit (f (R p g)) (f (R p g)) = cost r t * cost r t ∧
       lit (f (cell p g r t)) (f (cell p g r t)) = lamp p g (renew p g 𝟙 (cell p g r t)) := by
  let a := cost r t
  let b := beta r t (target r) (residual r)
  let d := cell p g a b
  have hu := (lower_data h hr ht).1
  obtain ⟨hv,_,_,hp⟩ := frame h hu
  have hn : K p n (f d) (f d) = 𝟙 := norm_live g hf (live_cell p g hv)
  refine ⟨_,_,test_line (f d) hn,?_,?_⟩
  · rw [line_value hf _ _ hn,Detector.symmetric]
    dsimp only [d,a]
    rw [point g hf]
  · rw [line_value hf _ _ hn]
    dsimp only [d,a,b,cost]
    rw [overlap_plane g hf,hp,cube_cell p g h hr ht]

end CNNA.PaperEUnit.Limits
