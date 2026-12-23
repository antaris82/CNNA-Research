import PreloadedOverdrive

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEWindow CNNA.PaperEActivation CNNA.DotActiveDetector
open CNNA.PaperETemporal LocalStar.Rootless.PortBridge CNNA.PaperEPrototype
open CNNA.PaperETrain CNNA.PaperEFront CNNA.SixArm CNNA.TreeCellCoordinates CNNA.OmegaCellTreeN
open CNNA.PaperFNativeSampling CNNA.DotDetectorPairTap CNNA.PaperESpace CNNA.PaperECapture
open CNNA.PaperFOutletLimit CNNA.PaperELimit
open CNNA.PaperETracking CNNA.DotSameInstrumentMix
namespace CNNA.PaperEAncillary

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "two" => TreeN.two
local notation "N" => OmegaNode o
local notation "C" => r173RotationCoord
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => CNNA.PaperEActivation.price
local notation "L" => TreeN.PathLE
local notation "ideal" => CNNA.PaperEPrototype.ideal

set_option maxHeartbeats 600000
set_option maxRecDepth 8192
local notation "Z" => TreeZ.ofN
local notation "U" => r173RotationOne
local notation "Y" => CNNA.PaperEActivation.drive
local notation "num" => (TreeR.natR : TreeN → F)

variable {p : N} {c : Site} {W T R : H p → H p}
  {q : C} {n a b : TreeN} {z j k : TreeZ} {i : Bool} (g : FFLateralSite) {K : F}
local notation "J" => c109Half
local notation "V" => recordStep p c T j k
local notation "four" => (((𝟙 : F)+𝟙)+(𝟙+𝟙))
local notation "Σt" => CNNA.PaperELag.total
local notation "μ" => CNNA.PaperELag.average
variable {xs : Bool → List (H p)}

private theorem positive_tail (f : TreeN → F) (hn : ∀ l, 𝟘 ≤ f l)
    (ht : ∃ h, ∀ b, L h b → 𝟙 ≤ f b) :
    ¬ ConvergesTo (μ f) 𝟘 := by
  intro hc
  obtain ⟨h,hh⟩ := ht
  obtain ⟨d,hd⟩ := below_eventually hc c109_half_pos
  let m := TreeN.maxN h d
  let n := s m
  have hh' : L h n := TreeN.le_trans (TreeN.le_maxN_left _ _) (TreeN.le_succ m)
  have hd' : L d n := TreeN.le_trans (TreeN.le_maxN_right _ _) (TreeN.le_succ m)
  have ha := hd (n+n) (TreeN.le_trans hd' (TreeN.le_add n n))
  have hl := CNNA.PaperELag.total_mono (f:=fun _ => 𝟘) (g:=f) hn n
  have hu := CNNA.PaperELag.total_mono (f:=fun _ => 𝟙) (g:=fun t => f (n+t))
    (fun t => hh _ (TreeN.le_trans hh' (TreeN.le_add n t))) n
  have hx := TreeR.add_le_add hl hu
  rw [CNNA.PaperELag.total_const,CNNA.PaperELag.total_const,mul_zero,mul_one,zero_add,
    ← CNNA.PaperELag.total_append] at hx
  have np := TreeN.lt_of_le_of_lt (TreeN.zero_le m) (TreeN.lt_of_succ_le
    (show L (s m) (n+n) from TreeN.le_add n n))
  have hp := TreeR.ofQ_lt_ofQ (Wired.binv_pos np)
  rw [ofQ_zero] at hp
  have hv := congrArg (TreeR.ofQ (K:=QStar)) (Wired.binv_mul_natCast np)
  rw [ofQ_mul,ofQ_one] at hv
  change _ * num (n+n) = 𝟙 at hv
  have he := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hp) hx
  have hj : num n = num (n+n)*J := by
    rw [TreeR.natR_add,right_distrib,← left_distrib,c109_half_double,mul_one]
  rw [hj,← mul_assoc,hv,one_mul] at he
  exact TreeR.not_lt_of_le he ha

def EventSeries (p : N) (c : Site) (g : FFLateralSite) (W : H p → H p)
    (K : F) (q : C) (z : TreeZ) (xs : Bool → List (H p)) (i : Bool)
    (a : TreeN) (f : TreeN → F) :=
  ∀ b : TreeN,
    let v := fun t r => observe p c g W K q (s b) z xs (s t) r
    𝟘 ≤ f b ∧
    (𝟘 < f b → ∃ t r, 𝟙 < lamp p g (face p g (v t r) i) + J*J) ∧
    (face p g (v (lastTick b a) o) i = ffDRPPhaseRecord p g (s o) → 𝟙 ≤ f b)

theorem incompatible_limits (hh : Native p c U U T R)
    (hx : liveTape p g (xs i)) (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P)
    {u : C} (hd : Dim K q) (hb : four < J * capacity u)
    (hcap : ∀ l, Captures p c q l V z i a) (hcap' : ∀ l, Captures p c u l V z i a)
    {f e : TreeN → F} (hf : EventSeries p c g V K q z xs i a f)
    (he : EventSeries p c g V K u z xs i a e) :
    ConvergesTo (μ f) 𝟘 ∧ ¬ ConvergesTo (μ e) 𝟘 := by
  constructor
  · apply CNNA.PaperELag.Mean.converges
    apply CNNA.PaperELag.Mean.congr (CNNA.PaperELag.Mean.const 𝟘)
    intro l
    refine TreeR.le_antisymm (hf l).1 (TreeR.le_of_not_lt ?_)
    intro ht
    obtain ⟨t,r,hl⟩ := (hf l).2.1 ht
    exact TreeR.not_lt_of_le (dim_preloaded g hh (hcap (s l)) hx hd hk hg t r) hl
  · apply positive_tail e (fun l => (he l).1)
    obtain ⟨h,hpos⟩ := eventual_full g hh hx hb hk hg a
    exact ⟨h,fun l hl => (he l).2.2 (hpos l hl (TreeN.le_refl _) (hcap' (s l)) o)⟩

open CNNA.PaperEPrototype.ReturnStep
private theorem ray_scale (r : F) : capacity (r,-r) = r*r := by
  change J*(r*r+(-r)*(-r)) = r*r
  rw [neg_mul,mul_neg,neg_neg,left_distrib,half_split]

theorem test_ray (hg : 𝟙 ≤ K*P) :
    ∃ r : F, 𝟘 < r ∧ Dim K (r,-r) ∧ four < J * capacity (four,-four) := by
  obtain ⟨r,hr,hc,hu,hl⟩ := test_level hg
  refine ⟨r,hr,?_,?_⟩
  · unfold Dim
    rw [hc]
    exact ⟨TreeR.mul_pos hr hr,hu,hl⟩
  · have h := TreeR.zero_lt_one (K:=QStar)
    have h' := CNNA.Elastic.sum_pos h h
    have h'' := CNNA.Elastic.sum_pos h' h'
    have h₄ : J*four = 𝟙+𝟙 := by rw [left_distrib,half_split]
    have hn := TreeR.add_lt_add_right four h''
    rw [zero_add] at hn
    rw [ray_scale,← mul_assoc,h₄,right_distrib,one_mul]
    exact hn

theorem no_ray_homogeneity (hh : Native p c U U T R)
    (hx : liveTape p g (xs i)) (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P)
    {r : F} (hr : 𝟘 < r) (hd : Dim K (r,-r)) (hb : four < J * capacity (four,-four))
    (hcap : ∀ l, Captures p c (r,-r) l V z i a)
    (hcap' : ∀ l, Captures p c (four,-four) l V z i a)
    {f e : TreeN → F} (hf : EventSeries p c g V K (r,-r) z xs i a f)
    (he : EventSeries p c g V K (four,-four) z xs i a e) :
    ¬ ∃ η : F, ConvergesTo (μ f) (η * capacity (r,-r)) ∧
        ConvergesTo (μ e) (η * capacity (four,-four)) := by
  rintro ⟨η,hf',he'⟩
  obtain ⟨hz,hn⟩ := incompatible_limits g hh hx hk hg hd hb hcap hcap' hf he
  have hm := TreeR.limit_unique hf' hz
  obtain ⟨d,hd'⟩ := TreeR.exists_inv_of_apart
    (Or.inr (TreeR.mul_pos hr hr) : RApart (r*r) 𝟘)
  have hu := congrArg (fun x : F => x*d) hm
  rw [ray_scale,mul_assoc,hd',mul_one,zero_mul] at hu
  rw [hu,zero_mul] at he'
  exact hn he'

end CNNA.PaperEAncillary
