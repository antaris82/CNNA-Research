import Phase3_0190.GenesisFoilResidualRace

open CSR CRing TField TOField TreeR LocalStar.PolyId
namespace LocalStar.Rootless

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "P" => omegaHaarCompletion_reminimize
local notation "C" => ffFoilRaceCell

private def fp₀ : PE := PE.var o
private def fp₁ : PE := PE.var (s o)
private def fp₂ : PE := PE.var (s (s o))
private def fp₃ : PE := PE.var (s (s (s o)))
private def fp₄ : PE := PE.var (s (s (s (s o))))
private def fp₅ : PE := PE.var (s (s (s (s (s o)))))

private theorem product_cross_cert : polyCheck
    ((fp₀*fp₄)*(fp₀*fp₄)+(fp₀*fp₅)*(fp₀*fp₅)+
      -((fp₁*fp₂)*(fp₁*fp₂)+(fp₁*fp₃)*(fp₁*fp₃)))
    ((fp₀*fp₀)*(fp₄*fp₄+fp₅*fp₅)+ -((fp₁*fp₁)*(fp₂*fp₂+fp₃*fp₃))) = true := by decide +kernel

def ffFoilCrossProduct (p v : N) (n : TreeN) (c d : Child (r248Arity n))
    (a b e f g h : F) : H p :=
  A p (C p v n c (a*g) (a*h)) (C p v n d (b*e) (b*f))

theorem ff_foil_cross_product_read_contrast (p v : N) (n : TreeN) (c d : Child (r248Arity n))
    (hd : c.idx ≠ d.idx) (a b e f g h : F) :
    E p (P p (ffBufferRead v n c) (ffFoilCrossProduct p v n c d a b e f g h)) +
      -E p (P p (ffBufferRead v n d) (ffFoilCrossProduct p v n c d a b e f g h)) =
        (a*a)*(g*g+h*h)+ -((b*b)*(e*e+f*f)) := by
  unfold ffFoilCrossProduct
  obtain ⟨hl,hr⟩ := ff_foil_race_cells_read p v n c d hd (a*g) (a*h) (b*e) (b*f)
  rw [hl,hr,ff_foil_race_cell_energy,ff_foil_race_cell_energy]
  exact polyCheck_sound (ρ := lookup [a,b,e,f,g,h]) product_cross_cert

theorem ff_foil_cross_product_calibrated_contrast (p v : N) (n : TreeN) (c d : Child (r248Arity n))
    (hd : c.idx ≠ d.idx) (site : FFLateralSite) (hs : site.arity = o)
    (f : TreeN) (hf : TreeN.PathLE site.arity f) (a b e j g h : F) (age : TreeN) :
    ffDRPRecordGain site f *
      (E p (P p (ffBufferRead v n c) (ffFoilCrossProduct p v n c d a b e j g h)) +
        -E p (P p (ffBufferRead v n d) (ffFoilCrossProduct p v n c d a b e j g h))) =
      ffDRPRecordE p site f a b age false*(g*g+h*h) +
        -(ffDRPRecordE p site f a b age true*(e*e+j*j)) := by
  have he := ff_drp_source_calibrated_register_energy p site hs f hf a b age
  have hl : ffDRPRecordE p site f a b age false = ffDRPRecordGain site f*(a*a) := he.1
  have hr : ffDRPRecordE p site f a b age true = ffDRPRecordGain site f*(b*b) := he.2
  rw [ff_foil_cross_product_read_contrast p v n c d hd,hl,hr,left_distrib,mul_neg,
    ← mul_assoc (ffDRPRecordGain site f) (a*a) (g*g+h*h),
    ← mul_assoc (ffDRPRecordGain site f) (b*b) (e*e+j*j)]

private theorem product_cell_scale (p v : N) (n : TreeN) (c : Child (r248Arity n)) (k a b : F) :
    S p k (C p v n c a b) = C p v n c (k*a) (k*b) := by
  unfold ffFoilRaceCell
  rw [omegaHaarCompletion_scale_add,omegaHaarCompletion_scale_mul,omegaHaarCompletion_scale_mul]

theorem ff_foil_cross_product_source_scale (p v : N) (n : TreeN) (c d : Child (r248Arity n))
    (k a b e f g h : F) :
    ffFoilCrossProduct p v n c d (k*a) (k*b) e f g h =
      S p k (ffFoilCrossProduct p v n c d a b e f g h) := by
  unfold ffFoilCrossProduct
  rw [omegaHaarCompletion_scale_add,product_cell_scale,product_cell_scale]
  simp only [mul_assoc]

private theorem product_cell_add (p v : N) (n : TreeN) (c : Child (r248Arity n)) (a b e f : F) :
    C p v n c (a+e) (b+f) = A p (C p v n c a b) (C p v n c e f) := by
  unfold ffFoilRaceCell
  apply omegaHaarCompletion_pair_ext p
  intro z
  simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,right_distrib]
  exact add_add_add_comm _ _ _ _

theorem ff_foil_cross_product_source_add (p v : N) (n : TreeN) (c d : Child (r248Arity n))
    (a b a' b' e f g h : F) :
    ffFoilCrossProduct p v n c d (a+a') (b+b') e f g h =
      A p (ffFoilCrossProduct p v n c d a b e f g h)
        (ffFoilCrossProduct p v n c d a' b' e f g h) := by
  unfold ffFoilCrossProduct
  simp only [right_distrib,product_cell_add]
  apply omegaHaarCompletion_pair_ext p
  intro z
  simp only [omegaHaarCompletion_pair_add_right]
  exact add_add_add_comm _ _ _ _

private theorem product_partition_cert : polyCheck
    (fp₀*fp₂+fp₀*fp₃+fp₁*fp₂+fp₁*fp₃)
    ((fp₀+fp₁)*(fp₂+fp₃)) = true := by decide +kernel

theorem ff_foil_product_partition (l r u v : F) :
    l*u+l*v+r*u+r*v = (l+r)*(u+v) :=
  polyCheck_sound (ρ := lookup [l,r,u,v]) product_partition_cert

theorem ff_foil_copy_pair_obstruction (z : F) (hn : z ≠ 𝟘) (hu : z ≠ 𝟙) :
    z*z ≠ z := by
  intro he
  have hp : z*(z + -𝟙) = 𝟘 := by rw [left_distrib,mul_neg,mul_one,he,add_neg_cancel]
  have hne : z + -𝟙 ≠ 𝟘 := fun h => hu (eq_of_add_neg_eq_zero h)
  exact TreeR.mul_ne_zero' hn hne hp

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_foil_cross_product_read_contrast
#print axioms LocalStar.Rootless.ff_foil_cross_product_calibrated_contrast
#print axioms LocalStar.Rootless.ff_foil_cross_product_source_scale
#print axioms LocalStar.Rootless.ff_foil_cross_product_source_add
#print axioms LocalStar.Rootless.ff_foil_product_partition
#print axioms LocalStar.Rootless.ff_foil_copy_pair_obstruction
