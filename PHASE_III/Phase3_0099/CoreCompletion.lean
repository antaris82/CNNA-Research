import Phase3_0098.CoreProductForm

open CSR CRing TField TOField ListOps
namespace LocalStar.Rootless
open Energy

section
variable (q : TreeN) (hq : (𝟘 : QStar) < natCast q)
variable (hp : (𝟘 : QStar) ≤ natCast q + -𝟙)
variable (hq1 : (𝟙 : QStar) ≤ natCast q) (hb1 : (𝟙 : QStar) ≤ natCast q + -𝟙)
local notation "W" => omegaHaarWeightedForm q hq
local notation "F" => omegaHaarFormNorm q hq hp
local notation "E" => p3cvCoreProductEnergy q hq hp
local notation "U" => p3cuCoreIterate q
include hq hp hq1 hb1
theorem p3cw_product_distance_bound (k : QStar) (n : TreeN) (u v : R186DiracCore q) :
    E (p3cuCoreDifference (U k n u) (U k n v)) ≤ E (p3cuCoreDifference u v) + E (p3cuCoreDifference u v) := by
  have h := p3cv_core_product_energy_upper q hq hp hq1 hb1 (p3cuCoreDifference (U k n u) (U k n v))
  rw [p3cu_core_augmented_distance q k n u v hq hp] at h
  have hl := p3cv_core_product_energy_lower q hq hp (p3cuCoreDifference u v)
  exact le_trans h (add_le_add hl hl)

theorem p3cw_product_component_bounds (k : QStar) (n : TreeN) (u v : R186DiracCore q) (j : TreeN)
    (hu : (W).sq (u.1.sub v.1) ≤ eps (TreeN.succ j) * eps (TreeN.succ j))
    (hv : (F).sq (u.2.sub v.2) ≤ eps (TreeN.succ j) * eps (TreeN.succ j)) :
    (W).sq ((U k n u).1.sub (U k n v).1) ≤ eps j * eps j ∧
    (F).sq ((U k n u).2.sub (U k n v).2) ≤ eps j * eps j := by
  let d := p3cuCoreDifference (U k n u) (U k n v)
  let e := eps (K := QStar) (TreeN.succ j) * eps (TreeN.succ j)
  have he : E (p3cuCoreDifference u v) ≤ e+e := add_le_add hu hv
  have hs : (e+e)+(e+e) = eps (K := QStar) j * eps j := by
    rw [← eps_succ_add j,add_mul_self,two_mul']
    exact add4_assoc e
  have h := le_trans (p3cw_product_distance_bound q hq hp hq1 hb1 k n u v) (add_le_add he he)
  rw [hs] at h
  change (W).sq d.1 + (F).sq d.2 ≤ eps j * eps j at h
  constructor
  · exact le_trans (le_add_of_nonneg_right ((F).sq_nonneg d.2)) h
  · have hh : (F).sq d.2 ≤ (W).sq d.1 + (F).sq d.2 := by
      rw [add_comm ((W).sq d.1) ((F).sq d.2)]
      exact le_add_of_nonneg_right ((W).sq_nonneg d.1)
    exact le_trans hh h

def p3cwCoreMC (k : QStar) (n : TreeN) (X : MC W) (Y : MC F) : MC W × MC F :=
  (⟨fun i => (U k n (X.seq i,Y.seq i)).1,
    fun j => TreeN.maxN (X.mod (TreeN.succ j)) (Y.mod (TreeN.succ j)),
    fun j i l hi hl => (p3cw_product_component_bounds q hq hp hq1 hb1 k n
      (X.seq i,Y.seq i) (X.seq l,Y.seq l) j
      (X.cauchy _ i l (TreeN.le_of_maxN_le_left hi) (TreeN.le_of_maxN_le_left hl))
      (Y.cauchy _ i l (TreeN.le_of_maxN_le_right hi) (TreeN.le_of_maxN_le_right hl))).1⟩,
   ⟨fun i => (U k n (X.seq i,Y.seq i)).2,
    fun j => TreeN.maxN (X.mod (TreeN.succ j)) (Y.mod (TreeN.succ j)),
    fun j i l hi hl => (p3cw_product_component_bounds q hq hp hq1 hb1 k n
      (X.seq i,Y.seq i) (X.seq l,Y.seq l) j
      (X.cauchy _ i l (TreeN.le_of_maxN_le_left hi) (TreeN.le_of_maxN_le_left hl))
      (Y.cauchy _ i l (TreeN.le_of_maxN_le_right hi) (TreeN.le_of_maxN_le_right hl))).2⟩)

theorem p3cw_core_mc_resp (k : QStar) (n : TreeN) (X X' : MC W) (Y Y' : MC F)
    (hx : MRel W X X') (hy : MRel F Y Y') :
    MRel W (p3cwCoreMC q hq hp hq1 hb1 k n X Y).1 (p3cwCoreMC q hq hp hq1 hb1 k n X' Y').1 ∧
    MRel F (p3cwCoreMC q hq hp hq1 hb1 k n X Y).2 (p3cwCoreMC q hq hp hq1 hb1 k n X' Y').2 := by
  constructor
  · intro j
    obtain ⟨a,ha⟩ := hx (TreeN.succ j)
    obtain ⟨b,hb⟩ := hy (TreeN.succ j)
    refine ⟨TreeN.maxN a b,fun i hi => ?_⟩
    change (W).sq ((U k n (X.seq i,Y.seq i)).1.sub (U k n (X'.seq i,Y'.seq i)).1) ≤ eps j * eps j
    exact (p3cw_product_component_bounds q hq hp hq1 hb1 k n (X.seq i,Y.seq i) (X'.seq i,Y'.seq i) j
      (ha i (TreeN.le_of_maxN_le_left hi)) (hb i (TreeN.le_of_maxN_le_right hi))).1
  · intro j
    obtain ⟨a,ha⟩ := hx (TreeN.succ j)
    obtain ⟨b,hb⟩ := hy (TreeN.succ j)
    refine ⟨TreeN.maxN a b,fun i hi => ?_⟩
    change (F).sq ((U k n (X.seq i,Y.seq i)).2.sub (U k n (X'.seq i,Y'.seq i)).2) ≤ eps j * eps j
    exact (p3cw_product_component_bounds q hq hp hq1 hb1 k n (X.seq i,Y.seq i) (X'.seq i,Y'.seq i) j
      (ha i (TreeN.le_of_maxN_le_left hi)) (hb i (TreeN.le_of_maxN_le_right hi))).2

def p3cwCoreCompletedIterate (k : QStar) (n : TreeN) : Comp W → Comp F → Comp W × Comp F :=
  Quotient.lift₂ (fun X Y => (cls (p3cwCoreMC q hq hp hq1 hb1 k n X Y).1,
    cls (p3cwCoreMC q hq hp hq1 hb1 k n X Y).2)) (fun _ _ _ _ hx hy => by
      have h := p3cw_core_mc_resp q hq hp hq1 hb1 k n _ _ _ _ hx hy
      exact Prod.ext (Quotient.sound h.1) (Quotient.sound h.2))

theorem p3cw_core_completed_read (k : QStar) (n : TreeN) (X : MC W) (Y : MC F) :
    p3cwCoreCompletedIterate q hq hp hq1 hb1 k n (cls X) (cls Y) =
      (cls (p3cwCoreMC q hq hp hq1 hb1 k n X Y).1,cls (p3cwCoreMC q hq hp hq1 hb1 k n X Y).2) := rfl

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3cw_product_distance_bound
#print axioms LocalStar.Rootless.p3cw_product_component_bounds
#print axioms LocalStar.Rootless.p3cwCoreMC
#print axioms LocalStar.Rootless.p3cw_core_mc_resp
#print axioms LocalStar.Rootless.p3cwCoreCompletedIterate
#print axioms LocalStar.Rootless.p3cw_core_completed_read
