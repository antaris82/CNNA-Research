import RESEARCH_R235_RESPONSE_NONPERIODIC.R235_ResponseNonperiodic

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open LocalStar.PolyId

private def va : PE := PE.var TreeN.zero
private def vy : PE := PE.var TreeN.one
private def vc : PE := PE.var (TreeN.succ TreeN.one)
private def vx : PE := PE.var (TreeN.succ (TreeN.succ TreeN.one))

private theorem ff_foil_sturm_odd_cert :
    polyCheck ((va+va+PE.one)*(vy+vy+PE.one)+ -((vc+vc)*vx))
      ((va*vy+va*vy+va+vy+ -(vc*vx))+(va*vy+va*vy+va+vy+ -(vc*vx))+PE.one) = true := by decide +kernel

theorem ff_foil_sturm_odd_step (a y c x : TreeZ) :
    ∃ k : TreeZ, (a+a+𝟙)*(y+y+𝟙)+ -((c+c)*x) = k+k+𝟙 :=
  ⟨a*y+a*y+a+y+ -(c*x), polyCheck_sound (ρ := lookup [a,y,c,x]) ff_foil_sturm_odd_cert⟩

def ffFoilSturmStep (a c : TreeZ) (v : TreeZ × TreeZ) : TreeZ × TreeZ :=
  (v.2, a*v.2 + -(c*v.1))

def ffFoilSturmPair (a c : TreeZ) (n : TreeN) : TreeZ × TreeZ :=
  UnaryPath.iterate (ffFoilSturmStep a c) n (𝟙,a)

theorem ff_foil_sturm_pair_odd (a c : TreeZ) (n : TreeN) :
    (∃ j : TreeZ, (ffFoilSturmPair (a+a+𝟙) (c+c) n).1 = j+j+𝟙) ∧
    (∃ j : TreeZ, (ffFoilSturmPair (a+a+𝟙) (c+c) n).2 = j+j+𝟙) := by
  induction n with
  | nil =>
    exact ⟨⟨𝟘, by change (𝟙 : TreeZ) = 𝟘+𝟘+𝟙; rw [zero_add,zero_add]⟩,⟨a,rfl⟩⟩
  | cons u n ih =>
    cases u
    obtain ⟨j,hj⟩ := ih.2
    constructor
    · exact ⟨j,hj⟩
    · change ∃ k : TreeZ, (a+a+𝟙)*(ffFoilSturmPair (a+a+𝟙) (c+c) n).2 +
          -((c+c)*(ffFoilSturmPair (a+a+𝟙) (c+c) n).1) = k+k+𝟙
      rw [hj]
      exact ff_foil_sturm_odd_step a j c _

theorem ff_foil_sturm_pair_nonzero (a c : TreeZ) (n : TreeN) :
    (ffFoilSturmPair (a+a+𝟙) (c+c) n).1 ≠ 𝟘 ∧
    (ffFoilSturmPair (a+a+𝟙) (c+c) n).2 ≠ 𝟘 := by
  have h := ff_foil_sturm_pair_odd a c n
  obtain ⟨j,hj⟩ := h.1
  obtain ⟨k,hk⟩ := h.2
  constructor
  · intro hz
    rw [hz] at hj
    exact FiveSq.z_even_ne_odd 𝟘 j ((zero_add (𝟘 : TreeZ)).trans hj)
  · intro hz
    rw [hz] at hk
    exact FiveSq.z_even_ne_odd 𝟘 k ((zero_add (𝟘 : TreeZ)).trans hk)

def ffFoilSturmNative (m n : TreeN) : TreeZ × TreeZ :=
  let a := (r235TracePair (TreeN.succ m)).1
  let b := TreeZ.ofN (twoPow (TreeN.succ m))
  ffFoilSturmPair a (b*b) n

theorem ff_foil_sturm_native_nonzero (m n : TreeN) :
    (ffFoilSturmNative m n).1 ≠ 𝟘 ∧ (ffFoilSturmNative m n).2 ≠ 𝟘 := by
  obtain ⟨j,hj⟩ := r235_trace_odd m
  obtain ⟨k,hk⟩ := r235_den_even m
  unfold ffFoilSturmNative; dsimp only
  rw [hj,hk,left_distrib]
  exact ff_foil_sturm_pair_nonzero j ((k+k)*k) n

def ffFoilSturmNeg (z : TreeZ) : Bool :=
  match TreeZ.sign z with
  | .zero _ => false
  | .pos _ _ => false
  | .neg _ _ => true

def ffFoilSturmCountStep (a c : TreeZ) (v : (TreeZ × TreeZ) × TreeN) : (TreeZ × TreeZ) × TreeN :=
  (ffFoilSturmStep a c v.1,
    if ffFoilSturmNeg v.1.1 = ffFoilSturmNeg v.1.2 then v.2 else TreeN.succ v.2)

def ffFoilSturmCount (a c : TreeZ) (n : TreeN) : (TreeZ × TreeZ) × TreeN :=
  UnaryPath.iterate (ffFoilSturmCountStep a c) n ((𝟙,a),TreeN.zero)

theorem ff_foil_sturm_count_pair (a c : TreeZ) (n : TreeN) :
    (ffFoilSturmCount a c n).1 = ffFoilSturmPair a c n := by
  induction n with
  | nil => rfl
  | cons u n ih =>
    cases u
    change ffFoilSturmStep a c (ffFoilSturmCount a c n).1 = ffFoilSturmStep a c (ffFoilSturmPair a c n)
    exact congrArg (ffFoilSturmStep a c) ih

def ffFoilSturmVariations (a c : TreeZ) (n : TreeN) : TreeN := (ffFoilSturmCount a c n).2

def ffFoilSturmNativeVariations (m denPred : TreeN) : TreeN :=
  let a := (r235TracePair (TreeN.succ m)).1
  let b := TreeZ.ofN (twoPow (TreeN.succ m))
  ffFoilSturmVariations a (b*b) denPred

def ffFoilSturmBelow (m numerator denPred : TreeN) : Bool :=
  decide (TreeN.PathLT (ffFoilSturmNativeVariations m denPred) numerator)

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_foil_sturm_odd_step
#print axioms LocalStar.Rootless.ff_foil_sturm_pair_odd
#print axioms LocalStar.Rootless.ff_foil_sturm_pair_nonzero
#print axioms LocalStar.Rootless.ff_foil_sturm_native_nonzero

#print axioms LocalStar.Rootless.ff_foil_sturm_count_pair
