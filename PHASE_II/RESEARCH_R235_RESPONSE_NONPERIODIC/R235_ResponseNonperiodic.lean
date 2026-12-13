import LocalStar.FiveNonSquare
import TreeAnalysis.FoundationsClosure
import Rootless_Global.G565HaarResponseIteration
import Rootless_Global.G637HaarRotationCoordinates
import RESEARCH_R230_P55_COMMUTATOR.R230_CommutatorSupport
import RESEARCH_R234_RESPONSE_STEP.R234_ResponseStepCore

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground PolyId

private theorem r235_cert_odd_step : polyCheck (((-((PE.one+PE.one)+PE.one))*(((PE.var TreeN.zero)+(PE.var TreeN.zero))+PE.one))+(-(((PE.one+PE.one)+(PE.one+PE.one))*(PE.var TreeN.one)))) ((((((-((PE.one+PE.one)+PE.one))*(PE.var TreeN.zero))+(-((PE.one+PE.one)*(PE.var TreeN.one))))+(-(PE.one+PE.one)))+((((-((PE.one+PE.one)+PE.one))*(PE.var TreeN.zero))+(-((PE.one+PE.one)*(PE.var TreeN.one))))+(-(PE.one+PE.one))))+PE.one) = true := by decide +kernel
private theorem r235_alg_odd_step (j k : TreeZ) : (((-((𝟙+𝟙)+𝟙))*((j+j)+𝟙))+(-(((𝟙+𝟙)+(𝟙+𝟙))*k))) = ((((((-((𝟙+𝟙)+𝟙))*j)+(-((𝟙+𝟙)*k)))+(-(𝟙+𝟙)))+((((-((𝟙+𝟙)+𝟙))*j)+(-((𝟙+𝟙)*k)))+(-(𝟙+𝟙))))+𝟙) :=
  polyCheck_sound (ρ := lookup [j, k]) r235_cert_odd_step

private theorem r235_cert_real_rec : polyCheck (((PE.var TreeN.zero)*(((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.one))))+(-((PE.var TreeN.one)*(PE.var (TreeN.succ (TreeN.succ (TreeN.one))))))))+(-((PE.var TreeN.one)*(((PE.var TreeN.one)*(PE.var (TreeN.succ (TreeN.one))))+((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ (TreeN.one))))))))) ((((PE.var TreeN.zero)+(PE.var TreeN.zero))*(((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.one))))+(-((PE.var TreeN.one)*(PE.var (TreeN.succ (TreeN.succ (TreeN.one))))))))+(-((((PE.var TreeN.zero)*(PE.var TreeN.zero))+((PE.var TreeN.one)*(PE.var TreeN.one)))*(PE.var (TreeN.succ (TreeN.one)))))) = true := by decide +kernel
private theorem r235_alg_real_rec (a b x y : TreeR QStar) : ((a*((a*x)+(-(b*y))))+(-(b*((b*x)+(a*y))))) = (((a+a)*((a*x)+(-(b*y))))+(-(((a*a)+(b*b))*x))) :=
  polyCheck_sound (ρ := lookup [a, b, x, y]) r235_cert_real_rec

private theorem r235_cert_scaled_rec : polyCheck ((((PE.var TreeN.one)+(PE.var TreeN.one))+((PE.var TreeN.one)+(PE.var TreeN.one)))*((((PE.var TreeN.zero)+(PE.var TreeN.zero))*(PE.var (TreeN.succ (TreeN.one))))+(-(PE.var (TreeN.succ (TreeN.succ (TreeN.one))))))) (((((PE.var TreeN.zero)+(PE.var TreeN.zero))+((PE.var TreeN.zero)+(PE.var TreeN.zero)))*(((PE.var TreeN.one)+(PE.var TreeN.one))*(PE.var (TreeN.succ (TreeN.one)))))+(-(((PE.one+PE.one)+(PE.one+PE.one))*((PE.var TreeN.one)*(PE.var (TreeN.succ (TreeN.succ (TreeN.one)))))))) = true := by decide +kernel
private theorem r235_alg_scaled_rec (a d x y : TreeR QStar) : (((d+d)+(d+d))*(((a+a)*x)+(-y))) = ((((a+a)+(a+a))*((d+d)*x))+(-(((𝟙+𝟙)+(𝟙+𝟙))*(d*y)))) :=
  polyCheck_sound (ρ := lookup [a, d, x, y]) r235_cert_scaled_rec

private theorem r235_cert_four_cos : polyCheck ((((PE.var TreeN.zero)+(-PE.one))+((PE.var TreeN.zero)+(-PE.one)))+(((PE.var TreeN.zero)+(-PE.one))+((PE.var TreeN.zero)+(-PE.one)))) ((((PE.var TreeN.zero)+(PE.var TreeN.zero))+((PE.var TreeN.zero)+(PE.var TreeN.zero)))+(-((PE.one+PE.one)+(PE.one+PE.one)))) = true := by decide +kernel
private theorem r235_alg_four_cos (h : TreeR QStar) : (((h+(-𝟙))+(h+(-𝟙)))+((h+(-𝟙))+(h+(-𝟙)))) = (((h+h)+(h+h))+(-((𝟙+𝟙)+(𝟙+𝟙)))) :=
  polyCheck_sound (ρ := lookup [h]) r235_cert_four_cos

private theorem r235_cert_one_minus_four : polyCheck (PE.one+(-((PE.one+PE.one)+(PE.one+PE.one)))) (-((PE.one+PE.one)+PE.one)) = true := by decide +kernel
private theorem r235_alg_one_minus_four : ((𝟙 : TreeR QStar)+(-((𝟙+𝟙)+(𝟙+𝟙)))) = (-((𝟙+𝟙)+𝟙)) :=
  polyCheck_sound (ρ := lookup []) r235_cert_one_minus_four

private theorem r235_cert_four_mul : polyCheck (((PE.one+PE.one)+(PE.one+PE.one))*(PE.var TreeN.zero)) (((PE.var TreeN.zero)+(PE.var TreeN.zero))+((PE.var TreeN.zero)+(PE.var TreeN.zero))) = true := by decide +kernel
private theorem r235_alg_four_mul (a : TreeR QStar) : (((𝟙+𝟙)+(𝟙+𝟙))*a) = ((a+a)+(a+a)) :=
  polyCheck_sound (ρ := lookup [a]) r235_cert_four_mul

abbrev r235TwoZ : TreeZ := 𝟙+𝟙
abbrev r235ThreeZ : TreeZ := r235TwoZ+𝟙
abbrev r235FourZ : TreeZ := r235TwoZ+r235TwoZ

def r235TraceStep (p : TreeZ × TreeZ) : TreeZ × TreeZ :=
  (p.2, (-r235ThreeZ)*p.2 + -(r235FourZ*p.1))

def r235TracePair (n : TreeN) : TreeZ × TreeZ :=
  UnaryPath.iterate r235TraceStep n (r235TwoZ,-r235ThreeZ)

theorem r235_trace_succ (n : TreeN) : r235TracePair (TreeN.succ n) = r235TraceStep (r235TracePair n) := rfl

theorem r235_trace_next_odd (n : TreeN) : ∃ j : TreeZ, (r235TracePair n).2 = j+j+𝟙 := by
  induction n with
  | nil => exact ⟨-r235TwoZ, by decide +kernel⟩
  | cons u n ih =>
    cases u
    obtain ⟨j,hj⟩ := ih
    let k := (r235TracePair n).1
    refine ⟨(-r235ThreeZ)*j + -(r235TwoZ*k) + -r235TwoZ, ?_⟩
    change (-r235ThreeZ)*(r235TracePair n).2 + -(r235FourZ*k) = _
    rw [hj]
    exact r235_alg_odd_step j k

theorem r235_trace_odd (n : TreeN) : ∃ j : TreeZ, (r235TracePair (TreeN.succ n)).1 = j+j+𝟙 :=
  r235_trace_next_odd n

abbrev r235Embed (z : TreeZ) : TreeR QStar := TreeR.ofZRα z

theorem r235_embed_add (x y : TreeZ) : r235Embed (x+y) = r235Embed x+r235Embed y :=
  TreeR.ofZRα_add x y

theorem r235_embed_mul (x y : TreeZ) : r235Embed (x*y) = r235Embed x*r235Embed y :=
  TreeR.ofZRα_mul x y

theorem r235_embed_neg (x : TreeZ) : r235Embed (-x) = -r235Embed x :=
  TreeR.ofZRα_neg x

theorem r235_embed_two : r235Embed r235TwoZ = (𝟙:TreeR QStar)+𝟙 :=
  r235_embed_add 𝟙 𝟙

theorem r235_embed_three : r235Embed r235ThreeZ = ((𝟙:TreeR QStar)+𝟙)+𝟙 := by
  exact (r235_embed_add r235TwoZ 𝟙).trans (congrArg (fun a : TreeR QStar => a+𝟙) r235_embed_two)

theorem r235_embed_four : r235Embed r235FourZ = ((𝟙:TreeR QStar)+𝟙)+(𝟙+𝟙) := by
  exact (r235_embed_add r235TwoZ r235TwoZ).trans (congrArg (fun a : TreeR QStar => a+a) r235_embed_two)

def r235Den (n : TreeN) : TreeR QStar := r235Embed (TreeZ.ofN (twoPow (TreeN.succ n)))

theorem r235_den_succ (n : TreeN) : r235Den (TreeN.succ n) = r235Den n+r235Den n := by
  unfold r235Den
  rw [twoPow_succ (TreeN.succ n),TreeZ.ofN_add,r235_embed_add]

theorem r235_den_even (n : TreeN) : ∃ j : TreeZ, TreeZ.ofN (twoPow (TreeN.succ n)) = j+j :=
  ⟨TreeZ.ofN (twoPow n), (congrArg TreeZ.ofN (twoPow_succ n)).trans (TreeZ.ofN_add _ _)⟩

def r235Powers (n : TreeN) : r173RotationCoord :=
  UnaryPath.iterate (r173RotationMul (r234Cos,r234Sin)) n r173RotationOne

theorem r235_power_succ (n : TreeN) : r235Powers (TreeN.succ n) = r173RotationMul (r234Cos,r234Sin) (r235Powers n) := rfl

theorem r235_power_one : r235Powers TreeN.one = (r234Cos,r234Sin) :=
  r173Rotation_mul_one (r234Cos,r234Sin)

theorem r235_cos_recurrence (n : TreeN) :
    (r235Powers (TreeN.succ (TreeN.succ n))).1 =
      (r234Cos+r234Cos)*(r235Powers (TreeN.succ n)).1 + -(r235Powers n).1 := by
  change r234Cos*(r234Cos*(r235Powers n).1 + -(r234Sin*(r235Powers n).2)) +
    -(r234Sin*(r234Sin*(r235Powers n).1+r234Cos*(r235Powers n).2)) = _
  refine (r235_alg_real_rec r234Cos r234Sin (r235Powers n).1 (r235Powers n).2).trans ?_
  rw [r234_rotation_unit,one_mul]
  rfl

theorem r235_four_cos : (r234Cos+r234Cos)+(r234Cos+r234Cos) = r235Embed (-r235ThreeZ) := by
  let h : TreeR QStar := TreeR.ofQ (eps (K := QStar) (TreeN.succ TreeN.one))
  have h1 : h+h = TreeR.ofQ (eps (K := QStar) TreeN.one) :=
    (TreeR.ofQ_add _ _).symm.trans (congrArg TreeR.ofQ (eps_succ_add (K := QStar) TreeN.one))
  have h2 : TreeR.ofQ (eps (K := QStar) TreeN.one) + TreeR.ofQ (eps (K := QStar) TreeN.one) = (𝟙 : TreeR QStar) :=
    (TreeR.ofQ_add _ _).symm.trans ((congrArg TreeR.ofQ (eps_succ_add (K := QStar) TreeN.zero)).trans
      (congrArg TreeR.ofQ (eps_zero (K := QStar))))
  have h4 : (h+h)+(h+h) = (𝟙 : TreeR QStar) :=
    (congrArg (fun a : TreeR QStar => a+a) h1).trans h2
  have hc : r234Cos = h + -𝟙 := by
    rw [r234_cos_dyadic,TreeR.ofQ_add,TreeR.ofQ_neg,TreeR.ofQ_one]
  rw [hc,r235_alg_four_cos,h4,r235_embed_neg,r235_embed_three] <;> exact r235_alg_one_minus_four

theorem r235_scaled_recurrence (n : TreeN) :
    r235Den (TreeN.succ (TreeN.succ n))*(r235Powers (TreeN.succ (TreeN.succ n))).1 =
      r235Embed (-r235ThreeZ)*(r235Den (TreeN.succ n)*(r235Powers (TreeN.succ n)).1) +
      -(r235Embed r235FourZ*(r235Den n*(r235Powers n).1)) := by
  rw [r235_cos_recurrence n,r235_den_succ (TreeN.succ n),r235_den_succ n]
  refine (r235_alg_scaled_rec r234Cos (r235Den n) (r235Powers (TreeN.succ n)).1 (r235Powers n).1).trans ?_
  rw [r235_four_cos,r235_embed_four]

theorem r235_trace_embedding (n : TreeN) :
    r235Embed (r235TracePair n).1 = r235Den n*(r235Powers n).1 ∧
    r235Embed (r235TracePair n).2 = r235Den (TreeN.succ n)*(r235Powers (TreeN.succ n)).1 := by
  induction n with
  | nil =>
    constructor
    · change r235Embed r235TwoZ = r235Den TreeN.zero * 𝟙
      exact (mul_one (r235Den TreeN.zero)).symm
    · change r235Embed (-r235ThreeZ) = r235Den TreeN.one*(r235Powers TreeN.one).1
      rw [r235_power_one,show r235Den TreeN.one = r235Den TreeN.zero + r235Den TreeN.zero from r235_den_succ TreeN.zero]
      have hd : r235Den TreeN.zero = (𝟙 : TreeR QStar)+𝟙 := r235_embed_two
      exact r235_four_cos.symm.trans ((r235_alg_four_mul r234Cos).symm.trans (congrArg (fun d : TreeR QStar => (d+d)*r234Cos) hd).symm)
  | cons u n ih =>
    cases u
    constructor
    · exact ih.2
    · change r235Embed ((-r235ThreeZ)*(r235TracePair n).2 + -(r235FourZ*(r235TracePair n).1)) =
        r235Den (TreeN.succ (TreeN.succ n))*(r235Powers (TreeN.succ (TreeN.succ n))).1
      rw [r235_embed_add,r235_embed_mul (-r235ThreeZ),r235_embed_neg (r235FourZ*(r235TracePair n).1),
        r235_embed_mul r235FourZ,ih.1,ih.2]
      exact (r235_scaled_recurrence n).symm

theorem r235_positive_power_cos_ne_one (n : TreeN) : (r235Powers (TreeN.succ n)).1 ≠ 𝟙 := by
  intro h
  have he := (r235_trace_embedding (TreeN.succ n)).1
  rw [h,mul_one] at he
  have hz : (r235TracePair (TreeN.succ n)).1 = TreeZ.ofN (twoPow (TreeN.succ (TreeN.succ n))) :=
    TreeR.ofZRα_injective he
  obtain ⟨j,hj⟩ := r235_trace_odd n
  obtain ⟨k,hk⟩ := r235_den_even (TreeN.succ n)
  exact FiveSq.z_even_ne_odd k j (hk.symm.trans (hz.symm.trans hj))

abbrev r235Iter (o : OmegaNode TreeN.zero) :=
  omegaHaarCompletion_responseIterate o (omegaHaarWitnessBinaryIndex o) (omegaHaarWitnessTernaryIndex o)

theorem r235_iter_plane_witness (o : OmegaNode TreeN.zero) (n : TreeN) :
    r235Iter o n (r230Plane o 𝟙 𝟘) = r230Plane o (r235Powers n).1 (r235Powers n).2 := by
  induction n with
  | nil => rfl
  | cons u n ih =>
    cases u
    change r234T o (r235Iter o n (r230Plane o 𝟙 𝟘)) = _
    exact (congrArg (r234T o) ih).trans (r234_T_plane o _ _)

theorem r235_response_witness_no_return (o : OmegaNode TreeN.zero) (n : TreeN) :
    r235Iter o (TreeN.succ n) (r230Plane o 𝟙 𝟘) ≠ r230Plane o 𝟙 𝟘 := by
  intro h
  have he := (r235_iter_plane_witness o (TreeN.succ n)).symm.trans h
  exact r235_positive_power_cos_ne_one n (r230_plane_injective o _ _ _ _ he).1

theorem r235_response_no_positive_period (o : OmegaNode TreeN.zero) (n : TreeN) :
    ¬ (∀ X : R174Vector o, r235Iter o (TreeN.succ n) X = X) := by
  intro h
  exact r235_response_witness_no_return o n (h (r230Plane o 𝟙 𝟘))

end LocalStar.Rootless
