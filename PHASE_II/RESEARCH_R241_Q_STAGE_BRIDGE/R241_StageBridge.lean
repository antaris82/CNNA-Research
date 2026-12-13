import RESEARCH_R228_P55_CLASSIFICATION.R228_ParametricCorrection

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground PolyId

private theorem r241_cert_table_scale : polyCheck
    ((-((PE.one+PE.one)*((PE.var TreeN.zero)*(PE.var (TreeN.succ TreeN.zero)))))+((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))+((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))
    ((PE.var TreeN.zero)*((-((PE.one+PE.one)*(PE.var (TreeN.succ TreeN.zero))))+(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))+(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))) = true := by decide +kernel

private theorem r241_alg_table_scale (e t a d : QStar) :
    -((𝟙+𝟙)*(e*t))+e*a+e*d = e*(-((𝟙+𝟙)*t)+a+d) :=
  polyCheck_sound (ρ := lookup [e,t,a,d]) r241_cert_table_scale

private theorem r241_cert_sq_scale : polyCheck
    (((PE.var TreeN.zero)*(PE.var (TreeN.succ TreeN.zero)))*((PE.var TreeN.zero)*(PE.var (TreeN.succ TreeN.zero))))
    (((PE.var TreeN.zero)*(PE.var TreeN.zero))*((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ TreeN.zero)))) = true := by decide +kernel

private theorem r241_alg_sq_scale (e t : QStar) : (e*t)*(e*t) = (e*e)*(t*t) :=
  polyCheck_sound (ρ := lookup [e,t]) r241_cert_sq_scale

theorem r241_delta_scale {q : TreeN} (i j : Child q) (e t : QStar) :
    FinSum.delta i (e*t) j = e*FinSum.delta i t j := by
  cases Child.decEq j i with
  | isTrue h => rw [FinSum.delta_eq _ h,FinSum.delta_eq _ h]
  | isFalse h => rw [FinSum.delta_ne _ h,FinSum.delta_ne _ h,mul_zero]

theorem r241_q_table_scale (b n : TreeN) (c : Child (r228Q b)) :
    r228QTable b n c = eps (K := QStar) n * r228QTable b TreeN.zero c := by
  unfold r228QTable r228QScale
  rw [eps_zero,one_mul]
  have hm (t : QStar) : natCast (r228Q b) * (eps (K := QStar) n * t) =
      eps (K := QStar) n * (natCast (r228Q b) * t) := by
    rw [← mul_assoc,mul_comm (natCast (K := QStar) (r228Q b)) (eps (K := QStar) n),mul_assoc]
  simp only [hm,r241_delta_scale]
  exact r241_alg_table_scale _ _ _ _

theorem r241_q_table_sq_scale (b n : TreeN) :
    FinSum.sumC (r228Q b) (fun c => r228QTable b n c*r228QTable b n c) =
      (eps (K := QStar) n*eps n)*FinSum.sumC (r228Q b) (fun c => r228QTable b TreeN.zero c*r228QTable b TreeN.zero c) := by
  refine (FinSum.sumC_congr (g := fun c => (eps (K := QStar) n*eps n)*
    (r228QTable b TreeN.zero c*r228QTable b TreeN.zero c)) (fun c => by
      simp only [r241_q_table_scale b n]
      exact r241_alg_sq_scale _ _)).trans ?_
  exact FinSum.sumC_mul_left _ _ _

local instance r241QDecEq : DecidableEq QStar := fun x y => decEqK x y

abbrev r241Q6Parameter : TreeN := TreeN.succ (TreeN.succ TreeN.one)

private theorem r241_cert_point_a : polyCheck
    ((-((PE.one+PE.one)*(PE.var TreeN.zero))+(PE.var (TreeN.succ TreeN.zero)))*(-((PE.one+PE.one)*(PE.var TreeN.zero))+(PE.var (TreeN.succ TreeN.zero))))
    (((PE.one+PE.one)*(PE.one+PE.one))*((PE.var TreeN.zero)*(PE.var TreeN.zero))+((PE.var (TreeN.succ TreeN.zero))+(-(((PE.one+PE.one)*(PE.one+PE.one))*(PE.var TreeN.zero))))*(PE.var (TreeN.succ TreeN.zero))) = true := by decide +kernel

private theorem r241_alg_point_a (t a : QStar) :
    (-((𝟙+𝟙)*t)+a)*(-((𝟙+𝟙)*t)+a) = (𝟙+𝟙)*(𝟙+𝟙)*(t*t)+(a+-((𝟙+𝟙)*(𝟙+𝟙)*t))*a :=
  polyCheck_sound (ρ := lookup [t,a]) r241_cert_point_a

private theorem r241_cert_point_b : polyCheck
    ((-((PE.one+PE.one)*(PE.var TreeN.zero)))*(-((PE.one+PE.one)*(PE.var TreeN.zero))))
    (((PE.one+PE.one)*(PE.one+PE.one))*((PE.var TreeN.zero)*(PE.var TreeN.zero))+((PE.var (TreeN.succ TreeN.zero))+(-(((PE.one+PE.one)*(PE.one+PE.one))*(PE.var TreeN.zero))))*PE.zero) = true := by decide +kernel

private theorem r241_alg_point_b (t a : QStar) :
    (-((𝟙+𝟙)*t))*(-((𝟙+𝟙)*t)) = (𝟙+𝟙)*(𝟙+𝟙)*(t*t)+(a+-((𝟙+𝟙)*(𝟙+𝟙)*t))*𝟘 :=
  polyCheck_sound (ρ := lookup [t,a]) r241_cert_point_b

private theorem r241_cert_table_sum : polyCheck
    ((PE.var TreeN.zero)*(((PE.one+PE.one)*(PE.one+PE.one))*((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ TreeN.zero))))+
      (((PE.var TreeN.zero)*(PE.var (TreeN.succ TreeN.zero)))+(-(((PE.one+PE.one)*(PE.one+PE.one))*(PE.var (TreeN.succ TreeN.zero)))))*
      (((PE.var TreeN.zero)*(PE.var (TreeN.succ TreeN.zero)))+((PE.var TreeN.zero)*(PE.var (TreeN.succ TreeN.zero)))))
    (((PE.one+PE.one)*(PE.var TreeN.zero))*(((PE.var TreeN.zero)+(-(PE.one+PE.one)))*((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ TreeN.zero))))) = true := by decide +kernel

private theorem r241_alg_table_sum (q t : QStar) :
    q*((𝟙+𝟙)*(𝟙+𝟙)*(t*t))+(q*t+-((𝟙+𝟙)*(𝟙+𝟙)*t))*(q*t+q*t) = ((𝟙+𝟙)*q)*((q+-(𝟙+𝟙))*(t*t)) :=
  polyCheck_sound (ρ := lookup [q,t]) r241_cert_table_sum

private theorem r241_q_first_ne_second (b : TreeN) : r228QFirst b ≠ r228QSecond b := by
  intro h
  have hi := congrArg Child.idx h
  change TreeN.zero = TreeN.one at hi
  cases hi

private theorem r241_q_table_point (b n : TreeN) (c : Child (r228Q b)) :
    r228QTable b n c*r228QTable b n c =
      (𝟙+𝟙)*(𝟙+𝟙)*(r228QScale b n*r228QScale b n)+
        (natCast (r228Q b)*r228QScale b n+-((𝟙+𝟙)*(𝟙+𝟙)*r228QScale b n))*
          (FinSum.delta (r228QFirst b) (natCast (r228Q b)*r228QScale b n) c+
            FinSum.delta (r228QSecond b) (natCast (r228Q b)*r228QScale b n) c) := by
  have hD : r228QTable b n c = -((𝟙+𝟙)*r228QScale b n)+
      (FinSum.delta (r228QFirst b) (natCast (r228Q b)*r228QScale b n) c+
        FinSum.delta (r228QSecond b) (natCast (r228Q b)*r228QScale b n) c) := by
    unfold r228QTable
    rw [add_assoc]
  rw [hD]
  cases Child.decEq c (r228QFirst b) with
  | isTrue h1 =>
    have h2 : c ≠ r228QSecond b := fun e => r241_q_first_ne_second b (h1.symm.trans e)
    rw [FinSum.delta_eq _ h1,FinSum.delta_ne _ h2]
    simp only [add_zero]
    exact r241_alg_point_a _ _
  | isFalse h1 =>
    cases Child.decEq c (r228QSecond b) with
    | isTrue h2 =>
      rw [FinSum.delta_ne _ h1,FinSum.delta_eq _ h2]
      simp only [zero_add]
      exact r241_alg_point_a _ _
    | isFalse h2 =>
      rw [FinSum.delta_ne _ h1,FinSum.delta_ne _ h2]
      simp only [add_zero]
      exact r241_alg_point_b _ _

theorem r241_q_table_sq_closed (b n : TreeN) :
    FinSum.sumC (r228Q b) (fun c => r228QTable b n c*r228QTable b n c) =
      ((𝟙+𝟙)*natCast (r228Q b))*((natCast (r228Q b)+-(𝟙+𝟙))*(r228QScale b n*r228QScale b n)) := by
  rw [FinSum.sumC_congr (r241_q_table_point b n),FinSum.sumC_add,LocalStar.sumC_const,
    FinSum.sumC_mul_left,FinSum.sumC_add,FinSum.sumC_delta,FinSum.sumC_delta]
  exact r241_alg_table_sum _ _

theorem r241_eq_mul_inv {y v c : QStar} (hy : y ≠ 𝟘) (h : y*v = c) : v = c*inv y := by
  rw [← h,mul_comm y v,mul_assoc,mul_inv_cancel' hy,mul_one]

private theorem r241_cert_q4_a : polyCheck (((PE.one+PE.one)*(PE.one+(PE.one+(PE.one+(PE.one+PE.zero)))))*((PE.one+(PE.one+(PE.one+(PE.one+PE.zero))))+(-(PE.one+PE.one)))) (((PE.one+PE.one)+(PE.one+PE.one))*((PE.one+PE.one)+(PE.one+PE.one))) = true := by decide +kernel

private theorem r241_cert_n3 : polyCheck (PE.one+(PE.one+(PE.one+PE.zero))) ((PE.one+PE.one)+PE.one) = true := by decide +kernel

private theorem r241_cert_q6_a : polyCheck (((PE.one+PE.one)*(PE.one+(PE.one+(PE.one+(PE.one+(PE.one+(PE.one+PE.zero)))))))*((PE.one+(PE.one+(PE.one+(PE.one+(PE.one+(PE.one+PE.zero))))))+(-(PE.one+PE.one)))) (((PE.one+PE.one)+PE.one)*(((PE.one+PE.one)+(PE.one+PE.one))*((PE.one+PE.one)+(PE.one+PE.one)))) = true := by decide +kernel

private theorem r241_cert_n5 : polyCheck (PE.one+(PE.one+(PE.one+(PE.one+(PE.one+PE.zero))))) ((((PE.one+PE.one)+PE.one)+PE.one)+PE.one) = true := by decide +kernel

private theorem r241_cert_reorder4 : polyCheck (((PE.var TreeN.zero)*(PE.var TreeN.zero))*(((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ TreeN.zero)))*((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))))) ((((PE.var (TreeN.succ TreeN.zero))*(PE.var TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*(((PE.var (TreeN.succ TreeN.zero))*(PE.var TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))) = true := by decide +kernel

private theorem r241_cert_reorder6 : polyCheck (((PE.var TreeN.zero)*(PE.var TreeN.zero))*(((PE.var (TreeN.succ TreeN.zero))*((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))))*((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))) ((PE.var (TreeN.succ TreeN.zero))*((((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(PE.var TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))*(((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(PE.var TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))) = true := by decide +kernel

private theorem r241_alg_q4_a : ((𝟙+𝟙)*natCast (K := QStar) (r228Q TreeN.one))*(natCast (r228Q TreeN.one)+-(𝟙+𝟙)) =
    ((𝟙+𝟙)+(𝟙+𝟙))*((𝟙+𝟙)+(𝟙+𝟙)) :=
  polyCheck_sound (ρ := lookup ([] : List QStar)) r241_cert_q4_a

theorem r241_alg_n3 : natCast (K := QStar) (TreeN.succ (TreeN.succ TreeN.one)) = 𝟙+𝟙+𝟙 :=
  polyCheck_sound (ρ := lookup ([] : List QStar)) r241_cert_n3

private theorem r241_alg_q6_a : ((𝟙+𝟙)*natCast (K := QStar) (r228Q r241Q6Parameter))*(natCast (r228Q r241Q6Parameter)+-(𝟙+𝟙)) =
    (𝟙+𝟙+𝟙)*(((𝟙+𝟙)+(𝟙+𝟙))*((𝟙+𝟙)+(𝟙+𝟙))) :=
  polyCheck_sound (ρ := lookup ([] : List QStar)) r241_cert_q6_a

theorem r241_alg_n5 : natCast (K := QStar) (TreeN.succ (TreeN.succ r241Q6Parameter)) = 𝟙+𝟙+𝟙+𝟙+𝟙 :=
  polyCheck_sound (ρ := lookup ([] : List QStar)) r241_cert_n5

private theorem r241_alg_reorder4 (a b u : QStar) : (a*a)*((b*b)*(u*u)) = ((b*a)*u)*((b*a)*u) :=
  polyCheck_sound (ρ := lookup [a,b,u]) r241_cert_reorder4

private theorem r241_alg_reorder6 (c a b u : QStar) : (c*c)*((a*(b*b))*(u*u)) = a*(((b*c)*u)*((b*c)*u)) :=
  polyCheck_sound (ρ := lookup [c,a,b,u]) r241_cert_reorder6

theorem r241_q4_table_sq_zero :
    FinSum.sumC (r228Q TreeN.one) (fun c => r228QTable TreeN.one TreeN.zero c*r228QTable TreeN.one TreeN.zero c) =
      inv ((𝟙+𝟙+𝟙 : QStar)*(𝟙+𝟙+𝟙)) := by
  rw [r241_q_table_sq_closed]
  unfold r228QScale
  rw [eps_zero,one_mul,r241_alg_n3,← mul_assoc,r241_alg_q4_a]
  have hx : ((𝟙+𝟙)+(𝟙+𝟙))*(𝟙+𝟙+𝟙 : QStar) ≠ 𝟘 := by decide +kernel
  have hy : ((𝟙+𝟙+𝟙 : QStar)*(𝟙+𝟙+𝟙)) ≠ 𝟘 := by decide +kernel
  have hu := mul_inv_cancel' hx
  generalize inv (((𝟙+𝟙)+(𝟙+𝟙))*(𝟙+𝟙+𝟙 : QStar)) = u at hu ⊢
  have key : ((𝟙+𝟙+𝟙 : QStar)*(𝟙+𝟙+𝟙))*((((𝟙+𝟙)+(𝟙+𝟙))*((𝟙+𝟙)+(𝟙+𝟙)))*(u*u)) = 𝟙 := by
    rw [r241_alg_reorder4,hu,mul_one]
  rw [r241_eq_mul_inv hy key,one_mul]

theorem r241_q6_table_sq_zero :
    FinSum.sumC (r228Q r241Q6Parameter) (fun c => r228QTable r241Q6Parameter TreeN.zero c*r228QTable r241Q6Parameter TreeN.zero c) =
      (𝟙+𝟙+𝟙 : QStar)*inv ((𝟙+𝟙+𝟙+𝟙+𝟙)*(𝟙+𝟙+𝟙+𝟙+𝟙)) := by
  rw [r241_q_table_sq_closed]
  unfold r228QScale
  rw [eps_zero,one_mul,r241_alg_n5,← mul_assoc,r241_alg_q6_a]
  have hx : ((𝟙+𝟙)+(𝟙+𝟙))*(𝟙+𝟙+𝟙+𝟙+𝟙 : QStar) ≠ 𝟘 := by decide +kernel
  have hy : ((𝟙+𝟙+𝟙+𝟙+𝟙 : QStar)*(𝟙+𝟙+𝟙+𝟙+𝟙)) ≠ 𝟘 := by decide +kernel
  have hu := mul_inv_cancel' hx
  generalize inv (((𝟙+𝟙)+(𝟙+𝟙))*(𝟙+𝟙+𝟙+𝟙+𝟙 : QStar)) = u at hu ⊢
  have key : ((𝟙+𝟙+𝟙+𝟙+𝟙 : QStar)*(𝟙+𝟙+𝟙+𝟙+𝟙))*(((𝟙+𝟙+𝟙)*(((𝟙+𝟙)+(𝟙+𝟙))*((𝟙+𝟙)+(𝟙+𝟙))))*(u*u)) = 𝟙+𝟙+𝟙 := by
    rw [r241_alg_reorder6,hu,mul_one,mul_one]
  exact r241_eq_mul_inv hy key

theorem r241_q_amplitude_sq_scale (b n : TreeN) :
    FinSum.sumC (r228Q b) (fun c => r228QAmplitude b n c.idx*r228QAmplitude b n c.idx) =
      (eps (K := QStar) n*eps n)*FinSum.sumC (r228Q b) (fun c => r228QTable b TreeN.zero c*r228QTable b TreeN.zero c) := by
  refine (FinSum.sumC_congr (g := fun c => r228QTable b n c*r228QTable b n c) (fun c => by
    have h := congrFun (omegaFiniteSectorAmplitudeTable_extend (TreeN.succ b) (r228QTable b n)) c
    change r228QAmplitude b n c.idx = r228QTable b n c at h
    rw [h])).trans (r241_q_table_sq_scale b n)

theorem r241_q4_amplitude_sq (n : TreeN) :
    FinSum.sumC (r228Q TreeN.one) (fun c => r228QAmplitude TreeN.one n c.idx*r228QAmplitude TreeN.one n c.idx) =
      (eps (K := QStar) n*eps n)*inv ((𝟙+𝟙+𝟙)*(𝟙+𝟙+𝟙)) := by
  rw [r241_q_amplitude_sq_scale,r241_q4_table_sq_zero]

theorem r241_q6_amplitude_sq (n : TreeN) :
    FinSum.sumC (r228Q r241Q6Parameter) (fun c => r228QAmplitude r241Q6Parameter n c.idx*r228QAmplitude r241Q6Parameter n c.idx) =
      (eps (K := QStar) n*eps n)*((𝟙+𝟙+𝟙)*inv ((𝟙+𝟙+𝟙+𝟙+𝟙)*(𝟙+𝟙+𝟙+𝟙+𝟙))) := by
  rw [r241_q_amplitude_sq_scale,r241_q6_table_sq_zero]

theorem r241_q_layer_depth (b n : TreeN) (u : Word (Child (r228Q b)))
    (hu : InL u (r228QLayerWords b n)) : Word.depth u = n := by
  change InL u (mapL (r228QWord b) (omegaSectorWords (TreeN.succ TreeN.one) n)) at hu
  obtain ⟨u',hu',rfl⟩ := inL_mapL_inv hu
  rw [r228_q_word_depth]
  exact omegaSectorWords_depth _ n u' hu'

theorem r241_q_layer_support (b n : TreeN) (w : Word (Child (r228Q b)))
    (hw : Word.depth w ≠ TreeN.succ n) : (r228QLayer b n).fn w = 𝟘 := by
  rw [r228_q_layer_values]
  apply sumL_eq_zero
  intro u hu
  cases w with
  | nil => rfl
  | cons c v =>
    unfold omegaHaarBlockValue
    apply ite_eq_right
    intro hv
    apply hw
    change TreeN.succ (Word.depth v) = TreeN.succ n
    rw [hv,r241_q_layer_depth b n u hu]

theorem r241_q_layer_coeff (b n : TreeN) (u : Word (Child (r228Q b)))
    (hu : InL u (r228QLayerWords b n)) (c : Child (r228Q b)) :
    (r228QLayer b n).fn (c::u) = r228QAmplitude b n c.idx := by
  rw [r228_q_layer_values]
  have he : sumL (r228QLayerWords b n)
      (fun u' => omegaHaarBlockValue u' (r228QAmplitude b n) (c::u)) =
      sumL (r228QLayerWords b n) (fun u' => pt u u' * r228QAmplitude b n c.idx) := by
    apply sumL_congr
    intro u' _
    change (if u = u' then r228QAmplitude b n c.idx else 𝟘) = _
    by_cases h : u = u'
    · subst u'
      rw [ite_eq_left rfl,pt_self,one_mul]
    · rw [ite_eq_right h,pt_ne (fun e => h e.symm),zero_mul]
  rw [he]
  exact sumL_pt_mem (r228_q_layer_words_nodup b n) hu (fun _ => r228QAmplitude b n c.idx)

def r241SectorInput (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex) (X : R174Vector p) :
    OmegaNode TreeN.zero → TreeR QStar :=
  (omegaPinnedRealRebase (omegaHaarNamedEnergyCompletion_pinned p X) a.root).potential

theorem r241_sectorStage_of_geometric (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (X : R174Vector p) (x : OmegaHaarBalancedStage a.b)
    (h : ∀ w : Word (Child (TreeN.succ (TreeN.succ a.b))),
      let v := omegaSelectedWordNode TreeN.zero a.root w
      let e := r241SectorInput p a X v + -omegaHaarStagePotential a.root a.b x v
      e*e ≤ TreeR.ofQ (omegaNoteDecay (TreeN.succ a.b) (Word.depth w))*
        TreeR.ofQ (omegaNoteDecay (TreeN.succ a.b) (Word.depth w))) :
    omegaHaarCompletion_sectorStage p a X = x := by
  exact omegaHaarStageTrace_unique a (r241SectorInput p a X) _ _
    (omegaHaarCompletion_sectorStage_trace p a X)
    (p55C_stageTrace_of_geometricSquareBound a.root a.b (r241SectorInput p a X) x h)

theorem r241_sector_pinned_of_stage (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (X : R174Vector p) (x : OmegaHaarBalancedStage a.b)
    (h : omegaHaarCompletion_sectorStage p a X = x) (v : OmegaNode TreeN.zero) :
    (omegaHaarNamedEnergyCompletion_pinned p (omegaHaarCompletion_reminimize p a X)).potential v =
      omegaHaarStagePotential a.root a.b x v + -omegaHaarStagePotential a.root a.b x p := by
  rw [omegaHaarCompletion_reminimize_pinned,h]
  rfl

end LocalStar.Rootless
