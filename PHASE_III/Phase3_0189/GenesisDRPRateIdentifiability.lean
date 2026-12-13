import Phase3_0189.GenesisDRPExclusiveRecord

open CSR CRing TField TOField TreeR LocalStar.PolyId
namespace LocalStar.Rootless

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "En" => omegaHaarCompletion_energy
local notation "E" => ffDRPRecordE
local notation "G" => ffDRPRecordGain

def ffDRPAxisEnsemble : List (F × F) := [(𝟙,𝟘),(𝟙,𝟘),(𝟘,𝟙),(𝟘,𝟙)]

def ffDRPCoherentEnsemble (a b : F) : List (F × F) :=
    [(a,b),(a,-b),(b,a),(b,-a)]

def ffDRPEnsembleSum (q : F → F → F) : List (F × F) → F
    | [] => 𝟘
    | (a,b)::t => q a b + ffDRPEnsembleSum q t

def ffDRPQuad (k l m a b : F) : F := k*(a*a) + l*(a*b) + m*(b*b)

private def x₀ : PE := PE.var o
private def x₁ : PE := PE.var (s o)
private def x₂ : PE := PE.var (s (s o))
private theorem drp_quad_pair_cert :
    polyCheck ((x₀+x₁+x₂)+(x₀+(-x₁)+x₂)) ((x₀+x₀)+(x₂+x₂)) = true := by decide +kernel

private theorem drp_quad_sign_pair (k l m a b : F) :
    ffDRPQuad k l m a b + ffDRPQuad k l m a (-b) =
        (k+k)*(a*a)+(m+m)*(b*b) := by
    unfold ffDRPQuad
    rw [neg_mul_neg,mul_neg,mul_neg,right_distrib,right_distrib]
    exact polyCheck_sound (ρ := lookup [k*(a*a),l*(a*b),m*(b*b)]) drp_quad_pair_cert

theorem ff_drp_axis_quad_sum (k l m : F) :
    ffDRPEnsembleSum (ffDRPQuad k l m) ffDRPAxisEnsemble = k+(k+(m+(m+𝟘))) := by
    simp only [ffDRPEnsembleSum,ffDRPAxisEnsemble,ffDRPQuad,mul_one,mul_zero,add_zero,zero_add]

theorem ff_drp_coherent_quad_sum (k l m a b : F) :
    ffDRPEnsembleSum (ffDRPQuad k l m) (ffDRPCoherentEnsemble a b) =
      (k+(k+(m+(m+𝟘))))*(a*a+b*b) := by
    change ffDRPQuad k l m a b + (ffDRPQuad k l m a (-b) +
        (ffDRPQuad k l m b a + (ffDRPQuad k l m b (-a) + 𝟘))) = _
    rw [add_zero,← add_assoc (ffDRPQuad k l m a b) (ffDRPQuad k l m a (-b)),
        drp_quad_sign_pair,drp_quad_sign_pair]
    simp only [add_zero,left_distrib,right_distrib,add_assoc,add_comm,add_left_comm]

theorem ff_drp_ensemble_same_quadratics (k l m a b : F) (hu : a*a+b*b = 𝟙) :
    ffDRPEnsembleSum (ffDRPQuad k l m) ffDRPAxisEnsemble =
      ffDRPEnsembleSum (ffDRPQuad k l m) (ffDRPCoherentEnsemble a b) := by
    rw [ff_drp_axis_quad_sum,ff_drp_coherent_quad_sum,hu,mul_one]

private theorem rate_coeff_ne : ffDRPExclusiveA ≠ 𝟘 ∧ ffDRPExclusiveB ≠ 𝟘 := by
    unfold ffDRPExclusiveA ffDRPExclusiveB
    rw [← TreeR.ofQ_zero]
    constructor <;> intro he
    · exact (of_decide_eq_false (inst := decEqK _ _) (by decide +kernel)) (TreeR.ofQ_injective he)
    · exact (of_decide_eq_false (inst := decEqK _ _) (by decide +kernel)) (TreeR.ofQ_injective he)

private theorem rate_coeff_unit (p : N) (g : FFLateralSite) (h : g.arity = o) :
    ffDRPExclusiveA*ffDRPExclusiveA + ffDRPExclusiveB*ffDRPExclusiveB = 𝟙 := by
    let f := TreeN.one
    let k := G g f
    have hf : TreeN.PathLE g.arity f := h.symm ▸ TreeN.zero_le f
    have he := (ff_drp_same_source_energy_two_records p g h o).1
    rw [ff_drp_calibrated_source_energy p g h f hf,ff_drp_calibrated_source_energy p g h f hf,
        ← left_distrib,mul_one,mul_one,mul_zero,mul_zero,add_zero] at he
    exact TreeR.mul_left_cancel_of_ne (ff_drp_binary_ternary_gain_nonzero g h)
      (he.trans (mul_one k).symm)

private theorem rate_record_quad (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (hf : TreeN.PathLE g.arity f) (n : TreeN) (lane : Bool) (a b : F) :
    E p g f a b n lane =
      (if lane then ffDRPQuad 𝟘 𝟘 (G g f) else ffDRPQuad (G g f) 𝟘 𝟘) a b := by
    have hh := ff_drp_source_calibrated_register_energy p g h f hf a b n
    cases lane
    · change _ = ffDRPQuad (G g f) 𝟘 𝟘 a b
      rw [ffDRPQuad,zero_mul,zero_mul,add_zero,add_zero]
      exact hh.1
    · change _ = ffDRPQuad 𝟘 𝟘 (G g f) a b
      rw [ffDRPQuad,zero_mul,zero_mul,zero_add,zero_add]
      exact hh.2

private theorem rate_sum_congr (q r : F → F → F) (he : ∀ a b, q a b = r a b)
    (xs : List (F × F)) : ffDRPEnsembleSum q xs = ffDRPEnsembleSum r xs := by
    induction xs with
    | nil => rfl
    | cons ab xs ih =>
        obtain ⟨a,b⟩ := ab
        rw [ffDRPEnsembleSum,ffDRPEnsembleSum,he,ih]

theorem ff_drp_native_equal_mean_weight (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (hf : TreeN.PathLE g.arity f) (n : TreeN) (lane : Bool) :
    let read := fun a b => E p g f a b n lane
    let a := ffDRPExclusiveA
    let b := ffDRPExclusiveB
    ffDRPEnsembleSum read ffDRPAxisEnsemble = G g f + G g f ∧
      ffDRPEnsembleSum read (ffDRPCoherentEnsemble a b) = G g f + G g f := by
    dsimp only
    rw [rate_sum_congr _ _ (rate_record_quad p g h f hf n lane) ffDRPAxisEnsemble,
        rate_sum_congr _ _ (rate_record_quad p g h f hf n lane) (ffDRPCoherentEnsemble _ _)]
    cases lane
    · change ffDRPEnsembleSum (ffDRPQuad (G g f) 𝟘 𝟘) _ = _ ∧
        ffDRPEnsembleSum (ffDRPQuad (G g f) 𝟘 𝟘) _ = _
      rw [← ff_drp_ensemble_same_quadratics _ _ _ _ _ (rate_coeff_unit p g h),
          ff_drp_axis_quad_sum,zero_add,add_zero,add_zero]
      exact ⟨rfl,rfl⟩
    · change ffDRPEnsembleSum (ffDRPQuad 𝟘 𝟘 (G g f)) _ = _ ∧
        ffDRPEnsembleSum (ffDRPQuad 𝟘 𝟘 (G g f)) _ = _
      rw [← ff_drp_ensemble_same_quadratics _ _ _ _ _ (rate_coeff_unit p g h),
          ff_drp_axis_quad_sum,add_zero,zero_add,zero_add]
      exact ⟨rfl,rfl⟩

private theorem rate_minus_nonzero (a : F) (ha : a ≠ 𝟘) : -a ≠ 𝟘 := by
    intro hz
    have hh := congrArg (fun v : F => -v) hz
    rw [neg_neg,neg_zero] at hh
    exact ha hh

theorem ff_drp_axis_ensemble_one (p : N) (g : FFLateralSite) (h : g.arity = o)
    (n : TreeN) (ab : F × F) (hm : ab ∈ ffDRPAxisEnsemble) :
    FFDRPExactlyOne (E p g TreeN.one ab.1 ab.2 n false ≠ 𝟘)
      (E p g TreeN.one ab.1 ab.2 n true ≠ 𝟘) := by
    let f := TreeN.one
    have hf : TreeN.PathLE g.arity f := h.symm ▸ TreeN.zero_le f
    have hn := ff_drp_binary_ternary_gain_nonzero g h
    have h₀ : FFDRPExactlyOne (E p g f 𝟙 𝟘 n false ≠ 𝟘) (E p g f 𝟙 𝟘 n true ≠ 𝟘) := by
        rw [rate_record_quad p g h f hf n false,rate_record_quad p g h f hf n true]
        change FFDRPExactlyOne (ffDRPQuad (G g f) 𝟘 𝟘 𝟙 𝟘 ≠ 𝟘) (ffDRPQuad 𝟘 𝟘 (G g f) 𝟙 𝟘 ≠ 𝟘)
        simp only [ffDRPQuad,mul_one,mul_zero,add_zero]
        exact .inl ⟨hn,fun k => k rfl⟩
    have h₁ : FFDRPExactlyOne (E p g f 𝟘 𝟙 n false ≠ 𝟘) (E p g f 𝟘 𝟙 n true ≠ 𝟘) := by
        rw [rate_record_quad p g h f hf n false,rate_record_quad p g h f hf n true]
        change FFDRPExactlyOne (ffDRPQuad (G g f) 𝟘 𝟘 𝟘 𝟙 ≠ 𝟘) (ffDRPQuad 𝟘 𝟘 (G g f) 𝟘 𝟙 ≠ 𝟘)
        simp only [ffDRPQuad,mul_one,mul_zero,add_zero,zero_add]
        exact .inr ⟨hn,fun k => k rfl⟩
    simp only [ffDRPAxisEnsemble,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with he | he | he | he
    · exact he.symm ▸ h₀
    · exact he.symm ▸ h₀
    · exact he.symm ▸ h₁
    · exact he.symm ▸ h₁

theorem ff_drp_coherent_ensemble_two (p : N) (g : FFLateralSite) (h : g.arity = o)
    (n : TreeN) (ab : F × F) (hm : ab ∈ ffDRPCoherentEnsemble ffDRPExclusiveA ffDRPExclusiveB) :
    E p g TreeN.one ab.1 ab.2 n false ≠ 𝟘 ∧ E p g TreeN.one ab.1 ab.2 n true ≠ 𝟘 := by
    have h₀ : ab.1 ≠ 𝟘 ∧ ab.2 ≠ 𝟘 := by
        simp only [ffDRPCoherentEnsemble,List.mem_cons,List.not_mem_nil,or_false] at hm
        obtain ⟨ha,hb⟩ := rate_coeff_ne
        rcases hm with he | he | he | he <;> rw [he]
        · exact ⟨ha,hb⟩
        · exact ⟨ha,rate_minus_nonzero _ hb⟩
        · exact ⟨hb,ha⟩
        · exact ⟨hb,rate_minus_nonzero _ ha⟩
    let f := TreeN.one
    have hf : TreeN.PathLE g.arity f := h.symm ▸ TreeN.zero_le f
    obtain ⟨hl,hr,_,_,_⟩ := ff_drp_calibrated_both_permanent p g h f hf
        (ff_drp_binary_ternary_gain_nonzero g h) ab.1 ab.2 h₀.1 h₀.2 n
    exact ⟨hl,hr⟩

private theorem rate_product_quad (r t x y a b : F) :
    (a*r+b*t)*(a*x+b*y) = ffDRPQuad (r*x) (r*y+t*x) (t*y) a b := by
    simp only [ffDRPQuad,left_distrib,mul_comm,mul_left_comm,add_assoc,add_comm]

local notation "B" => omegaHaarCompletion_pair

theorem ff_drp_actual_source_same_probe_moments (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (hf : TreeN.PathLE g.arity f) (z w : OmegaHaarNamedEnergyCompletion p) :
    let M := fun a b => B p z (ffDRPSourceOnly p g f a b) * B p w (ffDRPSourceOnly p g f a b)
    ffDRPEnsembleSum M ffDRPAxisEnsemble =
      ffDRPEnsembleSum M (ffDRPCoherentEnsemble ffDRPExclusiveA ffDRPExclusiveB) := by
    dsimp only
    let u := ffDRPSourceOnly p g f 𝟙 𝟘
    let v := ffDRPSourceOnly p g f 𝟘 𝟙
    let k := B p z u * B p w u
    let l := B p z u * B p w v + B p z v * B p w u
    let m := B p z v * B p w v
    have hh (a b : F) : B p z (ffDRPSourceOnly p g f a b) * B p w (ffDRPSourceOnly p g f a b) =
        ffDRPQuad k l m a b := by
        have hx := ff_drp_source_span p g h f hf a b
        rw [hx,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
            omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
            omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right]
        change (a*B p z u+b*B p z v)*(a*B p w u+b*B p w v) = ffDRPQuad k l m a b
        exact rate_product_quad (B p z u) (B p z v) (B p w u) (B p w v) a b
    rw [rate_sum_congr _ _ hh ffDRPAxisEnsemble,rate_sum_congr _ _ hh (ffDRPCoherentEnsemble _ _)]
    exact ff_drp_ensemble_same_quadratics k l m _ _ (rate_coeff_unit p g h)

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_drp_axis_quad_sum
#print axioms LocalStar.Rootless.ff_drp_coherent_quad_sum
#print axioms LocalStar.Rootless.ff_drp_ensemble_same_quadratics
#print axioms LocalStar.Rootless.ff_drp_native_equal_mean_weight
#print axioms LocalStar.Rootless.ff_drp_axis_ensemble_one
#print axioms LocalStar.Rootless.ff_drp_coherent_ensemble_two

#print axioms LocalStar.Rootless.ff_drp_actual_source_same_probe_moments
