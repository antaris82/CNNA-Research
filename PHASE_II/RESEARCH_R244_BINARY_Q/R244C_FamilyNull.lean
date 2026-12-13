import RESEARCH_R229_P55_SPECTRAL_CLASSIFICATION.R229_MiddleRank
import RESEARCH_R240_ROTATION_ORDERS.R240_ConcretePairs
import RESEARCH_R228_P55_CLASSIFICATION.R228_ParametricCorrection
import RESEARCH_R242_BINARY_RETURN.R242_AncestorInput
import RESEARCH_R242_BINARY_RETURN.R242_QLiftBridge
import RESEARCH_R242_BINARY_RETURN.R242_ReturnProfiles
import RESEARCH_R242_BINARY_RETURN.R242C_QLift
import RESEARCH_R243_CONCRETE_MODES.R243_ConcreteModes
import RESEARCH_R244_BINARY_Q.R244_BinaryQ

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar.Rootless

open Energy FTree Ground PolyId

/-! # R244C – Rückspur und MeanSquareNull für die gesamte binär–q-Familie (relative Tiefe eins)

Für `q = b+3`, `C = r228QConstant b = 1/(2(q−1))`, `λ = r244Lambda b = (q−2)/(4(q−1))`, `j = |s|`:
* innerer Ast `s·0`: `e = −½(1−λ)·2^{−j} + C·q^{−j}` (konstanter Rest `½ − C − 2λ = 0`);
* äußerer Ast `s·c`, `c ≠ 0`: `e = −λ·2^{−(j+1)}`.
C und λ bleiben getrennt; der einzige Zusammenhang ist `r244_boundary_balance`.
Daraus: Fehlerquadrat `≤ 2^{−k}` ab Worttiefe `k+2`, MeanSquareNull, Winkeleigenmode,
keine positive Periode und Nichtkommutativität für jedes `b`, ohne Hypothese. -/

-- h, e, C, d, l
private theorem r244C_cert_inside : polyCheck
    ((((PE.var TreeN.zero)*(PE.one+(-(PE.var (TreeN.succ TreeN.zero)))))+
        ((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))+
        (-(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))))+
      (-(((PE.var r242C_i4)*(PE.one+(-((PE.var TreeN.zero)*(PE.var (TreeN.succ TreeN.zero))))))+(PE.var r242C_i4))))
    (((-(((PE.var TreeN.zero)*(PE.one+(-(PE.var r242C_i4))))*(PE.var (TreeN.succ TreeN.zero))))+
        ((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))+
      ((PE.var TreeN.zero)+(-((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))+((PE.var r242C_i4)+(PE.var r242C_i4)))))) = true := by
  decide +kernel
private theorem r244C_alg_inside (h e C d l : QStar) :
    (((h*(𝟙+(-e)))+(C*d))+(-C))+(-((l*(𝟙+(-(h*e))))+l)) =
      ((-((h*(𝟙+(-l)))*e))+(C*d))+(h+(-(C+(l+l)))) :=
  polyCheck_sound (ρ := lookup [h,e,C,d,l]) r244C_cert_inside

-- l, E
private theorem r244C_cert_outside : polyCheck
    (PE.zero+(-(((PE.var TreeN.zero)*((-PE.one)*(PE.one+(-(PE.var (TreeN.succ TreeN.zero))))))+(PE.var TreeN.zero))))
    (-((PE.var TreeN.zero)*(PE.var (TreeN.succ TreeN.zero)))) = true := by decide +kernel
private theorem r244C_alg_outside (l E : QStar) :
    𝟘+(-((l*((-𝟙)*(𝟙+(-E))))+l)) = -(l*E) :=
  polyCheck_sound (ρ := lookup [l,E]) r244C_cert_outside

/-! ## Exakte Fehlerdarstellungen -/

theorem r244C_inside_error (o : OmegaNode TreeN.zero) (b : TreeN) (s : Word (Child (TreeN.succ TreeN.one))) :
    r244Error o b (omegaSelectedWordNode TreeN.zero o (appL s [r96D_c0b])) =
      TreeR.ofQ (-(r242HalfQ*(𝟙 + -r244Lambda b)*eps (K := QStar) (Word.depth s))+
        r228QConstant b*omegaNoteDecay (TreeN.succ (TreeN.succ b)) (Word.depth s)) := by
  rw [r244_error_pinned,r242_binary_mode_suffix,ite_eq_left (show r96D_c0b.idx = TreeN.zero from rfl),one_mul,r242_eps_succ,
    r242_binary_node_zero,show omegaStep TreeN.zero o TreeN.zero = (r244Index o b).root from rfl,
    r244_pure_pinned o b s,← TreeR.ofQ_neg,← TreeR.ofQ_add,r244C_alg_inside]
  have hc : r242HalfQ + -(r228QConstant b+(r244Lambda b+r244Lambda b)) = 𝟘 := by
    rw [r244_boundary_balance,add_neg_cancel]
  rw [hc,add_zero]

theorem r244C_outside_error (o : OmegaNode TreeN.zero) (b : TreeN) (s : Word (Child (TreeN.succ TreeN.one)))
    (c : Child (TreeN.succ TreeN.one)) (hc : c.idx ≠ TreeN.zero) :
    r244Error o b (omegaSelectedWordNode TreeN.zero o (appL s [c])) =
      TreeR.ofQ (-(r244Lambda b*eps (K := QStar) (TreeN.succ (Word.depth s)))) := by
  rw [r244_error_pinned,r242_binary_mode_suffix,ite_eq_right hc,
    r244_exterior_pinned o _ b (r96E_node_out o s c hc),← TreeR.ofQ_zero,← TreeR.ofQ_neg,← TreeR.ofQ_add]
  exact congrArg TreeR.ofQ (r244C_alg_outside _ _)

/-! ## Schranken -/

private theorem r244C_lambda_unit (b : TreeN) : (𝟘 : QStar) ≤ r244Lambda b ∧ r244Lambda b ≤ 𝟙 :=
  ⟨TOField.le_of_lt (r244_lambda_pos b),TOField.le_trans (r244_lambda_le_quarter b) (eps_le_one _)⟩

theorem r244C_inside_square (o : OmegaNode TreeN.zero) (b : TreeN) (s : Word (Child (TreeN.succ TreeN.one))) (k : TreeN)
    (hk : TreeN.PathLE k (Word.depth s)) :
    r244Error o b (omegaSelectedWordNode TreeN.zero o (appL s [r96D_c0b])) *
      r244Error o b (omegaSelectedWordNode TreeN.zero o (appL s [r96D_c0b])) ≤ TreeR.ofQ (eps (K := QStar) k) := by
  rw [r244C_inside_error]
  apply r243_real_square_ofQ
  apply r243_diff_square
  · exact r243_weighted_bound (r243_unit_mul r243_half_unit
      (r243_unit_sub (TOField.le_refl (𝟙 : QStar)) (r244C_lambda_unit b).1 (r244C_lambda_unit b).2))
      (eps_nonneg _) (eps_le_eps hk)
  · exact r243_weighted_bound (r242_q_const_bounds b) (omegaNoteDecay_nonneg _ _)
      (TOField.le_trans (omegaNoteBranching_decay_le_eps (TreeN.succ b) _) (eps_le_eps hk))

theorem r244C_outside_square (o : OmegaNode TreeN.zero) (b : TreeN) (s : Word (Child (TreeN.succ TreeN.one)))
    (c : Child (TreeN.succ TreeN.one)) (hc : c.idx ≠ TreeN.zero) (k : TreeN)
    (hk : TreeN.PathLE k (Word.depth s)) :
    r244Error o b (omegaSelectedWordNode TreeN.zero o (appL s [c])) *
      r244Error o b (omegaSelectedWordNode TreeN.zero o (appL s [c])) ≤ TreeR.ofQ (eps (K := QStar) k) := by
  rw [r244C_outside_error o b s c hc]
  apply r243_real_square_ofQ
  exact r243_neg_square (r243_weighted_bound (r244C_lambda_unit b) (eps_nonneg _)
    (eps_le_eps (TreeN.le_trans hk (TreeN.le_of_lt (TreeN.lt_succ_self _)))))

theorem r244C_return_bound (o : OmegaNode TreeN.zero) (b k : TreeN) (w : Word (Child (TreeN.succ TreeN.one)))
    (h : TreeN.PathLE (TreeN.succ (TreeN.succ k)) (Word.depth w)) :
    r244Error o b (omegaSelectedWordNode TreeN.zero o w) * r244Error o b (omegaSelectedWordNode TreeN.zero o w) ≤
      TreeR.ofQ (eps (K := QStar) k) := by
  rcases r96E_word_last w with rfl | ⟨s,c,rfl⟩
  · cases h
  · rw [r96E_depth_last] at h
    have hk := r243_depth_strip_one h
    by_cases hc : c.idx = TreeN.zero
    · rw [r243_binary_zero_child c hc]
      exact r244C_inside_square o b s k hk
    · exact r244C_outside_square o b s c hc k hk

/-! ## MeanSquareNull und Entladung der Modehypothese -/

/-- **R244C, Hauptsatz.** Geometrische Nullspur für jedes `b` (Modulus `k+2`). -/
theorem r244C_meanSquareNull (o : OmegaNode TreeN.zero) (b : TreeN) :
    OmegaSelectedRealMeanSquareNull o (TreeN.succ TreeN.one) (r244Error o b) := by
  intro k
  refine ⟨TreeN.succ (TreeN.succ k),?_⟩
  intro n hn
  apply omegaRealCylinderPair_square_bound (TreeN.succ TreeN.one) n (natCast_pos (TreeN.zero_lt_succ _))
  intro w hw
  apply r244C_return_bound o b k w
  rw [omegaSectorWords_depth _ _ _ hw]
  exact hn

/-- `P Q_q P W = λ_q W` für jedes `q ≥ 3`. -/
theorem r244C_angleMode (o : OmegaNode TreeN.zero) (b : TreeN) :
    OmegaHaarAngleMode o (omegaHaarWitnessBinaryIndex o) (r244Index o b) (TreeR.ofQ (r244Lambda b)) (r229Witness o) :=
  r244_angleMode_of_null o b (r244C_meanSquareNull o b)

theorem r244C_compression (o : OmegaNode TreeN.zero) (b : TreeN) :
    omegaHaarAngle o (omegaHaarWitnessBinaryIndex o) (r244Index o b) (r229Witness o) =
      omegaHaarCompletion_scale o (TreeR.ofQ (r244Lambda b)) (r229Witness o) :=
  (r244C_angleMode o b).2

/-- Keine positive Periode des gesamten Response-Operators, für jedes `q ≥ 3`. -/
theorem r244C_no_positive_period (o : OmegaNode TreeN.zero) (b n : TreeN) :
    ¬ (∀ X : R174Vector o, omegaHaarCompletion_responseIterate o (omegaHaarWitnessBinaryIndex o)
      (r244Index o b) (TreeN.succ n) X = X) :=
  r244_no_positive_period_of_mode o b n (r244C_angleMode o b)

theorem r244C_noncommute (o : OmegaNode TreeN.zero) (b : TreeN) :
    omegaHaarCompletion_commutator o (omegaHaarWitnessBinaryIndex o) (r244Index o b) (r229Witness o) ≠
      omegaHaarCompletion_zero o :=
  r244_noncommute_of_mode o b (r244C_angleMode o b)

/-! ## Konsistenz mit R243 bei q = 4 -/

theorem r244C_index_q4 (o : OmegaNode TreeN.zero) : r244Index o TreeN.one = r240QuaternaryIndex o := rfl

private theorem r244C_cert_two : polyCheck ((PE.var TreeN.zero)*(PE.one+(PE.one+PE.zero)))
    ((PE.var TreeN.zero)+(PE.var TreeN.zero)) = true := by decide +kernel

theorem r244C_lambda_q4 : r244Lambda TreeN.one = r240LambdaQ4 := by
  have h := r244_lambda_double TreeN.one
  have h2 : r240LambdaQ4*natCast (TreeN.succ TreeN.one) = r240LambdaQ4+r240LambdaQ4 :=
    polyCheck_sound (ρ := lookup [r240LambdaQ4]) r244C_cert_two
  rw [r242_const4,h2] at h
  have hl : (r244Lambda TreeN.one+r244Lambda TreeN.one)*r242HalfQ = r244Lambda TreeN.one := by
    rw [r242_alg_scaled_half,r242_half_twice,mul_one]
  have hr : (r240LambdaQ4+r240LambdaQ4)*r242HalfQ = r240LambdaQ4 := by
    rw [r242_alg_scaled_half,r242_half_twice,mul_one]
  rw [← hl,h,hr]

/-! ## Konsistenz mit R96E bei q = 3 -/

theorem r244C_index_q3 (o : OmegaNode TreeN.zero) : r244Index o TreeN.zero = omegaHaarWitnessTernaryIndex o := rfl

private theorem r244C_cert_one : polyCheck ((PE.var TreeN.zero)*(PE.one+PE.zero)) (PE.var TreeN.zero) = true := by decide +kernel

theorem r244C_const_q3 : r228QConstant TreeN.zero = r242QuarterQ := by
  have h := r242C_const_half TreeN.zero
  have h2 : r228QConstant TreeN.zero*natCast (TreeN.succ (TreeN.succ TreeN.zero)) =
      r228QConstant TreeN.zero+r228QConstant TreeN.zero :=
    polyCheck_sound (ρ := lookup [r228QConstant TreeN.zero]) r244C_cert_two
  rw [h2,← r242_quarter_twice] at h
  have hl : (r228QConstant TreeN.zero+r228QConstant TreeN.zero)*r242HalfQ = r228QConstant TreeN.zero := by
    rw [r242_alg_scaled_half,r242_half_twice,mul_one]
  have hr : (r242QuarterQ+r242QuarterQ)*r242HalfQ = r242QuarterQ := by
    rw [r242_alg_scaled_half,r242_half_twice,mul_one]
  rw [← hl,h,hr]

theorem r244C_lambda_q3 : r244Lambda TreeN.zero = eps (K := QStar) (TreeN.succ (TreeN.succ TreeN.one)) := by
  unfold r244Lambda
  have h1 : r228QConstant TreeN.zero*natCast (TreeN.succ TreeN.zero) = r228QConstant TreeN.zero :=
    polyCheck_sound (ρ := lookup [r228QConstant TreeN.zero]) r244C_cert_one
  rw [h1,r244C_const_q3]
  exact (eps_add (K := QStar) TreeN.one (TreeN.succ TreeN.one)).symm

/-- Die Familie enthält den kernelgeprüften ternären Fall: `λ₃ = 1/8` ist der R96E-Eigenwert. -/
theorem r244C_lambda_q3_spectral : TreeR.ofQ (r244Lambda TreeN.zero) = omegaHaarBinarySpectralLambda := by
  rw [r244C_lambda_q3]
  rfl

end LocalStar.Rootless
