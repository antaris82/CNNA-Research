import RESEARCH_R228_P55_CLASSIFICATION.R228_ParametricCorrection
import RESEARCH_R241_Q_STAGE_BRIDGE.R241_StageBridge
import RESEARCH_R241_Q_STAGE_BRIDGE.R241C_QFormTail
import RESEARCH_R242_BINARY_RETURN.R242_AncestorInput
import RESEARCH_R244_BINARY_Q.R244_BinaryQ
import RESEARCH_R248_GENERAL_ARITY.R248_AncestorInput
import RESEARCH_R248_GENERAL_ARITY.R248_ProfileTruncation
import RESEARCH_R248_GENERAL_ARITY.R248_ProfileBridge

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar.Rootless

open Energy FTree Ground PolyId

/-! # R248C – Formschwanz, Liftformel und Schichtenergie für allgemeine Aritäten `p ≤ q`

`p = b+2`, `q = d+2`, `h : b ≤ d`. `P = natCast p`, `Q = natCast q`, `D = r248Constant b d = (p−1)/(p(q−1))`,
`s_n = r248Scale b d n = D·p^{−(n+1)}`.
* Ausgewählte Deltasumme: `Σ_j δ_{ι(j)}(v)(c) = v` für `c < p`, sonst `0`.
* Schichtquadratsumme `Σ_c A_n(c)² = pq(q−p)s_n²` (exakt, auch `q = p`).
* Schichtnorm `sq(L_n) ≤ ε_{n+1}` über `p^n·p^{−n} = 1` und `4pq(q−p)(D/p)² ≤ 1`
  (Polynom mit nichtnegativen Koeffizienten in `b` und `d−b`); Teleskop ⇒ **`R248FormTail` für alle `b ≤ d`**.
* Endliche Lifts in geschlossener Form, Stabilisierung, T6 ⇒ **`R248LiftFormula`** für jede Wurzel.
* Exakte Haar-Schichtenergie `E(L_n) = p^n(1−1/q)·pq(q−p)s_n²` und Teleskop der Trunkierungsenergie.
Keine Wahl, keine Klassik. -/

/-! ## Ausgewählte Deltasumme -/

theorem r248C_delta_in (b d : TreeN) (h : TreeN.PathLE b d) (v : QStar) (c : Child (r248Arity d))
    (hc : TreeN.PathLT c.idx (r248Arity b)) :
    FinSum.sumC (r248Arity b) (fun j => FinSum.delta (omegaHaarStageChildIncl b d h j) v c) = v := by
  let j0 : Child (r248Arity b) := ⟨c.idx,hc⟩
  have he : ∀ j : Child (r248Arity b),
      FinSum.delta (omegaHaarStageChildIncl b d h j) v c = FinSum.delta j0 v j := by
    intro j
    cases Child.decEq j j0 with
    | isTrue e =>
      rw [FinSum.delta_eq _ e]
      apply FinSum.delta_eq
      apply Child.ext
      rw [e]
      rfl
    | isFalse e =>
      rw [FinSum.delta_ne _ e]
      apply FinSum.delta_ne
      intro hc'
      apply e
      apply Child.ext
      exact (congrArg Child.idx hc').symm
  rw [FinSum.sumC_congr he,FinSum.sumC_delta]

theorem r248C_delta_out (b d : TreeN) (h : TreeN.PathLE b d) (v : QStar) (c : Child (r248Arity d))
    (hc : ¬ TreeN.PathLT c.idx (r248Arity b)) :
    FinSum.sumC (r248Arity b) (fun j => FinSum.delta (omegaHaarStageChildIncl b d h j) v c) = 𝟘 := by
  rw [FinSum.sumC_congr (g := fun _ => (𝟘 : QStar))
    (fun j => FinSum.delta_ne _ (fun e => hc (by rw [e]; exact j.lt)))]
  exact FinSum.sumC_zero _

theorem r248C_delta_total (b d : TreeN) (h : TreeN.PathLE b d) (v : QStar) :
    FinSum.sumC (r248Arity d) (fun c =>
      FinSum.sumC (r248Arity b) (fun j => FinSum.delta (omegaHaarStageChildIncl b d h j) v c)) =
      natCast (r248Arity b)*v := by
  rw [FinSum.sumC_swap]
  simp only [FinSum.sumC_delta]
  exact LocalStar.sumC_const _ _

/-! ## Exakte Schichtquadratsumme -/

-- P,s,Q
private theorem r248C_cert_pt_in : polyCheck
    (((-((PE.var TreeN.zero)*(PE.var (TreeN.succ TreeN.zero))))+((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ TreeN.zero))))*((-((PE.var TreeN.zero)*(PE.var (TreeN.succ TreeN.zero))))+((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ TreeN.zero)))))
    ((((PE.var TreeN.zero)*(PE.var TreeN.zero))*((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ TreeN.zero))))+((((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ TreeN.zero)))+(-(((PE.var TreeN.zero)+(PE.var TreeN.zero))*(PE.var (TreeN.succ TreeN.zero)))))*((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ TreeN.zero))))) = true := by
  decide +kernel

-- P,s,Q
private theorem r248C_cert_pt_out : polyCheck
    (((-((PE.var TreeN.zero)*(PE.var (TreeN.succ TreeN.zero))))+PE.zero)*((-((PE.var TreeN.zero)*(PE.var (TreeN.succ TreeN.zero))))+PE.zero))
    ((((PE.var TreeN.zero)*(PE.var TreeN.zero))*((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ TreeN.zero))))+((((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ TreeN.zero)))+(-(((PE.var TreeN.zero)+(PE.var TreeN.zero))*(PE.var (TreeN.succ TreeN.zero)))))*PE.zero)) = true := by
  decide +kernel

theorem r248C_table_point (b d : TreeN) (h : TreeN.PathLE b d) (n : TreeN) (c : Child (r248Arity d)) :
    r248Table b d h n c*r248Table b d h n c =
      (natCast (r248Arity b)*natCast (r248Arity b))*(r248Scale b d n*r248Scale b d n)+
        (natCast (r248Arity d)*r248Scale b d n+-((natCast (r248Arity b)+natCast (r248Arity b))*r248Scale b d n))*
          FinSum.sumC (r248Arity b) (fun j =>
            FinSum.delta (omegaHaarStageChildIncl b d h j) (natCast (r248Arity d)*r248Scale b d n) c) := by
  unfold r248Table
  cases TreeN.decLT c.idx (r248Arity b) with
  | isTrue hc =>
    rw [r248C_delta_in b d h _ c hc]
    exact polyCheck_sound (ρ := lookup [natCast (r248Arity b),r248Scale b d n,natCast (r248Arity d)]) r248C_cert_pt_in
  | isFalse hc =>
    rw [r248C_delta_out b d h _ c hc]
    exact polyCheck_sound (ρ := lookup [natCast (r248Arity b),r248Scale b d n,natCast (r248Arity d)]) r248C_cert_pt_out

-- P,s,Q
private theorem r248C_cert_tsq : polyCheck
    (((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(((PE.var TreeN.zero)*(PE.var TreeN.zero))*((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ TreeN.zero)))))+((((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ TreeN.zero)))+(-(((PE.var TreeN.zero)+(PE.var TreeN.zero))*(PE.var (TreeN.succ TreeN.zero)))))*((PE.var TreeN.zero)*((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ TreeN.zero))))))
    (((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*(((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))+(-(PE.var TreeN.zero)))*((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ TreeN.zero))))) = true := by
  decide +kernel

/-- `Σ_c A_n(c)² = p·q·(q−p)·s_n²`. -/
theorem r248C_table_sq (b d : TreeN) (h : TreeN.PathLE b d) (n : TreeN) :
    FinSum.sumC (r248Arity d) (fun c => r248Table b d h n c*r248Table b d h n c) =
      (natCast (r248Arity b)*natCast (r248Arity d))*
        ((natCast (r248Arity d)+-natCast (r248Arity b))*(r248Scale b d n*r248Scale b d n)) := by
  rw [FinSum.sumC_congr (r248C_table_point b d h n),FinSum.sumC_add,LocalStar.sumC_const,FinSum.sumC_mul_left,
    r248C_delta_total]
  exact polyCheck_sound (ρ := lookup [natCast (r248Arity b),r248Scale b d n,natCast (r248Arity d)]) r248C_cert_tsq

theorem r248C_amp_sq (b d : TreeN) (h : TreeN.PathLE b d) (n : TreeN) :
    FinSum.sumC (r248Arity d) (fun c => r248Amplitude b d h n c.idx*r248Amplitude b d h n c.idx) =
      (natCast (r248Arity b)*natCast (r248Arity d))*
        ((natCast (r248Arity d)+-natCast (r248Arity b))*(r248Scale b d n*r248Scale b d n)) := by
  refine (FinSum.sumC_congr (g := fun c => r248Table b d h n c*r248Table b d h n c) (fun c => by
    have hc := congrFun (omegaFiniteSectorAmplitudeTable_extend d (r248Table b d h n)) c
    change r248Amplitude b d h n c.idx = r248Table b d h n c at hc
    rw [hc])).trans (r248C_table_sq b d h n)

/-! ## Zählung: `p^n · p^{−n} = 1` -/

-- P,c,i,e
private theorem r248C_cert_swap4 : polyCheck
    (((PE.var TreeN.zero)*(PE.var (TreeN.succ TreeN.zero)))*((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))
    (((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))) = true := by
  decide +kernel

theorem r248C_count_decay (b n : TreeN) :
    omegaWordLevelCount (r248Arity b) n*omegaNoteDecay (TreeN.succ b) n = 𝟙 := by
  induction n with
  | nil => exact one_mul _
  | cons u n ih =>
    cases u
    change (natCast (r248Arity b)*omegaWordLevelCount (r248Arity b) n)*
      (inv (natCast (r248Arity b))*omegaNoteDecay (TreeN.succ b) n) = 𝟙
    have hP : (natCast (r248Arity b) : QStar) ≠ 𝟘 := omegaNoteArity_ne_zero (TreeN.succ b)
    calc _ = (natCast (r248Arity b)*inv (natCast (r248Arity b)))*
          (omegaWordLevelCount (r248Arity b) n*omegaNoteDecay (TreeN.succ b) n) :=
          polyCheck_sound (ρ := lookup [natCast (r248Arity b),omegaWordLevelCount (r248Arity b) n,
            inv (natCast (r248Arity b)),omegaNoteDecay (TreeN.succ b) n]) r248C_cert_swap4
      _ = 𝟙 := by rw [mul_inv_cancel' hP,ih,one_mul]

/-! ## Arithmetischer Kern: `4·p·q·(q−p)·(D/p)² ≤ 1` -/

instance r248CLeTrans : @Trans QStar QStar QStar LE.le LE.le LE.le := ⟨fun h1 h2 => TOField.le_trans h1 h2⟩

theorem r248C_nn_add {x y : QStar} (hx : 𝟘 ≤ x) (hy : 𝟘 ≤ y) : 𝟘 ≤ x+y := by
  have h := TOField.add_le_add hx hy
  rw [add_zero] at h
  exact h

theorem r248C_nn_mul {x y : QStar} (hx : 𝟘 ≤ x) (hy : 𝟘 ≤ y) : 𝟘 ≤ x*y := TOField.mul_nonneg hx hy

-- m,iP,ie,P,e
private theorem r248C_cert_aP : polyCheck
    (((((PE.var TreeN.zero)*(PE.var (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ TreeN.zero)))*(((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))
    ((PE.var TreeN.zero)*(((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))*(((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))*((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))))) = true := by
  decide +kernel

-- P,Q,a,e
private theorem r248C_cert_hid : polyCheck
    ((((PE.one+PE.one)+(PE.one+PE.one))*(((PE.var TreeN.zero)*(PE.var (TreeN.succ TreeN.zero)))*(((PE.var (TreeN.succ TreeN.zero))+(-(PE.var TreeN.zero)))*((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))))))*((((PE.var TreeN.zero)*(PE.var TreeN.zero))*(PE.var TreeN.zero))*((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))
    ((((PE.one+PE.one)+(PE.one+PE.one))*((PE.var (TreeN.succ TreeN.zero))*((PE.var (TreeN.succ TreeN.zero))+(-(PE.var TreeN.zero)))))*(((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(((PE.var TreeN.zero)*(PE.var TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(((PE.var TreeN.zero)*(PE.var TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))) = true := by
  decide +kernel

-- x,t
private theorem r248C_cert_hF : polyCheck
    ((((PE.one+(PE.one+(PE.var TreeN.zero)))*(PE.one+(PE.one+(PE.var TreeN.zero))))*(PE.one+(PE.one+(PE.var TreeN.zero))))*((PE.one+((PE.var TreeN.zero)+(PE.var (TreeN.succ TreeN.zero))))*(PE.one+((PE.var TreeN.zero)+(PE.var (TreeN.succ TreeN.zero))))))
    (((((PE.one+PE.one)+(PE.one+PE.one))*((PE.one+(PE.one+((PE.var TreeN.zero)+(PE.var (TreeN.succ TreeN.zero)))))*((PE.one+(PE.one+((PE.var TreeN.zero)+(PE.var (TreeN.succ TreeN.zero)))))+(-(PE.one+(PE.one+(PE.var TreeN.zero)))))))*((PE.one+(PE.var TreeN.zero))*(PE.one+(PE.var TreeN.zero))))+(((((((((((((((((((PE.var TreeN.zero)*(PE.var TreeN.zero))*(PE.var TreeN.zero))*(PE.var TreeN.zero))*(PE.var TreeN.zero))+((PE.one+PE.one)*(((((PE.var TreeN.zero)*(PE.var TreeN.zero))*(PE.var TreeN.zero))*(PE.var TreeN.zero))*(PE.var (TreeN.succ TreeN.zero)))))+(((PE.one+PE.one)*((PE.one+PE.one)*(PE.one+PE.one)))*((((PE.var TreeN.zero)*(PE.var TreeN.zero))*(PE.var TreeN.zero))*(PE.var TreeN.zero))))+(((((PE.var TreeN.zero)*(PE.var TreeN.zero))*(PE.var TreeN.zero))*(PE.var (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ TreeN.zero))))+(((PE.one+PE.one)*(PE.one+((PE.one+PE.one)*(PE.one+PE.one))))*((((PE.var TreeN.zero)*(PE.var TreeN.zero))*(PE.var TreeN.zero))*(PE.var (TreeN.succ TreeN.zero)))))+((PE.one+((PE.one+PE.one)*((PE.one+PE.one)*((PE.one+PE.one)*(PE.one+(PE.one+PE.one))))))*(((PE.var TreeN.zero)*(PE.var TreeN.zero))*(PE.var TreeN.zero))))+((PE.one+PE.one)*((((PE.var TreeN.zero)*(PE.var TreeN.zero))*(PE.var (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ TreeN.zero)))))+(((PE.one+PE.one)*((PE.one+PE.one)*(PE.one+((PE.one+PE.one)*(PE.one+PE.one)))))*(((PE.var TreeN.zero)*(PE.var TreeN.zero))*(PE.var (TreeN.succ TreeN.zero)))))+(((PE.one+PE.one)*(PE.one+((PE.one+PE.one)*(PE.one+((PE.one+PE.one)*((PE.one+PE.one)*(PE.one+PE.one)))))))*((PE.var TreeN.zero)*(PE.var TreeN.zero))))+(((PE.one+PE.one)*(PE.one+PE.one))*(((PE.var TreeN.zero)*(PE.var (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ TreeN.zero)))))+(((PE.one+PE.one)*((PE.one+PE.one)*(PE.one+((PE.one+PE.one)*(PE.one+PE.one)))))*((PE.var TreeN.zero)*(PE.var (TreeN.succ TreeN.zero)))))+(((PE.one+PE.one)*((PE.one+PE.one)*(PE.one+((PE.one+PE.one)*(PE.one+(PE.one+PE.one))))))*(PE.var TreeN.zero)))+(((PE.one+PE.one)*(PE.one+PE.one))*((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ TreeN.zero)))))+(((PE.one+PE.one)*((PE.one+PE.one)*(PE.one+PE.one)))*(PE.var (TreeN.succ TreeN.zero))))+((PE.one+PE.one)*((PE.one+PE.one)*(PE.one+PE.one))))) = true := by
  decide +kernel

-- x,t
private theorem r248C_cert_QmP : polyCheck
    ((PE.one+(PE.one+((PE.var TreeN.zero)+(PE.var (TreeN.succ TreeN.zero)))))+(-(PE.one+(PE.one+(PE.var TreeN.zero)))))
    (PE.var (TreeN.succ TreeN.zero)) = true := by
  decide +kernel

theorem r248C_core_alg (x t : QStar) (hx : 𝟘 ≤ x) (ht : 𝟘 ≤ t) :
    ((𝟙+𝟙)+(𝟙+𝟙))*(((𝟙+(𝟙+x))*(𝟙+(𝟙+(x+t))))*(((𝟙+(𝟙+(x+t)))+-(𝟙+(𝟙+x)))*
      (((((𝟙+x)*inv (𝟙+(𝟙+x)))*inv (𝟙+(x+t)))*inv (𝟙+(𝟙+x)))*
      ((((𝟙+x)*inv (𝟙+(𝟙+x)))*inv (𝟙+(x+t)))*inv (𝟙+(𝟙+x)))))) ≤ 𝟙 ∧
    𝟘 ≤ (𝟙+(𝟙+(x+t)))+-(𝟙+(𝟙+x)) := by
  have h1 : (𝟘 : QStar) < 𝟙 := TOField.zero_lt_one
  have hP : (𝟘 : QStar) < 𝟙+(𝟙+x) :=
    TOField.lt_of_lt_of_le h1 (TOField.le_add_of_nonneg_right (r248C_nn_add TOField.zero_le_one hx))
  have he : (𝟘 : QStar) < 𝟙+(x+t) :=
    TOField.lt_of_lt_of_le h1 (TOField.le_add_of_nonneg_right (r248C_nn_add hx ht))
  have hPne : (𝟙+(𝟙+x) : QStar) ≠ 𝟘 := LocalStar.ne_zero_of_pos hP
  have hene : (𝟙+(x+t) : QStar) ≠ 𝟘 := LocalStar.ne_zero_of_pos he
  refine ⟨?_,?_⟩
  · let P : QStar := 𝟙+(𝟙+x)
    let e : QStar := 𝟙+(x+t)
    let Q : QStar := 𝟙+(𝟙+(x+t))
    let m : QStar := 𝟙+x
    let a : QStar := (((𝟙+x)*inv (𝟙+(𝟙+x)))*inv (𝟙+(x+t)))*inv (𝟙+(𝟙+x))
    have ha : a*((P*P)*e) = m := by
      calc a*((P*P)*e) = m*((inv P*P)*((inv P*P)*(inv e*e))) :=
            polyCheck_sound (ρ := lookup [m,inv P,inv e,P,e]) r248C_cert_aP
        _ = m := by rw [inv_mul_cancel' hPne,inv_mul_cancel' hene,mul_one,mul_one,mul_one]
    have hc : (𝟘 : QStar) < ((P*P)*P)*(e*e) := TOField.mul_pos (TOField.mul_pos (TOField.mul_pos hP hP) hP) (TOField.mul_pos he he)
    have hF : 𝟘 ≤ ((((((((((((((((((x*x)*x)*x)*x)+((𝟙+𝟙)*((((x*x)*x)*x)*t)))+(((𝟙+𝟙)*((𝟙+𝟙)*(𝟙+𝟙)))*(((x*x)*x)*x)))+((((x*x)*x)*t)*t))+(((𝟙+𝟙)*(𝟙+((𝟙+𝟙)*(𝟙+𝟙))))*(((x*x)*x)*t)))+((𝟙+((𝟙+𝟙)*((𝟙+𝟙)*((𝟙+𝟙)*(𝟙+(𝟙+𝟙))))))*((x*x)*x)))+((𝟙+𝟙)*(((x*x)*t)*t)))+(((𝟙+𝟙)*((𝟙+𝟙)*(𝟙+((𝟙+𝟙)*(𝟙+𝟙)))))*((x*x)*t)))+(((𝟙+𝟙)*(𝟙+((𝟙+𝟙)*(𝟙+((𝟙+𝟙)*((𝟙+𝟙)*(𝟙+𝟙)))))))*(x*x)))+(((𝟙+𝟙)*(𝟙+𝟙))*((x*t)*t)))+(((𝟙+𝟙)*((𝟙+𝟙)*(𝟙+((𝟙+𝟙)*(𝟙+𝟙)))))*(x*t)))+(((𝟙+𝟙)*((𝟙+𝟙)*(𝟙+((𝟙+𝟙)*(𝟙+(𝟙+𝟙))))))*x))+(((𝟙+𝟙)*(𝟙+𝟙))*(t*t)))+(((𝟙+𝟙)*((𝟙+𝟙)*(𝟙+𝟙)))*t))+((𝟙+𝟙)*((𝟙+𝟙)*(𝟙+𝟙)))) := (r248C_nn_add (r248C_nn_add (r248C_nn_add (r248C_nn_add (r248C_nn_add (r248C_nn_add (r248C_nn_add (r248C_nn_add (r248C_nn_add (r248C_nn_add (r248C_nn_add (r248C_nn_add (r248C_nn_add (r248C_nn_add (r248C_nn_mul (r248C_nn_mul (r248C_nn_mul (r248C_nn_mul hx hx) hx) hx) hx) (r248C_nn_mul (r248C_nn_add TOField.zero_le_one TOField.zero_le_one) (r248C_nn_mul (r248C_nn_mul (r248C_nn_mul (r248C_nn_mul hx hx) hx) hx) ht))) (r248C_nn_mul (r248C_nn_mul (r248C_nn_add TOField.zero_le_one TOField.zero_le_one) (r248C_nn_mul (r248C_nn_add TOField.zero_le_one TOField.zero_le_one) (r248C_nn_add TOField.zero_le_one TOField.zero_le_one))) (r248C_nn_mul (r248C_nn_mul (r248C_nn_mul hx hx) hx) hx))) (r248C_nn_mul (r248C_nn_mul (r248C_nn_mul (r248C_nn_mul hx hx) hx) ht) ht)) (r248C_nn_mul (r248C_nn_mul (r248C_nn_add TOField.zero_le_one TOField.zero_le_one) (r248C_nn_add TOField.zero_le_one (r248C_nn_mul (r248C_nn_add TOField.zero_le_one TOField.zero_le_one) (r248C_nn_add TOField.zero_le_one TOField.zero_le_one)))) (r248C_nn_mul (r248C_nn_mul (r248C_nn_mul hx hx) hx) ht))) (r248C_nn_mul (r248C_nn_add TOField.zero_le_one (r248C_nn_mul (r248C_nn_add TOField.zero_le_one TOField.zero_le_one) (r248C_nn_mul (r248C_nn_add TOField.zero_le_one TOField.zero_le_one) (r248C_nn_mul (r248C_nn_add TOField.zero_le_one TOField.zero_le_one) (r248C_nn_add TOField.zero_le_one (r248C_nn_add TOField.zero_le_one TOField.zero_le_one)))))) (r248C_nn_mul (r248C_nn_mul hx hx) hx))) (r248C_nn_mul (r248C_nn_add TOField.zero_le_one TOField.zero_le_one) (r248C_nn_mul (r248C_nn_mul (r248C_nn_mul hx hx) ht) ht))) (r248C_nn_mul (r248C_nn_mul (r248C_nn_add TOField.zero_le_one TOField.zero_le_one) (r248C_nn_mul (r248C_nn_add TOField.zero_le_one TOField.zero_le_one) (r248C_nn_add TOField.zero_le_one (r248C_nn_mul (r248C_nn_add TOField.zero_le_one TOField.zero_le_one) (r248C_nn_add TOField.zero_le_one TOField.zero_le_one))))) (r248C_nn_mul (r248C_nn_mul hx hx) ht))) (r248C_nn_mul (r248C_nn_mul (r248C_nn_add TOField.zero_le_one TOField.zero_le_one) (r248C_nn_add TOField.zero_le_one (r248C_nn_mul (r248C_nn_add TOField.zero_le_one TOField.zero_le_one) (r248C_nn_add TOField.zero_le_one (r248C_nn_mul (r248C_nn_add TOField.zero_le_one TOField.zero_le_one) (r248C_nn_mul (r248C_nn_add TOField.zero_le_one TOField.zero_le_one) (r248C_nn_add TOField.zero_le_one TOField.zero_le_one))))))) (r248C_nn_mul hx hx))) (r248C_nn_mul (r248C_nn_mul (r248C_nn_add TOField.zero_le_one TOField.zero_le_one) (r248C_nn_add TOField.zero_le_one TOField.zero_le_one)) (r248C_nn_mul (r248C_nn_mul hx ht) ht))) (r248C_nn_mul (r248C_nn_mul (r248C_nn_add TOField.zero_le_one TOField.zero_le_one) (r248C_nn_mul (r248C_nn_add TOField.zero_le_one TOField.zero_le_one) (r248C_nn_add TOField.zero_le_one (r248C_nn_mul (r248C_nn_add TOField.zero_le_one TOField.zero_le_one) (r248C_nn_add TOField.zero_le_one TOField.zero_le_one))))) (r248C_nn_mul hx ht))) (r248C_nn_mul (r248C_nn_mul (r248C_nn_add TOField.zero_le_one TOField.zero_le_one) (r248C_nn_mul (r248C_nn_add TOField.zero_le_one TOField.zero_le_one) (r248C_nn_add TOField.zero_le_one (r248C_nn_mul (r248C_nn_add TOField.zero_le_one TOField.zero_le_one) (r248C_nn_add TOField.zero_le_one (r248C_nn_add TOField.zero_le_one TOField.zero_le_one)))))) hx)) (r248C_nn_mul (r248C_nn_mul (r248C_nn_add TOField.zero_le_one TOField.zero_le_one) (r248C_nn_add TOField.zero_le_one TOField.zero_le_one)) (r248C_nn_mul ht ht))) (r248C_nn_mul (r248C_nn_mul (r248C_nn_add TOField.zero_le_one TOField.zero_le_one) (r248C_nn_mul (r248C_nn_add TOField.zero_le_one TOField.zero_le_one) (r248C_nn_add TOField.zero_le_one TOField.zero_le_one))) ht)) (r248C_nn_mul (r248C_nn_add TOField.zero_le_one TOField.zero_le_one) (r248C_nn_mul (r248C_nn_add TOField.zero_le_one TOField.zero_le_one) (r248C_nn_add TOField.zero_le_one TOField.zero_le_one))))
    have hid : (((𝟙+𝟙)+(𝟙+𝟙))*((P*Q)*((Q+-P)*(a*a))))*(((P*P)*P)*(e*e)) =
        (((𝟙+𝟙)+(𝟙+𝟙))*(Q*(Q+-P)))*(m*m) := by
      calc _ = (((𝟙+𝟙)+(𝟙+𝟙))*(Q*(Q+-P)))*((a*((P*P)*e))*(a*((P*P)*e))) :=
            polyCheck_sound (ρ := lookup [P,Q,a,e]) r248C_cert_hid
        _ = _ := by rw [ha]
    have hpoly : ((P*P)*P)*(e*e) = (((𝟙+𝟙)+(𝟙+𝟙))*(Q*(Q+-P)))*(m*m) + ((((((((((((((((((x*x)*x)*x)*x)+((𝟙+𝟙)*((((x*x)*x)*x)*t)))+(((𝟙+𝟙)*((𝟙+𝟙)*(𝟙+𝟙)))*(((x*x)*x)*x)))+((((x*x)*x)*t)*t))+(((𝟙+𝟙)*(𝟙+((𝟙+𝟙)*(𝟙+𝟙))))*(((x*x)*x)*t)))+((𝟙+((𝟙+𝟙)*((𝟙+𝟙)*((𝟙+𝟙)*(𝟙+(𝟙+𝟙))))))*((x*x)*x)))+((𝟙+𝟙)*(((x*x)*t)*t)))+(((𝟙+𝟙)*((𝟙+𝟙)*(𝟙+((𝟙+𝟙)*(𝟙+𝟙)))))*((x*x)*t)))+(((𝟙+𝟙)*(𝟙+((𝟙+𝟙)*(𝟙+((𝟙+𝟙)*((𝟙+𝟙)*(𝟙+𝟙)))))))*(x*x)))+(((𝟙+𝟙)*(𝟙+𝟙))*((x*t)*t)))+(((𝟙+𝟙)*((𝟙+𝟙)*(𝟙+((𝟙+𝟙)*(𝟙+𝟙)))))*(x*t)))+(((𝟙+𝟙)*((𝟙+𝟙)*(𝟙+((𝟙+𝟙)*(𝟙+(𝟙+𝟙))))))*x))+(((𝟙+𝟙)*(𝟙+𝟙))*(t*t)))+(((𝟙+𝟙)*((𝟙+𝟙)*(𝟙+𝟙)))*t))+((𝟙+𝟙)*((𝟙+𝟙)*(𝟙+𝟙)))) :=
      polyCheck_sound (ρ := lookup [x,t]) r248C_cert_hF
    have hle : (((𝟙+𝟙)+(𝟙+𝟙))*((P*Q)*((Q+-P)*(a*a))))*(((P*P)*P)*(e*e)) ≤ ((P*P)*P)*(e*e) := by
      rw [hid]
      calc (((𝟙+𝟙)+(𝟙+𝟙))*(Q*(Q+-P)))*(m*m) ≤ (((𝟙+𝟙)+(𝟙+𝟙))*(Q*(Q+-P)))*(m*m) + ((((((((((((((((((x*x)*x)*x)*x)+((𝟙+𝟙)*((((x*x)*x)*x)*t)))+(((𝟙+𝟙)*((𝟙+𝟙)*(𝟙+𝟙)))*(((x*x)*x)*x)))+((((x*x)*x)*t)*t))+(((𝟙+𝟙)*(𝟙+((𝟙+𝟙)*(𝟙+𝟙))))*(((x*x)*x)*t)))+((𝟙+((𝟙+𝟙)*((𝟙+𝟙)*((𝟙+𝟙)*(𝟙+(𝟙+𝟙))))))*((x*x)*x)))+((𝟙+𝟙)*(((x*x)*t)*t)))+(((𝟙+𝟙)*((𝟙+𝟙)*(𝟙+((𝟙+𝟙)*(𝟙+𝟙)))))*((x*x)*t)))+(((𝟙+𝟙)*(𝟙+((𝟙+𝟙)*(𝟙+((𝟙+𝟙)*((𝟙+𝟙)*(𝟙+𝟙)))))))*(x*x)))+(((𝟙+𝟙)*(𝟙+𝟙))*((x*t)*t)))+(((𝟙+𝟙)*((𝟙+𝟙)*(𝟙+((𝟙+𝟙)*(𝟙+𝟙)))))*(x*t)))+(((𝟙+𝟙)*((𝟙+𝟙)*(𝟙+((𝟙+𝟙)*(𝟙+(𝟙+𝟙))))))*x))+(((𝟙+𝟙)*(𝟙+𝟙))*(t*t)))+(((𝟙+𝟙)*((𝟙+𝟙)*(𝟙+𝟙)))*t))+((𝟙+𝟙)*((𝟙+𝟙)*(𝟙+𝟙)))) :=
            TOField.le_add_of_nonneg_right hF
        _ = _ := hpoly.symm
    have h4 := TOField.le_mul_inv_of_mul_le hc hle
    rw [mul_inv_cancel' (LocalStar.ne_zero_of_pos hc)] at h4
    exact h4
  · rw [show (𝟙+(𝟙+(x+t)))+-(𝟙+(𝟙+x)) = t from polyCheck_sound (ρ := lookup [x,t]) r248C_cert_QmP]
    exact ht

theorem r248C_core (b d : TreeN) (h : TreeN.PathLE b d) :
    ((𝟙+𝟙)+(𝟙+𝟙))*((natCast (r248Arity b)*natCast (r248Arity d))*
      ((natCast (r248Arity d)+-natCast (r248Arity b))*
        ((r248Constant b d*inv (natCast (r248Arity b)))*(r248Constant b d*inv (natCast (r248Arity b)))))) ≤ 𝟙 ∧
    (𝟘 : QStar) ≤ natCast (r248Arity d)+-natCast (r248Arity b) := by
  obtain ⟨t,ht⟩ := TreeN.exists_of_le h
  subst ht
  have key := r248C_core_alg (natCast b) (natCast t) (TOField.natCast_nonneg b) (TOField.natCast_nonneg t)
  rw [← TOField.natCast_add] at key
  exact key

/-! ## Schichtmechanik (Übertrag R241C) -/

theorem r248C_layer_depth (b d : TreeN) (h : TreeN.PathLE b d) (n : TreeN) (u : R248Word d)
    (hu : InL u (r248LayerWords b d h n)) : Word.depth u = n := by
  change InL u (mapL (r248WordIncl b d h) (omegaSectorWords (r248Arity b) n)) at hu
  obtain ⟨u',hu',rfl⟩ := inL_mapL_inv hu
  rw [r248_word_depth]
  exact omegaSectorWords_depth _ n u' hu'

theorem r248C_layer_support (b d : TreeN) (h : TreeN.PathLE b d) (n : TreeN) (w : R248Word d)
    (hw : Word.depth w ≠ TreeN.succ n) : (r248Layer b d h n).fn w = 𝟘 := by
  rw [r248_layer_values]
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
    rw [hv,r248C_layer_depth b d h n u hu]

theorem r248C_layer_coeff (b d : TreeN) (h : TreeN.PathLE b d) (n : TreeN) (u : R248Word d)
    (hu : InL u (r248LayerWords b d h n)) (c : Child (r248Arity d)) :
    (r248Layer b d h n).fn (c::u) = r248Amplitude b d h n c.idx := by
  rw [r248_layer_values]
  have he : sumL (r248LayerWords b d h n)
      (fun u' => omegaHaarBlockValue u' (r248Amplitude b d h n) (c::u)) =
      sumL (r248LayerWords b d h n) (fun u' => pt u u'*r248Amplitude b d h n c.idx) := by
    apply sumL_congr
    intro u' _
    change (if u = u' then r248Amplitude b d h n c.idx else 𝟘) = _
    by_cases hh : u = u'
    · subst u'
      rw [ite_eq_left rfl,pt_self,one_mul]
    · rw [ite_eq_right hh,pt_ne (fun e => hh e.symm),zero_mul]
  rw [he]
  exact sumL_pt_mem (r248_layer_nodup b d h n) hu (fun _ => r248Amplitude b d h n c.idx)

theorem r248C_weightedPair_blockSum (d : TreeN) (A : R248Word d → TreeN → QStar)
    (L : List (R248Word d)) (p : FinPot (r248Arity d)) :
    omegaHaarWeightedPair (omegaHaarBlockPotSum (natCast_pos (TreeN.zero_lt_succ _)) A L) p =
      sumL L (fun u => omegaHaarWeightedPair
        (omegaCylinderCodePot (natCast_pos (TreeN.zero_lt_succ _)) (omegaHaarBlockCode u (A u))) p) := by
  induction L with
  | nil =>
    apply omegaHaarWeightedPair_zero_of_product
    intro w
    exact zero_mul _
  | cons u L ih =>
    change omegaHaarWeightedPair ((omegaCylinderCodePot (natCast_pos (TreeN.zero_lt_succ _))
      (omegaHaarBlockCode u (A u))).add (omegaHaarBlockPotSum (natCast_pos (TreeN.zero_lt_succ _)) A L)) p = _
    rw [omegaHaarWeightedPair_add_left,ih]
    rfl

theorem r248C_trunc_vanish (b d : TreeN) (h : TreeN.PathLE b d) (n : TreeN) :
    VanishFrom (r248Trunc b d h n).fn (TreeN.succ n) := by
  induction n with
  | nil =>
    intro w hw
    cases w with
    | nil => exact absurd (TreeN.lt_of_lt_of_le (TreeN.zero_lt_succ TreeN.zero) hw) (TreeN.lt_irrefl _)
    | cons c v => exact omegaHaarConstantCodePot_cons _ _ _ c v
  | cons c n ih =>
    cases c
    intro w hw
    change (r248Trunc b d h n).fn w + (r248Layer b d h n).fn w = 𝟘
    rw [vanishFrom_mono ih (TreeN.le_of_lt (TreeN.lt_succ_self _)) w hw,zero_add]
    apply r248C_layer_support
    intro he
    rw [he] at hw
    exact TreeN.lt_irrefl _ (TreeN.lt_of_lt_of_le (TreeN.lt_succ_self _) hw)

theorem r248C_layer_weighted_zero (b d : TreeN) (h : TreeN.PathLE b d) (n : TreeN) (r : FinPot (r248Arity d))
    (hr : VanishFrom r.fn (TreeN.succ n)) : omegaHaarWeightedPair r (r248Layer b d h n) = 𝟘 := by
  apply omegaHaarWeightedPair_zero_of_product
  intro w
  by_cases hd : Word.depth w = TreeN.succ n
  · rw [hr w (by rw [hd]; exact TreeN.le_refl _),zero_mul]
  · rw [r248C_layer_support b d h n w hd,mul_zero]

theorem r248C_layer_cross (b d : TreeN) (h : TreeN.PathLE b d) (n : TreeN) (p : FinPot (r248Arity d))
    (hp : VanishFrom p.fn (TreeN.succ n)) :
    (omegaHaarStageForm d).form p (r248Layer b d h n) = 𝟘 := by
  change omegaHaarWeightedPair p (r248Layer b d h n) +
    omegaHaarWeightedPair (omegaHaarSpectralPot p) (r248Layer b d h n) = 𝟘
  rw [r248C_layer_weighted_zero b d h n p hp,
    r248C_layer_weighted_zero b d h n _ (omegaHaarSeriesSpectral_vanish p hp),add_zero]

theorem r248C_one_le_q (d : TreeN) : (𝟙 : QStar) ≤ natCast (r248Arity d) := by
  change (𝟙 : QStar) ≤ 𝟙 + natCast (TreeN.succ d)
  exact TOField.le_add_of_nonneg_right (le_of_lt (natCast_pos (TreeN.zero_lt_succ _)))

theorem r248C_weight_le_one (d n : TreeN) :
    omegaSectorCylinderWeight (r248Arity d) n ≤ 𝟙 := by
  have hq : (𝟘 : QStar) < natCast (r248Arity d) := natCast_pos (TreeN.zero_lt_succ _)
  have hc : 𝟙 ≤ omegaWordLevelCount (r248Arity d) n := by
    induction n with
    | nil => exact TOField.le_refl _
    | cons c n ih =>
      change 𝟙 ≤ natCast (r248Arity d) * omegaWordLevelCount (r248Arity d) n
      have h := TOField.mul_le_mul (zero_le_one (K := QStar)) (r248C_one_le_q d) (zero_le_one (K := QStar)) ih
      rw [one_mul] at h
      exact h
  have hW := omegaSectorCylinderWeight_nonneg (r248Arity d) hq n
  have hpos := omegaCylinderLevelCount_pos (r248Arity d) n hq
  have hm : omegaSectorCylinderWeight (r248Arity d) n * omegaWordLevelCount (r248Arity d) n = 𝟙 :=
    LocalStar.inv_mul_self (ne_zero_of_pos hpos)
  have h := TOField.mul_le_mul_of_nonneg_left hW hc
  rw [mul_one,hm] at h
  exact h

/-- Aufspaltung `sq(L_n) = Σ_{u} (W_{n+1} + (1−1/q))·Σ_c A_n(c)²` über die eingebetteten p-Wörter. -/
theorem r248C_layer_split (b d : TreeN) (h : TreeN.PathLE b d) (n : TreeN) :
    (omegaHaarStageForm d).sq (r248Layer b d h n) =
      omegaWordLevelCount (r248Arity b) n*
        ((omegaSectorCylinderWeight (r248Arity d) (TreeN.succ n) + (𝟙 + -inv (natCast (r248Arity d))))*
          FinSum.sumC (r248Arity d) (fun c => r248Amplitude b d h n c.idx*r248Amplitude b d h n c.idx)) := by
  let hq : (𝟘 : QStar) < natCast (r248Arity d) := natCast_pos (TreeN.zero_lt_succ _)
  let A := fun _ : R248Word d => r248Amplitude b d h n
  let S := FinSum.sumC (r248Arity d) (fun c => r248Amplitude b d h n c.idx*r248Amplitude b d h n c.idx)
  let W := omegaSectorCylinderWeight (r248Arity d) (TreeN.succ n)
  let K := W + (𝟙 + -inv (natCast (r248Arity d)))
  have hblock : ∀ u, InL u (r248LayerWords b d h n) →
      omegaHaarWeightedPair (omegaCylinderCodePot hq (omegaHaarBlockCode u (A u))) (r248Layer b d h n) = W*S := by
    intro u hu
    rw [omegaHaarWeightedPair_block_test hq u (A u) (r248_amplitude_balanced b d h n),r248C_layer_depth b d h n u hu]
    apply congrArg (fun x => W*x)
    apply FinSum.sumC_congr
    intro c
    rw [r248C_layer_coeff b d h n u hu c]
  have hsplit : (omegaHaarStageForm d).sq (r248Layer b d h n) =
      sumL (r248LayerWords b d h n) (fun _ => K*S) := by
    change omegaHaarWeightedPair (r248Layer b d h n) (r248Layer b d h n) +
      omegaHaarFiniteEnergyPair (r248Layer b d h n) (r248Layer b d h n) = _
    unfold r248Layer
    rw [r248C_weightedPair_blockSum,omegaHaarFiniteEnergyPair_sum,← sumL_add]
    apply sumL_congr
    intro u hu
    rw [omegaHaarFiniteEnergyPair_block_test hq u (A u) (r248_amplitude_balanced b d h n)]
    change omegaHaarWeightedPair (omegaCylinderCodePot hq (omegaHaarBlockCode u (A u))) (r248Layer b d h n) +
      omegaHaarEnergyRate (r248Arity d) (Word.depth u)*
        omegaHaarWeightedPair (omegaCylinderCodePot hq (omegaHaarBlockCode u (A u))) (r248Layer b d h n) = _
    rw [hblock u hu,r248C_layer_depth b d h n u hu,← mul_assoc,omegaHaarEnergyRate_weight _ _ hq]
    exact (right_distrib W _ S).symm
  rw [hsplit]
  unfold r248LayerWords
  rw [FTree.sumL_mapL,omegaSectorWords_sum,omegaWordLevelSum_const]

-- c,P,Q,a,e
private theorem r248C_cert_bound1 : polyCheck
    ((PE.var TreeN.zero)*((PE.one+PE.one)*(((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*(((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))+(-(PE.var (TreeN.succ TreeN.zero))))*(((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))))))
    ((((PE.one+PE.one)*(((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*(((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))+(-(PE.var (TreeN.succ TreeN.zero))))*((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))) = true := by
  decide +kernel

-- Z,f
private theorem r248C_cert_bound2 : polyCheck
    (((PE.one+PE.one)*(PE.var TreeN.zero))*((PE.var (TreeN.succ TreeN.zero))+(PE.var (TreeN.succ TreeN.zero))))
    ((((PE.one+PE.one)+(PE.one+PE.one))*(PE.var TreeN.zero))*(PE.var (TreeN.succ TreeN.zero))) = true := by
  decide +kernel

theorem r248C_layer_bound (b d : TreeN) (h : TreeN.PathLE b d) (n : TreeN) :
    omegaWordLevelCount (r248Arity b) n*((𝟙+𝟙)*
      FinSum.sumC (r248Arity d) (fun c => r248Amplitude b d h n c.idx*r248Amplitude b d h n c.idx)) ≤
      eps (K := QStar) (TreeN.succ n) := by
  rw [r248C_amp_sq]
  obtain ⟨h4,hQP⟩ := r248C_core b d h
  have hs : r248Scale b d n = (r248Constant b d*inv (natCast (r248Arity b)))*omegaNoteDecay (TreeN.succ b) n := rfl
  rw [hs]
  have hcd := r248C_count_decay b n
  have hde := omegaNoteBranching_decay_le_eps b n
  generalize omegaWordLevelCount (r248Arity b) n = cnt at hcd ⊢
  generalize omegaNoteDecay (TreeN.succ b) n = e at hcd hde ⊢
  generalize r248Constant b d*inv (natCast (r248Arity b)) = a at h4 ⊢
  have hP0 : (𝟘 : QStar) ≤ natCast (r248Arity b) := TOField.natCast_nonneg _
  have hQ0 : (𝟘 : QStar) ≤ natCast (r248Arity d) := TOField.natCast_nonneg _
  generalize natCast (K := QStar) (r248Arity b) = P at h4 hQP hP0 ⊢
  generalize natCast (K := QStar) (r248Arity d) = Q at h4 hQP hQ0 ⊢
  have hZ : (𝟘 : QStar) ≤ (𝟙+𝟙)*((P*Q)*((Q+-P)*(a*a))) :=
    TOField.mul_nonneg (le_of_lt r241C_two_pos)
      (TOField.mul_nonneg (TOField.mul_nonneg hP0 hQ0) (TOField.mul_nonneg hQP (mul_self_nonneg a)))
  have he1 : cnt*((𝟙+𝟙)*((P*Q)*((Q+-P)*((a*e)*(a*e))))) = ((𝟙+𝟙)*((P*Q)*((Q+-P)*(a*a))))*e := by
    calc _ = (((𝟙+𝟙)*((P*Q)*((Q+-P)*(a*a))))*e)*(cnt*e) :=
          polyCheck_sound (ρ := lookup [cnt,P,Q,a,e]) r248C_cert_bound1
      _ = _ := by rw [hcd,mul_one]
  rw [he1]
  calc ((𝟙+𝟙)*((P*Q)*((Q+-P)*(a*a))))*e ≤ ((𝟙+𝟙)*((P*Q)*((Q+-P)*(a*a))))*eps (K := QStar) n :=
        TOField.mul_le_mul_of_nonneg_left hZ hde
    _ = (((𝟙+𝟙)+(𝟙+𝟙))*((P*Q)*((Q+-P)*(a*a))))*eps (K := QStar) (TreeN.succ n) := by
        rw [← eps_succ_add (K := QStar) n]
        exact polyCheck_sound (ρ := lookup [(P*Q)*((Q+-P)*(a*a)),eps (K := QStar) (TreeN.succ n)]) r248C_cert_bound2
    _ ≤ 𝟙*eps (K := QStar) (TreeN.succ n) := TOField.mul_le_mul_of_nonneg_right (eps_nonneg _) h4
    _ = _ := one_mul _

/-- **Schichtnorm** für alle `p ≤ q`: `sq(L_n) ≤ ε_{n+1}`. -/
theorem r248C_layer_sq (b d : TreeN) (h : TreeN.PathLE b d) (n : TreeN) :
    (omegaHaarStageForm d).sq (r248Layer b d h n) ≤ eps (K := QStar) (TreeN.succ n) := by
  rw [r248C_layer_split]
  have hq : (𝟘 : QStar) < natCast (r248Arity d) := natCast_pos (TreeN.zero_lt_succ _)
  have hS0 : 𝟘 ≤ FinSum.sumC (r248Arity d) (fun c => r248Amplitude b d h n c.idx*r248Amplitude b d h n c.idx) :=
    LocalStar.sumC_nonneg _ _ (fun c => mul_self_nonneg _)
  have hK : omegaSectorCylinderWeight (r248Arity d) (TreeN.succ n) + (𝟙 + -inv (natCast (r248Arity d))) ≤ 𝟙 + 𝟙 := by
    apply add_le_add (r248C_weight_le_one d _)
    have hi : (𝟘 : QStar) ≤ inv (natCast (r248Arity d)) := le_of_lt (inv_pos hq)
    have h' := add_le_add_left (𝟙 : QStar) (neg_le_neg hi)
    rw [neg_zero,add_zero] at h'
    exact h'
  have hc0 : (𝟘 : QStar) ≤ omegaWordLevelCount (r248Arity b) n :=
    le_of_lt (omegaCylinderLevelCount_pos _ n (natCast_pos (TreeN.zero_lt_succ _)))
  refine le_trans (TOField.mul_le_mul_of_nonneg_left hc0 (TOField.mul_le_mul_of_nonneg_right hS0 hK)) ?_
  exact r248C_layer_bound b d h n

/-! ## Teleskop und Formschwanz -/

theorem r248C_sq_step (b d : TreeN) (h : TreeN.PathLE b d) (n : TreeN) :
    (omegaHaarStageForm d).sq (r248Trunc b d h (TreeN.succ n)) =
      (omegaHaarStageForm d).sq (r248Trunc b d h n) + (omegaHaarStageForm d).sq (r248Layer b d h n) := by
  change (omegaHaarStageForm d).sq ((r248Trunc b d h n).add (r248Layer b d h n)) = _
  rw [(omegaHaarStageForm d).sq_add,r248C_layer_cross b d h n _ (r248C_trunc_vanish b d h n),add_zero,add_zero]

theorem r248C_nested_pair (b d : TreeN) (h : TreeN.PathLE b d) (i m : TreeN) :
    (omegaHaarStageForm d).form (r248Trunc b d h i) (r248Trunc b d h (m+i)) =
      (omegaHaarStageForm d).sq (r248Trunc b d h i) := by
  induction m with
  | nil => rfl
  | cons c m ih =>
    cases c
    change (omegaHaarStageForm d).form (r248Trunc b d h i)
      ((r248Trunc b d h (m+i)).add (r248Layer b d h (m+i))) = _
    rw [(omegaHaarStageForm d).add_right,ih]
    have hi : TreeN.PathLE i (m+i) := by
      rw [TreeN.add_comm m i]
      exact TreeN.le_add i m
    rw [r248C_layer_cross b d h (m+i) _ (vanishFrom_mono (r248C_trunc_vanish b d h i) (succ_le_succ' hi)),add_zero]

theorem r248C_difference_sq (b d : TreeN) (h : TreeN.PathLE b d) (i m : TreeN) :
    (omegaHaarStageForm d).sq ((r248Trunc b d h i).sub (r248Trunc b d h (m+i))) =
      (omegaHaarStageForm d).sq (r248Trunc b d h (m+i)) + -(omegaHaarStageForm d).sq (r248Trunc b d h i) := by
  rw [(omegaHaarStageForm d).sq_sub,r248C_nested_pair b d h i m,add_neg_cancel,zero_add,add_comm]

theorem r248C_tail (b d : TreeN) (h : TreeN.PathLE b d) (i m : TreeN) :
    (omegaHaarStageForm d).sq (r248Trunc b d h (m+i)) + -(omegaHaarStageForm d).sq (r248Trunc b d h i) ≤
      eps i + -eps (m+i) := by
  induction m with
  | nil =>
    change (omegaHaarStageForm d).sq (r248Trunc b d h i) + -(omegaHaarStageForm d).sq (r248Trunc b d h i) ≤
      eps i + -eps i
    rw [add_neg_cancel,add_neg_cancel]
    exact TOField.le_refl _
  | cons c m ih =>
    cases c
    change (omegaHaarStageForm d).sq (r248Trunc b d h (TreeN.succ (m+i))) +
      -(omegaHaarStageForm d).sq (r248Trunc b d h i) ≤ eps i + -eps (TreeN.succ (m+i))
    rw [r248C_sq_step,add_right_comm ((omegaHaarStageForm d).sq (r248Trunc b d h (m+i)))
      ((omegaHaarStageForm d).sq (r248Layer b d h (m+i))) (-(omegaHaarStageForm d).sq (r248Trunc b d h i))]
    refine le_trans (add_le_add ih (r248C_layer_sq b d h (m+i))) ?_
    apply le_of_eq
    rw [add_assoc (eps i) (-eps (m+i)) (eps (TreeN.succ (m+i)))]
    have he : -eps (K := QStar) (m+i) + eps (TreeN.succ (m+i)) = -eps (TreeN.succ (m+i)) := by
      rw [← eps_succ_add (m+i),neg_add,add_assoc,neg_add_cancel,add_zero]
    rw [he]

/-- **R248FormTail für alle `b ≤ d`** (jede kleinere Arität `p ≤ q`, inklusive `p = q`). -/
theorem r248C_formTail (b d : TreeN) (h : TreeN.PathLE b d) : R248FormTail b d h := by
  intro i j hij
  obtain ⟨m,hm⟩ := TreeN.exists_of_le hij
  subst j
  rw [TreeN.add_comm i m,(omegaHaarStageForm d).sq_sub_comm,r248C_difference_sq]
  refine le_trans (r248C_tail b d h i m) ?_
  have h' := add_le_add_left (eps (K := QStar) i) (neg_le_neg (eps_nonneg (K := QStar) (m+i)))
  rw [neg_zero,add_zero] at h'
  exact h'

/-! ## Liftformel: Amplituden, Wörter, Scan -/

theorem r248C_scale_eq (b d n : TreeN) :
    r248Scale b d n = r248Constant b d*omegaNoteDecay (TreeN.succ b) (TreeN.succ n) :=
  mul_assoc _ _ _

theorem r248C_amp_val (b d : TreeN) (h : TreeN.PathLE b d) (n : TreeN) (x : Child (r248Arity d)) :
    omegaFiniteSectorAmplitudeExtend d (fun c => r248Amplitude b d h n c.idx) x.idx = r248Table b d h n x :=
  (congrFun (omegaFiniteSectorAmplitudeTable_extend d (fun c => r248Amplitude b d h n c.idx)) x).trans
    (congrFun (omegaFiniteSectorAmplitudeTable_extend d (r248Table b d h n)) x)

-- P,s,Q
private theorem r248C_cert_selamp : polyCheck
    ((-((PE.var TreeN.zero)*(PE.var (TreeN.succ TreeN.zero))))+((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ TreeN.zero))))
    (((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))+(-(PE.var TreeN.zero)))*(PE.var (TreeN.succ TreeN.zero))) = true := by
  decide +kernel

/-- Ausgewählte Richtung: `A_n(c) = (q−p)·s_n`. -/
theorem r248C_amp_sel (b d : TreeN) (h : TreeN.PathLE b d) (n : TreeN) (x : Child (r248Arity d))
    (hx : TreeN.PathLT x.idx (r248Arity b)) :
    omegaFiniteSectorAmplitudeExtend d (fun c => r248Amplitude b d h n c.idx) x.idx =
      (natCast (r248Arity d)+-natCast (r248Arity b))*(r248Constant b d*omegaNoteDecay (TreeN.succ b) (TreeN.succ n)) := by
  rw [r248C_amp_val,← r248C_scale_eq]
  unfold r248Table
  rw [r248C_delta_in b d h _ x hx]
  exact polyCheck_sound (ρ := lookup [natCast (r248Arity b),r248Scale b d n,natCast (r248Arity d)]) r248C_cert_selamp

/-- Austrittsrichtung: `A_n(c) = −p·s_n`. -/
theorem r248C_amp_exit (b d : TreeN) (h : TreeN.PathLE b d) (n : TreeN) (x : Child (r248Arity d))
    (hx : ¬ TreeN.PathLT x.idx (r248Arity b)) :
    omegaFiniteSectorAmplitudeExtend d (fun c => r248Amplitude b d h n c.idx) x.idx =
      -(natCast (r248Arity b)*(r248Constant b d*omegaNoteDecay (TreeN.succ b) (TreeN.succ n))) := by
  rw [r248C_amp_val,← r248C_scale_eq]
  unfold r248Table
  rw [r248C_delta_out b d h _ x hx,add_zero]

theorem r248C_wordOmega_incl (b d : TreeN) (h : TreeN.PathLE b d) (u : R248Word b) :
    ArityEmbedding.wordOmega (r248WordIncl b d h u) = ArityEmbedding.wordOmega u := by
  induction u with
  | nil => rfl
  | cons c u ih => exact congrArg (List.cons c.idx) ih

theorem r248C_word_split (b d : TreeN) (h : TreeN.PathLE b d) (w : R248Word d) :
    (∃ u : R248Word b, w = r248WordIncl b d h u) ∨
    (∃ t : R248Word d, ∃ x : Child (r248Arity d), ∃ u : R248Word b,
      ¬ TreeN.PathLT x.idx (r248Arity b) ∧ w = appL t (x :: r248WordIncl b d h u)) := by
  induction w with
  | nil => exact Or.inl ⟨[],rfl⟩
  | cons c w ih =>
    cases ih with
    | inl hh =>
      obtain ⟨u,hu⟩ := hh
      cases TreeN.decLT c.idx (r248Arity b) with
      | isTrue hc =>
        refine Or.inl ⟨⟨c.idx,hc⟩ :: u,?_⟩
        rw [hu]
        exact congrArg (fun z => z :: r248WordIncl b d h u)
          (Child.ext (x := c) (y := omegaHaarStageChildIncl b d h ⟨c.idx,hc⟩) rfl)
      | isFalse hc =>
        exact Or.inr ⟨[],c,u,hc,by rw [hu]; rfl⟩
    | inr hh =>
      obtain ⟨t,x,u,hx,hu⟩ := hh
      exact Or.inr ⟨c::t,x,u,hx,by rw [hu]; rfl⟩

theorem r248C_scan_exit (b d : TreeN) (x : Child (r248Arity d)) (hx : ¬ TreeN.PathLT x.idx (r248Arity b)) :
    ∀ (s y : R248Word d),
      omegaSectorScan (TreeN.succ (TreeN.succ b)) (ArityEmbedding.wordOmega (appL s (x :: y))) =
        (false,(omegaSectorScan (TreeN.succ (TreeN.succ b)) (ArityEmbedding.wordOmega y)).2) := by
  intro s
  induction s with
  | nil =>
    intro y
    exact omegaSectorScan_exit (TreeN.succ (TreeN.succ b)) x.idx _ hx
  | cons d' s ih =>
    intro y
    change omegaSectorScan (TreeN.succ (TreeN.succ b)) (d'.idx :: ArityEmbedding.wordOmega (appL s (x :: y))) = _
    rw [omegaSectorScan_frozen _ _ _ (by rw [ih y]),ih y]

theorem r248C_scan_incl (b d : TreeN) (h : TreeN.PathLE b d) (u : R248Word b) :
    r248Scan b (ArityEmbedding.wordOmega (r248WordIncl b d h u)) = Word.depth u := by
  unfold r248Scan
  rw [r248C_wordOmega_incl,omegaSectorScan_selected]

theorem r248C_scan_exitWord (b d : TreeN) (h : TreeN.PathLE b d) (x : Child (r248Arity d))
    (hx : ¬ TreeN.PathLT x.idx (r248Arity b)) (t : R248Word d) (u : R248Word b) :
    r248Scan b (ArityEmbedding.wordOmega (appL t (x :: r248WordIncl b d h u))) = Word.depth u := by
  unfold r248Scan
  rw [r248C_scan_exit b d x hx,r248C_wordOmega_incl,omegaSectorScan_selected]

theorem r248C_no_exit (b d : TreeN) (h : TreeN.PathLE b d) (x : Child (r248Arity d))
    (hx : ¬ TreeN.PathLT x.idx (r248Arity b)) :
    ∀ (u' : R248Word b) (s y : R248Word d), r248WordIncl b d h u' ≠ appL s (x :: y) := by
  intro u'
  induction u' with
  | nil =>
    intro s y he
    cases s with
    | nil => cases he
    | cons d' s => cases he
  | cons c u' ih =>
    intro s y he
    cases s with
    | nil =>
      have hc := congrArg Child.idx (List.cons.inj he).1
      change c.idx = x.idx at hc
      exact hx (hc ▸ c.lt)
    | cons d' s => exact ih s y (List.cons.inj he).2

/-! ## Endliche Lifts (Übertrag R242C) -/

theorem r248C_blockLift (d : TreeN) (root : OmegaNode TreeN.zero) (u : R248Word d)
    (A : TreeN → QStar) (hA : FinSum.sumC (r248Arity d) (fun c => A c.idx) = 𝟘) :
    omegaHaarFiniteLift d root
        (omegaCylinderCodePot (natCast_pos (TreeN.zero_lt_succ _)) (omegaHaarBlockCode u A)) =
      fun v => omegaShiftedHaarMode (TreeN.succ d) (omegaSelectedWordNode TreeN.zero root u)
        (omegaFiniteSectorAmplitudeExtend d (fun c => A c.idx)) v := by
  funext v
  let hq : (𝟘 : QStar) < natCast (r248Arity d) := natCast_pos (TreeN.zero_lt_succ _)
  let p := omegaCylinderCodePot hq (omegaHaarBlockCode u A)
  have hval := omegaHaarBlockCodePot_values hq u A hA
  have hamp : ∀ u', omegaHaarCodeAmplitude d p u' =
      if u' = u then omegaFiniteSectorAmplitudeExtend d (fun c => A c.idx) else fun _ => 𝟘 := by
    intro u'
    unfold omegaHaarCodeAmplitude
    by_cases hu : u' = u
    · rw [ite_eq_left hu]
      apply congrArg (omegaFiniteSectorAmplitudeExtend d)
      funext c
      rw [hval (c::u')]
      unfold omegaHaarBlockValue
      exact ite_eq_left hu
    · rw [ite_eq_right hu]
      funext k
      unfold omegaFiniteSectorAmplitudeExtend
      split
      · exact (hval _).trans (ite_eq_right hu)
      · rfl
  let N := TreeN.maxN p.dep (Word.depth u)
  change omegaHaarCoefficientPotential d root p v + p.fn [] = _
  rw [show p.fn [] = 𝟘 from hval [],add_zero,
    omegaHaarCoefficientPotential_on d root v p N (TreeN.le_maxN_left _ _)]
  let f := fun _ : R248Word d =>
    omegaShiftedHaarMode (TreeN.succ d) (omegaSelectedWordNode TreeN.zero root u)
      (omegaFiniteSectorAmplitudeExtend d (fun c => A c.idx)) v
  have he : sumL (Tfull (r248Arity d) N).verts (fun u' => omegaShiftedHaarMode (TreeN.succ d)
      (omegaSelectedWordNode TreeN.zero root u') (omegaHaarCodeAmplitude d p u') v) =
      sumL (Tfull (r248Arity d) N).verts (fun u' => pt u u'*f u') := by
    apply sumL_congr
    intro u' _
    rw [hamp u']
    by_cases hu : u' = u
    · subst u'
      rw [ite_eq_left rfl,pt_self,one_mul]
    · rw [ite_eq_right hu,omegaShiftedHaarMode_zeroAmplitude,pt_ne hu,zero_mul]
  rw [he]
  exact sumL_pt_mem (Tfull (r248Arity d) N).nodup ((Tfull_mem N u).mpr (TreeN.le_maxN_right _ _)) f

theorem r248C_zeroLift (d : TreeN) (root : OmegaNode TreeN.zero) :
    omegaHaarFiniteLift d root (FinPot.zero : FinPot (r248Arity d)) = fun _ => 𝟘 := by
  funext v
  change omegaHaarCoefficientPotential d root FinPot.zero v + 𝟘 = 𝟘
  rw [add_zero]
  apply sumL_eq_zero
  intro u _
  have h0 : omegaHaarCodeAmplitude d (FinPot.zero : FinPot (r248Arity d)) u = fun _ => 𝟘 := by
    funext k
    unfold omegaHaarCodeAmplitude omegaFiniteSectorAmplitudeExtend
    split <;> rfl
  rw [h0]
  exact omegaShiftedHaarMode_zeroAmplitude _ _ _

theorem r248C_blockPotSumLift (d : TreeN) (root : OmegaNode TreeN.zero)
    (A : R248Word d → TreeN → QStar) (L : List (R248Word d))
    (hA : ∀ u, FinSum.sumC (r248Arity d) (fun c => A u c.idx) = 𝟘) (v : OmegaNode TreeN.zero) :
    omegaHaarFiniteLift d root (omegaHaarBlockPotSum (natCast_pos (TreeN.zero_lt_succ _)) A L) v =
      sumL L (fun u => omegaShiftedHaarMode (TreeN.succ d) (omegaSelectedWordNode TreeN.zero root u)
        (omegaFiniteSectorAmplitudeExtend d (fun c => A u c.idx)) v) := by
  induction L with
  | nil => exact congrFun (r248C_zeroLift d root) v
  | cons u L ih =>
    change omegaHaarFiniteLift d root
      ((omegaCylinderCodePot (natCast_pos (TreeN.zero_lt_succ _)) (omegaHaarBlockCode u (A u))).add
        (omegaHaarBlockPotSum (natCast_pos (TreeN.zero_lt_succ _)) A L)) v = _
    rw [omegaHaarFiniteLift_add]
    dsimp only
    rw [r248C_blockLift d root u (A u) (hA u),ih]
    rfl

theorem r248C_trunc_nil (b d : TreeN) (h : TreeN.PathLE b d) (N : TreeN) :
    (r248Trunc b d h N).fn [] = r248Constant b d := by
  induction N with
  | nil => exact omegaHaarConstantCodePot_nil _ _ _
  | cons c N ih =>
    cases c
    change (r248Trunc b d h N).fn [] + (r248Layer b d h N).fn [] = _
    rw [ih,r248_layer_values,
      sumL_eq_zero (f := fun u => omegaHaarBlockValue u (r248Amplitude b d h N) []) (fun _ _ => rfl),add_zero]

theorem r248C_lift_exterior (d : TreeN) (root v : OmegaNode TreeN.zero) (p : FinPot (r248Arity d))
    (hv : ¬ OmegaInCone TreeN.zero root v) :
    omegaHaarFiniteLift d root p v = p.fn [] := by
  change omegaHaarCoefficientPotential d root p v + p.fn [] = _
  have hs : omegaHaarCoefficientPotential d root p v = 𝟘 := by
    apply sumL_eq_zero
    intro u _
    apply omegaShiftedHaarMode_exterior
    intro hc
    apply hv
    obtain ⟨w,hw⟩ := hc
    refine ⟨appL w (ArityEmbedding.wordOmega u),?_⟩
    rw [omegaDescend_appL_words]
    exact hw
  rw [hs,zero_add]

theorem r248C_trunc_exterior (b d : TreeN) (h : TreeN.PathLE b d) (root v : OmegaNode TreeN.zero) (N : TreeN)
    (hv : ¬ OmegaInCone TreeN.zero root v) :
    omegaHaarFiniteLift d root (r248Trunc b d h N) v = r248Constant b d :=
  (r248C_lift_exterior d root v _ hv).trans (r248C_trunc_nil b d h N)

/-- Beitrag der Schicht `N` am Knoten `v`. -/
def r248CLayerAt (b d : TreeN) (h : TreeN.PathLE b d) (root : OmegaNode TreeN.zero) (N : TreeN)
    (v : OmegaNode TreeN.zero) : QStar :=
  sumL (r248LayerWords b d h N)
    (fun u => omegaShiftedHaarMode (TreeN.succ d) (omegaSelectedWordNode TreeN.zero root u)
      (omegaFiniteSectorAmplitudeExtend d (fun c => r248Amplitude b d h N c.idx)) v)

theorem r248C_trunc_step_lift (b d : TreeN) (h : TreeN.PathLE b d) (root v : OmegaNode TreeN.zero) (N : TreeN) :
    omegaHaarFiniteLift d root (r248Trunc b d h (TreeN.succ N)) v =
      omegaHaarFiniteLift d root (r248Trunc b d h N) v + r248CLayerAt b d h root N v := by
  change omegaHaarFiniteLift d root ((r248Trunc b d h N).add (r248Layer b d h N)) v = _
  rw [omegaHaarFiniteLift_add]
  dsimp only
  unfold r248Layer
  rw [r248C_blockPotSumLift d root (fun _ => r248Amplitude b d h N) _ (fun _ => r248_amplitude_balanced b d h N) v]
  rfl

/-- **T6-Übertrag.** Stufenpotential = schließlich konstanter Wert der endlichen Lifts. -/
theorem r248C_stagePotential_of_eventually (b d : TreeN) (h : TreeN.PathLE b d) (ht : R248FormTail b d h)
    (root v : OmegaNode TreeN.zero) (r : QStar) (M : TreeN)
    (hM : ∀ n, TreeN.PathLE M n → omegaHaarFiniteLift d root (r248Trunc b d h n) v = r) :
    omegaHaarStagePotential root d (r248Stage root b d h ht) v = TreeR.ofQ r := by
  let hq : (𝟘 : QStar) < natCast (r248Arity d) := natCast_pos (TreeN.zero_lt_succ _)
  let hp : (𝟘 : QStar) ≤ natCast (r248Arity d) + -𝟙 := le_of_lt (omegaHaarBranching_sub_one_pos d)
  have hconv := omegaHaarRealLiftMC_pointwise d root hq hp
    (omegaHaarFormBalanceMC hq hp (r248MC b d h ht))
    (fun n => omegaHaarBalancePot_balanced hq ((r248MC b d h ht).seq n))
    TreeZ.zeroZ (TreeN.succ TreeN.zero) (TreeN.succ_ne_zero TreeN.zero) v
  have hseq : (fun n => TreeR.ofQ (omegaHaarFiniteLift d root
      ((omegaHaarFormBalanceMC hq hp (r248MC b d h ht)).seq n) v)) =
      fun n => TreeR.ofQ (omegaHaarFiniteLift d root (r248Trunc b d h n) v) := by
    funext n
    change TreeR.ofQ (omegaHaarFiniteLift d root (omegaHaarBalancePot (r248Trunc b d h n)) v) = _
    rw [omegaHaarFiniteLift_congr d root (omegaHaarBalancePot_fixed _ (r248_trunc_balanced b d h n))]
  rw [hseq] at hconv
  exact TreeR.limit_unique hconv (r95C_converges_eventually _ r M hM)

theorem r248C_stage_exterior (b d : TreeN) (h : TreeN.PathLE b d) (ht : R248FormTail b d h)
    (root v : OmegaNode TreeN.zero) (hv : ¬ OmegaInCone TreeN.zero root v) :
    omegaHaarStagePotential root d (r248Stage root b d h ht) v = TreeR.ofQ (r248Constant b d) :=
  r248C_stagePotential_of_eventually b d h ht root v _ TreeN.zero (fun n _ => r248C_trunc_exterior b d h root v n hv)

theorem r248C_constLift (b d : TreeN) (root v : OmegaNode TreeN.zero) :
    omegaHaarFiniteLift d root (r248ConstPot b d) v = r248Constant b d := by
  change omegaHaarCoefficientPotential d root (r248ConstPot b d) v + (r248ConstPot b d).fn [] = _
  rw [show (r248ConstPot b d).fn [] = r248Constant b d from omegaHaarConstantCodePot_nil _ _ _]
  have hs : omegaHaarCoefficientPotential d root (r248ConstPot b d) v = 𝟘 := by
    apply sumL_eq_zero
    intro u _
    have h0 : omegaHaarCodeAmplitude d (r248ConstPot b d) u = fun _ => 𝟘 := by
      funext k
      unfold omegaHaarCodeAmplitude omegaFiniteSectorAmplitudeExtend
      split
      · exact omegaHaarConstantCodePot_cons _ _ _ _ _
      · rfl
    rw [h0]
    exact omegaShiftedHaarMode_zeroAmplitude _ _ _
  rw [hs,zero_add]

theorem r248C_layer_at (b d : TreeN) (h : TreeN.PathLE b d) (root : OmegaNode TreeN.zero) (N : TreeN)
    (u0 : R248Word b) (hu0 : Word.depth u0 = N) (t : R248Word d) :
    r248CLayerAt b d h root N (omegaSelectedWordNode TreeN.zero root (appL t (r248WordIncl b d h u0))) =
      omegaNoteSectorProfile (TreeN.succ d) (Word.depth t)
        (omegaFiniteSectorAmplitudeExtend d (fun c => r248Amplitude b d h N c.idx)
          (omegaSectorFirst (ArityEmbedding.wordOmega t))) := by
  let Ã := omegaFiniteSectorAmplitudeExtend d (fun c => r248Amplitude b d h N c.idx)
  let F := omegaNoteSectorProfile (TreeN.succ d) (Word.depth t) (Ã (omegaSectorFirst (ArityEmbedding.wordOmega t)))
  unfold r248CLayerAt r248LayerWords
  rw [FTree.sumL_mapL]
  have he : sumL (omegaSectorWords (r248Arity b) N) (fun u' =>
      omegaShiftedHaarMode (TreeN.succ d) (omegaSelectedWordNode TreeN.zero root (r248WordIncl b d h u')) Ã
        (omegaSelectedWordNode TreeN.zero root (appL t (r248WordIncl b d h u0)))) =
      sumL (omegaSectorWords (r248Arity b) N) (fun u' => pt u0 u'*F) := by
    apply sumL_congr
    intro u' hu'
    by_cases hh : u' = u0
    · subst u'
      rw [pt_self,one_mul,omegaSelectedWordNode_appL,omegaShiftedHaarMode_selected]
    · rw [pt_ne hh,zero_mul]
      apply omegaShiftedHaarMode_exterior
      intro hc
      obtain ⟨a,ha⟩ := (omegaSelectedCone_iff_suffix TreeN.zero root (r248WordIncl b d h u')
        (appL t (r248WordIncl b d h u0))).mp hc
      have hd : Word.depth (r248WordIncl b d h u0) = Word.depth (r248WordIncl b d h u') := by
        rw [r248_word_depth,r248_word_depth,hu0,omegaSectorWords_depth _ N u' hu']
      apply hh
      apply r248_word_injective b d h
      cases omegaHaarAppL_split t a _ _ ha with
      | inl hx => exact (omegaHaarSuffix_same_depth _ _ hd hx).symm
      | inr hx => exact omegaHaarSuffix_same_depth _ _ hd.symm hx
  rw [he]
  have hm : InL u0 (omegaSectorWords (r248Arity b) N) := by
    rw [← hu0]
    exact omegaSectorWords_complete _ u0
  exact sumL_pt_mem (omegaSectorWords_nodup _ N) hm (fun _ => F)

theorem r248C_layer_off (b d : TreeN) (h : TreeN.PathLE b d) (root : OmegaNode TreeN.zero) (N : TreeN)
    (w : R248Word d)
    (hw : ∀ u', InL u' (omegaSectorWords (r248Arity b) N) →
      ¬ ∃ t : R248Word d, w = appL t (r248WordIncl b d h u')) :
    r248CLayerAt b d h root N (omegaSelectedWordNode TreeN.zero root w) = 𝟘 := by
  unfold r248CLayerAt r248LayerWords
  rw [FTree.sumL_mapL]
  apply sumL_eq_zero
  intro u' hu'
  apply omegaShiftedHaarMode_exterior
  intro hc
  exact hw u' hu' ((omegaSelectedCone_iff_suffix TreeN.zero root _ w).mp hc)

theorem r248C_layer_deep (b d : TreeN) (h : TreeN.PathLE b d) (root : OmegaNode TreeN.zero) (N : TreeN)
    (w : R248Word d) (hw : TreeN.PathLE (Word.depth w) N) :
    r248CLayerAt b d h root N (omegaSelectedWordNode TreeN.zero root w) = 𝟘 := by
  unfold r248CLayerAt r248LayerWords
  rw [FTree.sumL_mapL]
  apply sumL_eq_zero
  intro u' hu'
  letI : Decidable (OmegaInCone TreeN.zero (omegaSelectedWordNode TreeN.zero root (r248WordIncl b d h u'))
      (omegaSelectedWordNode TreeN.zero root w)) := omegaConeDecidable _ _
  by_cases hc : OmegaInCone TreeN.zero (omegaSelectedWordNode TreeN.zero root (r248WordIncl b d h u'))
      (omegaSelectedWordNode TreeN.zero root w)
  · obtain ⟨a,ha⟩ := (omegaSelectedCone_iff_suffix TreeN.zero root _ w).mp hc
    have hdb : Word.depth (r248WordIncl b d h u') = N := by
      rw [r248_word_depth]; exact omegaSectorWords_depth _ N u' hu'
    have hge : TreeN.PathLE N (Word.depth w) := by
      rw [ha,WordAlg.depth_appL,hdb,TreeN.add_comm]
      exact TreeN.le_add N (Word.depth a)
    have hd : Word.depth w = Word.depth (r248WordIncl b d h u') := by
      rw [hdb]; exact TreeN.le_antisymm hw hge
    have hweq := omegaHaarSuffix_same_depth w (r248WordIncl b d h u') hd ⟨a,ha⟩
    rw [hweq]
    exact omegaShiftedHaarMode_root _ _ _
  · exact omegaShiftedHaarMode_exterior _ _ _ _ hc

theorem r248C_trunc_stable (b d : TreeN) (h : TreeN.PathLE b d) (root v : OmegaNode TreeN.zero) (N0 : TreeN)
    (hz : ∀ J, TreeN.PathLE N0 J → r248CLayerAt b d h root J v = 𝟘) :
    ∀ N, TreeN.PathLE N0 N →
      omegaHaarFiniteLift d root (r248Trunc b d h N) v = omegaHaarFiniteLift d root (r248Trunc b d h N0) v := by
  intro N
  induction N with
  | nil =>
    intro hh
    rw [TreeN.le_antisymm hh (TreeN.zero_le N0)]
  | cons c N ih =>
    intro hh
    cases c
    rcases TreeN.eq_or_lt_of_le hh with e | hlt
    · rw [e]
    · have hN : TreeN.PathLE N0 N := TreeN.le_of_lt_succ hlt
      refine (r248C_trunc_step_lift b d h root v N).trans ?_
      rw [hz N hN,add_zero,ih hN]

/-! ## Geschlossene Form der endlichen Lifts -/

/-- `κ = (q−p)/(p−1)`. -/
def r248CKappa (b d : TreeN) : QStar :=
  (natCast (r248Arity d)+-natCast (r248Arity b))*inv (natCast (TreeN.succ b))

theorem r248C_kappa_mul (b d : TreeN) :
    r248CKappa b d*natCast (TreeN.succ b) = (𝟙+natCast (TreeN.succ d))+-(𝟙+natCast (TreeN.succ b)) := by
  have hm : (natCast (TreeN.succ b) : QStar) ≠ 𝟘 := TField.natCast_succ_ne_zero (K := QStar) b
  show ((natCast (r248Arity d)+-natCast (r248Arity b))*inv (natCast (TreeN.succ b)))*natCast (TreeN.succ b) =
    natCast (r248Arity d)+-natCast (r248Arity b)
  rw [mul_assoc,inv_mul_cancel' hm,mul_one]

-- D,k,y
private theorem r248C_cert_lbase : polyCheck
    (PE.var TreeN.zero)
    ((PE.var TreeN.zero)+((PE.var TreeN.zero)*((((PE.var (TreeN.succ TreeN.zero))*(PE.one+(-PE.one)))+(-((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*PE.one)))+(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))))) = true := by
  decide +kernel

-- D,k,m,e,E,d1,W
private theorem r248C_cert_lstep : polyCheck
    ((((PE.var TreeN.zero)+((PE.var TreeN.zero)*((((PE.var (TreeN.succ TreeN.zero))*(PE.one+(-((PE.one+(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))))+(-((PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*((PE.one+(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))))+(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))))))+((((PE.one+(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))+(-(PE.one+(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))))*((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))*(PE.one+(-(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))))))+(((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*(((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))+(-((PE.one+(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))+(-(PE.one+(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))))))))
    ((PE.var TreeN.zero)+((PE.var TreeN.zero)*((((PE.var (TreeN.succ TreeN.zero))*(PE.one+(-(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))))+(-(((PE.one+(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))))+(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))))) = true := by
  decide +kernel

/-- Endlicher Lift auf `t ++ ι(u₀)` bei Trunkierung `|u₀|`:
`D + D·(κ(1−p^{−J}) − q^{−|t|}p^{−J} + q^{−|w|})`. -/
theorem r248C_lift_suffix (b d : TreeN) (h : TreeN.PathLE b d) (root : OmegaNode TreeN.zero) :
    ∀ (u0 : R248Word b) (t : R248Word d),
      omegaHaarFiniteLift d root (r248Trunc b d h (Word.depth u0))
          (omegaSelectedWordNode TreeN.zero root (appL t (r248WordIncl b d h u0))) =
        r248Constant b d+r248Constant b d*((r248CKappa b d*(𝟙+-omegaNoteDecay (TreeN.succ b) (Word.depth u0)))+
          -(omegaNoteDecay (TreeN.succ d) (Word.depth t)*omegaNoteDecay (TreeN.succ b) (Word.depth u0))+
          omegaNoteDecay (TreeN.succ d) (Word.depth (appL t (r248WordIncl b d h u0)))) := by
  intro u0
  induction u0 with
  | nil =>
    intro t
    change omegaHaarFiniteLift d root (r248ConstPot b d) _ =
      r248Constant b d+r248Constant b d*((r248CKappa b d*(𝟙+-omegaNoteDecay (TreeN.succ b) TreeN.zero))+
          -(omegaNoteDecay (TreeN.succ d) (Word.depth t)*omegaNoteDecay (TreeN.succ b) TreeN.zero)+
          omegaNoteDecay (TreeN.succ d) (Word.depth (appL t [])))
    rw [r248C_constLift,appL_nil]
    exact polyCheck_sound (ρ := lookup [r248Constant b d,r248CKappa b d,
      omegaNoteDecay (TreeN.succ d) (Word.depth t)]) r248C_cert_lbase
  | cons c u0 ih =>
    intro t
    let ic : Child (r248Arity d) := omegaHaarStageChildIncl b d h c
    have hw : appL t (r248WordIncl b d h (c::u0)) = appL (appL t [ic]) (r248WordIncl b d h u0) := by
      rw [appL_assoc]
      rfl
    have hdt : Word.depth (appL t [ic]) = TreeN.succ (Word.depth t) := by
      rw [WordAlg.depth_appL,show Word.depth ([ic] : R248Word d) = TreeN.one from rfl,
        TreeN.add_comm (Word.depth t) TreeN.one]
      rfl
    have hfirst : omegaSectorFirst (ArityEmbedding.wordOmega (appL t [ic])) = ic.idx :=
      (omegaSectorFirst_wordOmega_suffix t [] ic).trans rfl
    have hstep := r248C_trunc_step_lift b d h root
      (omegaSelectedWordNode TreeN.zero root (appL t (r248WordIncl b d h (c::u0)))) (Word.depth u0)
    change omegaHaarFiniteLift d root (r248Trunc b d h (TreeN.succ (Word.depth u0))) _ = _
    rw [hstep,hw,ih (appL t [ic]),r248C_layer_at b d h root (Word.depth u0) u0 rfl (appL t [ic]),hfirst,
      r248C_amp_sel b d h (Word.depth u0) ic c.lt,hdt]
    unfold omegaNoteSectorProfile
    rw [← omegaNoteDecay_subdivision (TreeN.succ b) (Word.depth u0),
      ← omegaNoteDecay_subdivision (TreeN.succ d) (Word.depth t)]
    have hc : (((r248Constant b d)+(r248Constant b d)*(((r248CKappa b d)*(𝟙+-((𝟙+(natCast (K := QStar) (TreeN.succ b)))*(omegaNoteDecay (TreeN.succ b) (TreeN.succ (Word.depth u0))))))+-((omegaNoteDecay (TreeN.succ d) (TreeN.succ (Word.depth t)))*((𝟙+(natCast (K := QStar) (TreeN.succ b)))*(omegaNoteDecay (TreeN.succ b) (TreeN.succ (Word.depth u0)))))+(omegaNoteDecay (TreeN.succ d) (Word.depth (appL (appL t [ic]) (r248WordIncl b d h u0))))))+(((𝟙+(natCast (K := QStar) (TreeN.succ d)))+-(𝟙+(natCast (K := QStar) (TreeN.succ b))))*((r248Constant b d)*(omegaNoteDecay (TreeN.succ b) (TreeN.succ (Word.depth u0)))))*(𝟙+-(omegaNoteDecay (TreeN.succ d) (TreeN.succ (Word.depth t)))))+((r248Constant b d)*(omegaNoteDecay (TreeN.succ b) (TreeN.succ (Word.depth u0))))*((r248CKappa b d)*(natCast (K := QStar) (TreeN.succ b))+-((𝟙+(natCast (K := QStar) (TreeN.succ d)))+-(𝟙+(natCast (K := QStar) (TreeN.succ b))))) = (r248Constant b d)+(r248Constant b d)*(((r248CKappa b d)*(𝟙+-(omegaNoteDecay (TreeN.succ b) (TreeN.succ (Word.depth u0)))))+-(((𝟙+(natCast (K := QStar) (TreeN.succ d)))*(omegaNoteDecay (TreeN.succ d) (TreeN.succ (Word.depth t))))*(omegaNoteDecay (TreeN.succ b) (TreeN.succ (Word.depth u0))))+(omegaNoteDecay (TreeN.succ d) (Word.depth (appL (appL t [ic]) (r248WordIncl b d h u0))))) := polyCheck_sound (ρ := lookup [r248Constant b d,r248CKappa b d,natCast (TreeN.succ b),
      natCast (TreeN.succ d),omegaNoteDecay (TreeN.succ b) (TreeN.succ (Word.depth u0)),
      omegaNoteDecay (TreeN.succ d) (TreeN.succ (Word.depth t)),
      omegaNoteDecay (TreeN.succ d) (Word.depth (appL (appL t [ic]) (r248WordIncl b d h u0)))]) r248C_cert_lstep
    rw [r248C_kappa_mul,add_neg_cancel,mul_zero,add_zero] at hc
    exact hc

theorem r248C_lift_pure (b d : TreeN) (h : TreeN.PathLE b d) (root : OmegaNode TreeN.zero) (u0 : R248Word b)
    (N : TreeN) (hN : TreeN.PathLE (Word.depth u0) N) :
    omegaHaarFiniteLift d root (r248Trunc b d h N)
        (omegaSelectedWordNode TreeN.zero root (appL [] (r248WordIncl b d h u0))) =
      r248Constant b d+r248Constant b d*((r248CKappa b d*(𝟙+-omegaNoteDecay (TreeN.succ b) (Word.depth u0)))+
          -(omegaNoteDecay (TreeN.succ d) (Word.depth ([] : R248Word d))*omegaNoteDecay (TreeN.succ b) (Word.depth u0))+
          omegaNoteDecay (TreeN.succ d) (Word.depth (appL [] (r248WordIncl b d h u0)))) := by
  rw [r248C_trunc_stable b d h root _ (Word.depth u0)
    (fun J hJ => r248C_layer_deep b d h root J _ (by
      rw [show Word.depth (appL [] (r248WordIncl b d h u0)) = Word.depth u0 from r248_word_depth b d h u0]
      exact hJ)) N hN]
  exact r248C_lift_suffix b d h root u0 []

-- D,k,m,e,E,d1,W
private theorem r248C_cert_lexit : polyCheck
    (((PE.var TreeN.zero)+((PE.var TreeN.zero)*((((PE.var (TreeN.succ TreeN.zero))*(PE.one+(-((PE.one+(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))))+(-((PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*((PE.one+(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))))+(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))))))+((-((PE.one+(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))))*(PE.one+(-(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))))))
    ((((PE.var TreeN.zero)*(PE.one+(PE.var (TreeN.succ TreeN.zero))))*(PE.one+(-((PE.one+(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))))+((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))))) = true := by
  decide +kernel

/-- Austrittswörter `w = t ++ [x] ++ ι(u₀)`: `D(1+κ)(1 − p^{−J}) + D·q^{−|w|}`. -/
theorem r248C_lift_exit (b d : TreeN) (h : TreeN.PathLE b d) (root : OmegaNode TreeN.zero) (x : Child (r248Arity d))
    (hx : ¬ TreeN.PathLT x.idx (r248Arity b)) (u0 : R248Word b) (t : R248Word d)
    (N : TreeN) (hN : TreeN.PathLE (TreeN.succ (Word.depth u0)) N) :
    omegaHaarFiniteLift d root (r248Trunc b d h N)
        (omegaSelectedWordNode TreeN.zero root (appL t (x :: r248WordIncl b d h u0))) =
      (r248Constant b d*(𝟙+r248CKappa b d))*(𝟙+-omegaNoteDecay (TreeN.succ b) (Word.depth u0))+
        r248Constant b d*omegaNoteDecay (TreeN.succ d) (Word.depth (appL t (x :: r248WordIncl b d h u0))) := by
  let w := appL t (x :: r248WordIncl b d h u0)
  have hw : w = appL (appL t [x]) (r248WordIncl b d h u0) := by
    change appL t (x :: r248WordIncl b d h u0) = _
    rw [appL_assoc]
    rfl
  have hz : ∀ J, TreeN.PathLE (TreeN.succ (Word.depth u0)) J →
      r248CLayerAt b d h root J (omegaSelectedWordNode TreeN.zero root w) = 𝟘 := by
    intro J hJ
    apply r248C_layer_off
    intro u' hu' ⟨a,ha⟩
    have hdb : Word.depth (r248WordIncl b d h u') = J := by
      rw [r248_word_depth]; exact omegaSectorWords_depth _ J u' hu'
    change appL t (x :: r248WordIncl b d h u0) = appL a (r248WordIncl b d h u') at ha
    cases omegaHaarAppL_split t a _ _ ha with
    | inl hx' =>
      obtain ⟨s,hs⟩ := hx'
      have hge : TreeN.PathLE J (TreeN.succ (Word.depth u0)) := by
        have hd := congrArg (fun z : R248Word d => Word.depth z) hs
        change TreeN.succ (Word.depth (r248WordIncl b d h u0)) = Word.depth (appL s (r248WordIncl b d h u')) at hd
        rw [WordAlg.depth_appL,hdb,r248_word_depth,TreeN.add_comm] at hd
        rw [hd]
        exact TreeN.le_add J (Word.depth s)
      have hdeq : Word.depth (x :: r248WordIncl b d h u0) = Word.depth (r248WordIncl b d h u') := by
        rw [hdb]
        change TreeN.succ (Word.depth (r248WordIncl b d h u0)) = J
        rw [r248_word_depth]
        exact TreeN.le_antisymm hJ hge
      have hs' := omegaHaarSuffix_same_depth _ _ hdeq ⟨s,hs⟩
      exact r248C_no_exit b d h x hx u' [] (r248WordIncl b d h u0) hs'.symm
    | inr hx' =>
      obtain ⟨s,hs⟩ := hx'
      exact r248C_no_exit b d h x hx u' s (r248WordIncl b d h u0) hs
  have hstab := r248C_trunc_stable b d h root (omegaSelectedWordNode TreeN.zero root w)
    (TreeN.succ (Word.depth u0)) hz N hN
  change omegaHaarFiniteLift d root (r248Trunc b d h N) (omegaSelectedWordNode TreeN.zero root w) = _
  rw [hstab,r248C_trunc_step_lift]
  have hdt : Word.depth (appL t [x]) = TreeN.succ (Word.depth t) := by
    rw [WordAlg.depth_appL,show Word.depth ([x] : R248Word d) = TreeN.one from rfl,
      TreeN.add_comm (Word.depth t) TreeN.one]
    rfl
  have hfirst : omegaSectorFirst (ArityEmbedding.wordOmega (appL t [x])) = x.idx :=
    (omegaSectorFirst_wordOmega_suffix t [] x).trans rfl
  rw [show Word.depth (appL t (x :: r248WordIncl b d h u0)) =
      Word.depth (appL (appL t [x]) (r248WordIncl b d h u0)) from congrArg Word.depth hw]
  rw [hw,r248C_lift_suffix b d h root u0 (appL t [x]),r248C_layer_at b d h root (Word.depth u0) u0 rfl (appL t [x]),
    hfirst,r248C_amp_exit b d h _ x hx,hdt]
  unfold omegaNoteSectorProfile
  rw [← omegaNoteDecay_subdivision (TreeN.succ b) (Word.depth u0)]
  exact polyCheck_sound (ρ := lookup [r248Constant b d,r248CKappa b d,natCast (TreeN.succ b),
    natCast (TreeN.succ d),omegaNoteDecay (TreeN.succ b) (TreeN.succ (Word.depth u0)),
    omegaNoteDecay (TreeN.succ d) (TreeN.succ (Word.depth t)),
    omegaNoteDecay (TreeN.succ d) (Word.depth (appL (appL t [x]) (r248WordIncl b d h u0)))]) r248C_cert_lexit

/-! ## Stufenpotential und Liftformel -/

-- D,k,J,W
private theorem r248C_cert_lpure : polyCheck
    ((PE.var TreeN.zero)+((PE.var TreeN.zero)*((((PE.var (TreeN.succ TreeN.zero))*(PE.one+(-(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))))+(-(PE.one*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))))+(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))
    ((((PE.var TreeN.zero)*(PE.one+(PE.var (TreeN.succ TreeN.zero))))*(PE.one+(-(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))))+((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))) = true := by
  decide +kernel

theorem r248C_stage_pure (b d : TreeN) (h : TreeN.PathLE b d) (ht : R248FormTail b d h) (root : OmegaNode TreeN.zero)
    (u0 : R248Word b) :
    omegaHaarStagePotential root d (r248Stage root b d h ht)
        (omegaSelectedWordNode TreeN.zero root (r248WordIncl b d h u0)) =
      TreeR.ofQ ((r248Constant b d*(𝟙+r248CKappa b d))*(𝟙+-omegaNoteDecay (TreeN.succ b) (Word.depth u0))+
        r248Constant b d*omegaNoteDecay (TreeN.succ d) (Word.depth u0)) := by
  apply r248C_stagePotential_of_eventually b d h ht root _ _ (Word.depth u0)
  intro N hN
  refine (r248C_lift_pure b d h root u0 N hN).trans ?_
  rw [show omegaNoteDecay (TreeN.succ d) (Word.depth ([] : R248Word d)) = 𝟙 from rfl,
    show Word.depth (appL [] (r248WordIncl b d h u0)) = Word.depth u0 from r248_word_depth b d h u0]
  exact polyCheck_sound (ρ := lookup [r248Constant b d,r248CKappa b d,
    omegaNoteDecay (TreeN.succ b) (Word.depth u0),omegaNoteDecay (TreeN.succ d) (Word.depth u0)]) r248C_cert_lpure

theorem r248C_stage_exit (b d : TreeN) (h : TreeN.PathLE b d) (ht : R248FormTail b d h) (root : OmegaNode TreeN.zero)
    (x : Child (r248Arity d)) (hx : ¬ TreeN.PathLT x.idx (r248Arity b)) (u0 : R248Word b) (t : R248Word d) :
    omegaHaarStagePotential root d (r248Stage root b d h ht)
        (omegaSelectedWordNode TreeN.zero root (appL t (x :: r248WordIncl b d h u0))) =
      TreeR.ofQ ((r248Constant b d*(𝟙+r248CKappa b d))*(𝟙+-omegaNoteDecay (TreeN.succ b) (Word.depth u0))+
        r248Constant b d*omegaNoteDecay (TreeN.succ d) (Word.depth (appL t (x :: r248WordIncl b d h u0)))) :=
  r248C_stagePotential_of_eventually b d h ht root _ _ (TreeN.succ (Word.depth u0)) (r248C_lift_exit b d h root x hx u0 t)

-- m,e,iP,ie,r
private theorem r248C_cert_DK : polyCheck
    ((((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))*(PE.one+(((PE.one+(PE.var (TreeN.succ TreeN.zero)))+(-(PE.one+(PE.var TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))))
    (((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))+((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*((((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ TreeN.zero)))*((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))+(-PE.one))))+((((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))*(PE.one+(-((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))))) = true := by
  decide +kernel

/-- `D·(1+κ) = 1/p`. -/
theorem r248C_DK (b d : TreeN) : r248Constant b d*(𝟙+r248CKappa b d) = inv (natCast (r248Arity b)) := by
  have hm : (natCast (TreeN.succ b) : QStar) ≠ 𝟘 := TField.natCast_succ_ne_zero (K := QStar) b
  have he : (natCast (TreeN.succ d) : QStar) ≠ 𝟘 := TField.natCast_succ_ne_zero (K := QStar) d
  have hie : inv (natCast (TreeN.succ d))*natCast (K := QStar) (TreeN.succ d) = 𝟙 := inv_mul_cancel' he
  have hmr : natCast (K := QStar) (TreeN.succ b)*inv (natCast (TreeN.succ b)) = 𝟙 := mul_inv_cancel' hm
  have hc : (((natCast (K := QStar) (TreeN.succ b))*(inv (natCast (K := QStar) (r248Arity b))))*(inv (natCast (K := QStar) (TreeN.succ d))))*(𝟙+((𝟙+(natCast (K := QStar) (TreeN.succ d)))+-(𝟙+(natCast (K := QStar) (TreeN.succ b))))*(inv (natCast (K := QStar) (TreeN.succ b)))) = (inv (natCast (K := QStar) (r248Arity b)))+(inv (natCast (K := QStar) (r248Arity b)))*(((inv (natCast (K := QStar) (TreeN.succ d)))*(natCast (K := QStar) (TreeN.succ d)))*((natCast (K := QStar) (TreeN.succ b))*(inv (natCast (K := QStar) (TreeN.succ b))))+-𝟙)+(((natCast (K := QStar) (TreeN.succ b))*(inv (natCast (K := QStar) (r248Arity b))))*(inv (natCast (K := QStar) (TreeN.succ d))))*(𝟙+-((natCast (K := QStar) (TreeN.succ b))*(inv (natCast (K := QStar) (TreeN.succ b))))) := polyCheck_sound (ρ := lookup [natCast (K := QStar) (TreeN.succ b),natCast (K := QStar) (TreeN.succ d),
    inv (natCast (K := QStar) (r248Arity b)),inv (natCast (K := QStar) (TreeN.succ d)),
    inv (natCast (K := QStar) (TreeN.succ b))]) r248C_cert_DK
  rw [hie,hmr,mul_one,add_neg_cancel,mul_zero,add_zero,mul_zero,add_zero] at hc
  exact hc

/-- **R248C, Liftformel** für jede Stufe `r248Stage root b d h ht`. -/
theorem r248C_lift_of_tail (root : OmegaNode TreeN.zero) (b d : TreeN) (h : TreeN.PathLE b d)
    (ht : R248FormTail b d h) : R248LiftFormula root b d h ht := by
  refine ⟨fun w => ?_,fun v hv => r248C_stage_exterior b d h ht root v hv⟩
  unfold r248Input
  rcases r248C_word_split b d h w with ⟨u,rfl⟩ | ⟨t,x,u,hx,rfl⟩
  · rw [r248C_stage_pure,r248C_scan_incl,r248_word_depth,r248C_DK]
  · rw [r248C_stage_exit b d h ht root x hx,r248C_scan_exitWord b d h x hx,r248C_DK]

/-- **Hauptsatz R248C.** Liftformel ohne Hypothese, für alle `p ≤ q` und jede Wurzel. -/
theorem r248C_liftFormula (root : OmegaNode TreeN.zero) (b d : TreeN) (h : TreeN.PathLE b d) :
    R248LiftFormula root b d h (r248C_formTail b d h) :=
  r248C_lift_of_tail root b d h (r248C_formTail b d h)

/-- `0 ≤ D ≤ 1`. -/
theorem r248C_const_bounds (b d : TreeN) : (𝟘 : QStar) ≤ r248Constant b d ∧ r248Constant b d ≤ 𝟙 := by
  have hP : (𝟘 : QStar) < natCast (r248Arity b) := natCast_pos (TreeN.zero_lt_succ _)
  have he : (𝟘 : QStar) < natCast (TreeN.succ d) := natCast_pos (TreeN.zero_lt_succ _)
  have hm0 : (𝟘 : QStar) ≤ natCast (TreeN.succ b) := TOField.natCast_nonneg _
  have hiP := le_of_lt (inv_pos hP)
  have hie := le_of_lt (inv_pos he)
  refine ⟨TOField.mul_nonneg (TOField.mul_nonneg hm0 hiP) hie,?_⟩
  have hmP : natCast (K := QStar) (TreeN.succ b) ≤ natCast (r248Arity b) := by
    change natCast (K := QStar) (TreeN.succ b) ≤ 𝟙+natCast (TreeN.succ b)
    have h' := TOField.le_add_of_nonneg_right (x := natCast (K := QStar) (TreeN.succ b)) (TOField.zero_le_one (K := QStar))
    rw [add_comm] at h'
    exact h'
  have h1 : natCast (K := QStar) (TreeN.succ b)*inv (natCast (r248Arity b)) ≤ 𝟙 := by
    have h' := TOField.mul_le_mul_of_nonneg_right hiP hmP
    rw [mul_inv_cancel' (LocalStar.ne_zero_of_pos hP)] at h'
    exact h'
  have h2 : inv (natCast (K := QStar) (TreeN.succ d)) ≤ 𝟙 := by
    have h1e : (𝟙 : QStar) ≤ natCast (TreeN.succ d) := by
      change (𝟙 : QStar) ≤ 𝟙+natCast d
      exact TOField.le_add_of_nonneg_right (TOField.natCast_nonneg d)
    have h' := TOField.inv_le_inv (zero_lt_one (K := QStar)) h1e
    rw [inv_one] at h'
    exact h'
  have h' := TOField.mul_le_mul (TOField.mul_nonneg hm0 hiP) h1 hie h2
  rw [one_mul] at h'
  exact h'



/-! ## Exakte Haar-Schichtenergie und Profilenergie -/

/-- `E(L_n) = p^n·(1 − 1/q)·Σ_c A_n(c)²` (Haar-Koeffizientenschicht, nicht Kantenebene). -/
theorem r248C_layer_energy (b d : TreeN) (h : TreeN.PathLE b d) (n : TreeN) :
    omegaHaarFiniteEnergyPair (r248Layer b d h n) (r248Layer b d h n) =
      omegaWordLevelCount (r248Arity b) n*((𝟙 + -inv (natCast (r248Arity d)))*
        FinSum.sumC (r248Arity d) (fun c => r248Amplitude b d h n c.idx*r248Amplitude b d h n c.idx)) := by
  let hq : (𝟘 : QStar) < natCast (r248Arity d) := natCast_pos (TreeN.zero_lt_succ _)
  let A := fun _ : R248Word d => r248Amplitude b d h n
  let S := FinSum.sumC (r248Arity d) (fun c => r248Amplitude b d h n c.idx*r248Amplitude b d h n c.idx)
  let W := omegaSectorCylinderWeight (r248Arity d) (TreeN.succ n)
  have hblock : ∀ u, InL u (r248LayerWords b d h n) →
      omegaHaarWeightedPair (omegaCylinderCodePot hq (omegaHaarBlockCode u (A u))) (r248Layer b d h n) = W*S := by
    intro u hu
    rw [omegaHaarWeightedPair_block_test hq u (A u) (r248_amplitude_balanced b d h n),r248C_layer_depth b d h n u hu]
    apply congrArg (fun x => W*x)
    apply FinSum.sumC_congr
    intro c
    rw [r248C_layer_coeff b d h n u hu c]
  have hsplit : omegaHaarFiniteEnergyPair (r248Layer b d h n) (r248Layer b d h n) =
      sumL (r248LayerWords b d h n) (fun _ => (𝟙 + -inv (natCast (r248Arity d)))*S) := by
    unfold r248Layer
    rw [omegaHaarFiniteEnergyPair_sum]
    apply sumL_congr
    intro u hu
    rw [omegaHaarFiniteEnergyPair_block_test hq u (A u) (r248_amplitude_balanced b d h n)]
    change omegaHaarEnergyRate (r248Arity d) (Word.depth u)*
        omegaHaarWeightedPair (omegaCylinderCodePot hq (omegaHaarBlockCode u (A u))) (r248Layer b d h n) = _
    rw [hblock u hu,r248C_layer_depth b d h n u hu,← mul_assoc,omegaHaarEnergyRate_weight _ _ hq]
  rw [hsplit]
  unfold r248LayerWords
  rw [FTree.sumL_mapL,omegaSectorWords_sum,omegaWordLevelSum_const]

/-- `Γ = (1−1/q)·p·q·(q−p)·(D/p)²`. -/
def r248CGamma (b d : TreeN) : QStar :=
  (𝟙 + -inv (natCast (r248Arity d)))*((natCast (r248Arity b)*natCast (r248Arity d))*
    ((natCast (r248Arity d)+-natCast (r248Arity b))*
      ((r248Constant b d*inv (natCast (r248Arity b)))*(r248Constant b d*inv (natCast (r248Arity b))))))

-- c,R,P,Q,a,e
private theorem r248C_cert_egam : polyCheck
    ((PE.var TreeN.zero)*((PE.var (TreeN.succ TreeN.zero))*(((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))*(((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))+(-(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))))*(((PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))*((PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))))))))
    ((((PE.var (TreeN.succ TreeN.zero))*(((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))*(((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))+(-(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))))*((PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))*((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))) = true := by
  decide +kernel

/-- `E(L_n) = Γ·p^{−n}`. -/
theorem r248C_layer_energy_closed (b d : TreeN) (h : TreeN.PathLE b d) (n : TreeN) :
    omegaHaarFiniteEnergyPair (r248Layer b d h n) (r248Layer b d h n) =
      r248CGamma b d*omegaNoteDecay (TreeN.succ b) n := by
  rw [r248C_layer_energy,r248C_amp_sq]
  have hs : r248Scale b d n = (r248Constant b d*inv (natCast (r248Arity b)))*omegaNoteDecay (TreeN.succ b) n := rfl
  rw [hs]
  calc _ = (r248CGamma b d*omegaNoteDecay (TreeN.succ b) n)*
        (omegaWordLevelCount (r248Arity b) n*omegaNoteDecay (TreeN.succ b) n) :=
        polyCheck_sound (ρ := lookup [omegaWordLevelCount (r248Arity b) n,𝟙 + -inv (natCast (K := QStar) (r248Arity d)),
          natCast (K := QStar) (r248Arity b),natCast (K := QStar) (r248Arity d),
          r248Constant b d*inv (natCast (r248Arity b)),omegaNoteDecay (TreeN.succ b) n]) r248C_cert_egam
    _ = _ := by rw [r248C_count_decay,mul_one]

theorem r248C_const_energy (b d : TreeN) :
    omegaHaarFiniteEnergyPair (r248ConstPot b d) (r248ConstPot b d) = 𝟘 := by
  unfold omegaHaarFiniteEnergyPair r248ConstPot
  rw [omegaHaarWeightedPair_congr (omegaHaarSpectralPot_constant _ _ _) (FinPot.Eqv.refl _)]
  apply omegaHaarWeightedPair_zero_of_product
  intro w
  exact zero_mul _

theorem r248C_trunc_energy_step (b d : TreeN) (h : TreeN.PathLE b d) (n : TreeN) :
    omegaHaarFiniteEnergyPair (r248Trunc b d h (TreeN.succ n)) (r248Trunc b d h (TreeN.succ n)) =
      omegaHaarFiniteEnergyPair (r248Trunc b d h n) (r248Trunc b d h n) +
        omegaHaarFiniteEnergyPair (r248Layer b d h n) (r248Layer b d h n) := by
  have hTL : omegaHaarFiniteEnergyPair (r248Trunc b d h n) (r248Layer b d h n) = 𝟘 :=
    r248C_layer_weighted_zero b d h n _ (omegaHaarSeriesSpectral_vanish _ (r248C_trunc_vanish b d h n))
  have hLT : omegaHaarFiniteEnergyPair (r248Layer b d h n) (r248Trunc b d h n) = 𝟘 := by
    rw [omegaHaarFiniteEnergyPair_comm]; exact hTL
  change omegaHaarFiniteEnergyPair ((r248Trunc b d h n).add (r248Layer b d h n))
    ((r248Trunc b d h n).add (r248Layer b d h n)) = _
  rw [omegaHaarFiniteEnergyPair_add_left,omegaHaarFiniteEnergyPair_add_right,omegaHaarFiniteEnergyPair_add_right,
    hTL,hLT,add_zero,zero_add]

/-- **Profilenergie** `E(Z) = C²(p−1)(q−p)/(q−1) = (p−1)(q−p)/(p²(q−1))`, `C = 1/p`. -/
def r248CEnergy (b d : TreeN) : QStar :=
  (inv (natCast (r248Arity b))*inv (natCast (r248Arity b)))*
    (natCast (TreeN.succ b)*((natCast (r248Arity d)+-natCast (r248Arity b))*inv (natCast (TreeN.succ d))))

-- m,e,iP,iQ,ie
private theorem r248C_cert_ggam : polyCheck
    (((PE.one+(-(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*(((PE.one+(PE.var TreeN.zero))*(PE.one+(PE.var (TreeN.succ TreeN.zero))))*(((PE.one+(PE.var (TreeN.succ TreeN.zero)))+(-(PE.one+(PE.var TreeN.zero))))*(((((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*((((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))))))*(PE.one+(PE.var TreeN.zero)))
    (((((PE.var TreeN.zero)*(((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*((PE.var TreeN.zero)*(((PE.one+(PE.var (TreeN.succ TreeN.zero)))+(-(PE.one+(PE.var TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))))+(((((((((((((((((PE.var TreeN.zero)*(PE.var TreeN.zero))*(PE.var TreeN.zero))*(PE.var TreeN.zero))*(PE.var TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))+(-(((((((((((PE.var TreeN.zero)*(PE.var TreeN.zero))*(PE.var TreeN.zero))*(PE.var TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*(PE.var (TreeN.succ TreeN.zero)))))+((PE.one+PE.one)*((((((((((PE.var TreeN.zero)*(PE.var TreeN.zero))*(PE.var TreeN.zero))*(PE.var TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))))+(-((PE.one+PE.one)*((((((((((PE.var TreeN.zero)*(PE.var TreeN.zero))*(PE.var TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*(PE.var (TreeN.succ TreeN.zero))))))+(((((((((PE.var TreeN.zero)*(PE.var TreeN.zero))*(PE.var TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))+(-(((((((((PE.var TreeN.zero)*(PE.var TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*(PE.var (TreeN.succ TreeN.zero)))))*(((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.one+(PE.var (TreeN.succ TreeN.zero))))+(-PE.one))))+(((((((((((((((((((((((-((((((((((PE.var TreeN.zero)*(PE.var TreeN.zero))*(PE.var TreeN.zero))*(PE.var TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*(PE.var (TreeN.succ TreeN.zero))))+((((((((((PE.var TreeN.zero)*(PE.var TreeN.zero))*(PE.var TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*(PE.var (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ TreeN.zero))))+(-(((((((((PE.var TreeN.zero)*(PE.var TreeN.zero))*(PE.var TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*(PE.var (TreeN.succ TreeN.zero)))))+(-((((((((PE.var TreeN.zero)*(PE.var TreeN.zero))*(PE.var TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*(PE.var (TreeN.succ TreeN.zero)))))+(((((((((PE.var TreeN.zero)*(PE.var TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*(PE.var (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ TreeN.zero))))+((((((((PE.var TreeN.zero)*(PE.var TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*(PE.var (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ TreeN.zero))))+(-((((((PE.var TreeN.zero)*(PE.var TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*(PE.var (TreeN.succ TreeN.zero)))))+((((PE.var TreeN.zero)*(PE.var TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))+((((((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*(PE.var (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ TreeN.zero))))+(((((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*(PE.var (TreeN.succ TreeN.zero))))+(-((((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*(PE.var (TreeN.succ TreeN.zero)))))+(-(((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))))+(-((((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*(PE.var (TreeN.succ TreeN.zero)))))+((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))+(-(((((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*(PE.var (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ TreeN.zero)))))+(-((((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*(PE.var (TreeN.succ TreeN.zero)))))+(((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*(PE.var (TreeN.succ TreeN.zero))))+((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))+((((PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*(PE.var (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ TreeN.zero))))+((PE.one+PE.one)*(((PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*(PE.var (TreeN.succ TreeN.zero)))))+(-((PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))*(PE.var (TreeN.succ TreeN.zero)))))+(-((PE.one+PE.one)*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))))*(((PE.one+(PE.var TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))+(-PE.one))))+((((((((-((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))+((((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*(PE.var (TreeN.succ TreeN.zero))))+(((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))+(-((PE.one+PE.one)*(((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*(PE.var (TreeN.succ TreeN.zero))))))+(-((PE.one+(PE.one+PE.one))*((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))))+((PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))*(PE.var (TreeN.succ TreeN.zero))))+((PE.one+PE.one)*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))*(((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))+(-PE.one)))) = true := by
  decide +kernel

/-- `Γ·p = (p−1)·E(Z)`. -/
theorem r248C_gamma_energy (b d : TreeN) :
    r248CGamma b d*natCast (r248Arity b) = natCast (TreeN.succ b)*r248CEnergy b d := by
  have hP : (natCast (r248Arity b) : QStar) ≠ 𝟘 := omegaNoteArity_ne_zero (TreeN.succ b)
  have hQ : (natCast (r248Arity d) : QStar) ≠ 𝟘 := omegaNoteArity_ne_zero (TreeN.succ d)
  have he : (natCast (TreeN.succ d) : QStar) ≠ 𝟘 := TField.natCast_succ_ne_zero (K := QStar) d
  have h1 : ((inv (natCast (K := QStar) (r248Arity d)))*(𝟙+(natCast (K := QStar) (TreeN.succ d)))) = 𝟙 := inv_mul_cancel' hQ
  have h2 : ((𝟙+(natCast (K := QStar) (TreeN.succ b)))*(inv (natCast (K := QStar) (r248Arity b)))) = 𝟙 := mul_inv_cancel' hP
  have h3 : ((natCast (K := QStar) (TreeN.succ d))*(inv (natCast (K := QStar) (TreeN.succ d)))) = 𝟙 := mul_inv_cancel' he
  have hc : ((𝟙+-(inv (natCast (K := QStar) (r248Arity d))))*(((𝟙+(natCast (K := QStar) (TreeN.succ b)))*(𝟙+(natCast (K := QStar) (TreeN.succ d))))*(((𝟙+(natCast (K := QStar) (TreeN.succ d)))+-(𝟙+(natCast (K := QStar) (TreeN.succ b))))*(((((natCast (K := QStar) (TreeN.succ b))*(inv (natCast (K := QStar) (r248Arity b))))*(inv (natCast (K := QStar) (TreeN.succ d))))*(inv (natCast (K := QStar) (r248Arity b))))*((((natCast (K := QStar) (TreeN.succ b))*(inv (natCast (K := QStar) (r248Arity b))))*(inv (natCast (K := QStar) (TreeN.succ d))))*(inv (natCast (K := QStar) (r248Arity b))))))))*(𝟙+(natCast (K := QStar) (TreeN.succ b))) = ((((natCast (K := QStar) (TreeN.succ b))*(((inv (natCast (K := QStar) (r248Arity b)))*(inv (natCast (K := QStar) (r248Arity b))))*((natCast (K := QStar) (TreeN.succ b))*(((𝟙+(natCast (K := QStar) (TreeN.succ d)))+-(𝟙+(natCast (K := QStar) (TreeN.succ b))))*(inv (natCast (K := QStar) (TreeN.succ d))))))+(((((((((((((((((natCast (K := QStar) (TreeN.succ b))*(natCast (K := QStar) (TreeN.succ b)))*(natCast (K := QStar) (TreeN.succ b)))*(natCast (K := QStar) (TreeN.succ b)))*(natCast (K := QStar) (TreeN.succ b)))*(inv (natCast (K := QStar) (r248Arity b))))*(inv (natCast (K := QStar) (r248Arity b))))*(inv (natCast (K := QStar) (r248Arity b))))*(inv (natCast (K := QStar) (r248Arity b))))*(inv (natCast (K := QStar) (TreeN.succ d))))*(inv (natCast (K := QStar) (TreeN.succ d))))+(-(((((((((((natCast (K := QStar) (TreeN.succ b))*(natCast (K := QStar) (TreeN.succ b)))*(natCast (K := QStar) (TreeN.succ b)))*(natCast (K := QStar) (TreeN.succ b)))*(inv (natCast (K := QStar) (r248Arity b))))*(inv (natCast (K := QStar) (r248Arity b))))*(inv (natCast (K := QStar) (r248Arity b))))*(inv (natCast (K := QStar) (r248Arity b))))*(inv (natCast (K := QStar) (TreeN.succ d))))*(inv (natCast (K := QStar) (TreeN.succ d))))*(natCast (K := QStar) (TreeN.succ d)))))+((𝟙+𝟙)*((((((((((natCast (K := QStar) (TreeN.succ b))*(natCast (K := QStar) (TreeN.succ b)))*(natCast (K := QStar) (TreeN.succ b)))*(natCast (K := QStar) (TreeN.succ b)))*(inv (natCast (K := QStar) (r248Arity b))))*(inv (natCast (K := QStar) (r248Arity b))))*(inv (natCast (K := QStar) (r248Arity b))))*(inv (natCast (K := QStar) (r248Arity b))))*(inv (natCast (K := QStar) (TreeN.succ d))))*(inv (natCast (K := QStar) (TreeN.succ d))))))+(-((𝟙+𝟙)*((((((((((natCast (K := QStar) (TreeN.succ b))*(natCast (K := QStar) (TreeN.succ b)))*(natCast (K := QStar) (TreeN.succ b)))*(inv (natCast (K := QStar) (r248Arity b))))*(inv (natCast (K := QStar) (r248Arity b))))*(inv (natCast (K := QStar) (r248Arity b))))*(inv (natCast (K := QStar) (r248Arity b))))*(inv (natCast (K := QStar) (TreeN.succ d))))*(inv (natCast (K := QStar) (TreeN.succ d))))*(natCast (K := QStar) (TreeN.succ d))))))+(((((((((natCast (K := QStar) (TreeN.succ b))*(natCast (K := QStar) (TreeN.succ b)))*(natCast (K := QStar) (TreeN.succ b)))*(inv (natCast (K := QStar) (r248Arity b))))*(inv (natCast (K := QStar) (r248Arity b))))*(inv (natCast (K := QStar) (r248Arity b))))*(inv (natCast (K := QStar) (r248Arity b))))*(inv (natCast (K := QStar) (TreeN.succ d))))*(inv (natCast (K := QStar) (TreeN.succ d)))))+(-(((((((((natCast (K := QStar) (TreeN.succ b))*(natCast (K := QStar) (TreeN.succ b)))*(inv (natCast (K := QStar) (r248Arity b))))*(inv (natCast (K := QStar) (r248Arity b))))*(inv (natCast (K := QStar) (r248Arity b))))*(inv (natCast (K := QStar) (r248Arity b))))*(inv (natCast (K := QStar) (TreeN.succ d))))*(inv (natCast (K := QStar) (TreeN.succ d))))*(natCast (K := QStar) (TreeN.succ d)))))*(((inv (natCast (K := QStar) (r248Arity d)))*(𝟙+(natCast (K := QStar) (TreeN.succ d))))+-𝟙)))+(((((((((((((((((((((((-((((((((((natCast (K := QStar) (TreeN.succ b))*(natCast (K := QStar) (TreeN.succ b)))*(natCast (K := QStar) (TreeN.succ b)))*(natCast (K := QStar) (TreeN.succ b)))*(inv (natCast (K := QStar) (r248Arity b))))*(inv (natCast (K := QStar) (r248Arity b))))*(inv (natCast (K := QStar) (r248Arity b))))*(inv (natCast (K := QStar) (TreeN.succ d))))*(inv (natCast (K := QStar) (TreeN.succ d))))*(natCast (K := QStar) (TreeN.succ d))))+((((((((((natCast (K := QStar) (TreeN.succ b))*(natCast (K := QStar) (TreeN.succ b)))*(natCast (K := QStar) (TreeN.succ b)))*(inv (natCast (K := QStar) (r248Arity b))))*(inv (natCast (K := QStar) (r248Arity b))))*(inv (natCast (K := QStar) (r248Arity b))))*(inv (natCast (K := QStar) (TreeN.succ d))))*(inv (natCast (K := QStar) (TreeN.succ d))))*(natCast (K := QStar) (TreeN.succ d)))*(natCast (K := QStar) (TreeN.succ d))))+(-(((((((((natCast (K := QStar) (TreeN.succ b))*(natCast (K := QStar) (TreeN.succ b)))*(natCast (K := QStar) (TreeN.succ b)))*(inv (natCast (K := QStar) (r248Arity b))))*(inv (natCast (K := QStar) (r248Arity b))))*(inv (natCast (K := QStar) (r248Arity b))))*(inv (natCast (K := QStar) (TreeN.succ d))))*(inv (natCast (K := QStar) (TreeN.succ d))))*(natCast (K := QStar) (TreeN.succ d)))))+(-((((((((natCast (K := QStar) (TreeN.succ b))*(natCast (K := QStar) (TreeN.succ b)))*(natCast (K := QStar) (TreeN.succ b)))*(inv (natCast (K := QStar) (r248Arity b))))*(inv (natCast (K := QStar) (r248Arity b))))*(inv (natCast (K := QStar) (TreeN.succ d))))*(inv (natCast (K := QStar) (TreeN.succ d))))*(natCast (K := QStar) (TreeN.succ d)))))+(((((((((natCast (K := QStar) (TreeN.succ b))*(natCast (K := QStar) (TreeN.succ b)))*(inv (natCast (K := QStar) (r248Arity b))))*(inv (natCast (K := QStar) (r248Arity b))))*(inv (natCast (K := QStar) (r248Arity b))))*(inv (natCast (K := QStar) (TreeN.succ d))))*(inv (natCast (K := QStar) (TreeN.succ d))))*(natCast (K := QStar) (TreeN.succ d)))*(natCast (K := QStar) (TreeN.succ d))))+((((((((natCast (K := QStar) (TreeN.succ b))*(natCast (K := QStar) (TreeN.succ b)))*(inv (natCast (K := QStar) (r248Arity b))))*(inv (natCast (K := QStar) (r248Arity b))))*(inv (natCast (K := QStar) (TreeN.succ d))))*(inv (natCast (K := QStar) (TreeN.succ d))))*(natCast (K := QStar) (TreeN.succ d)))*(natCast (K := QStar) (TreeN.succ d))))+(-((((((natCast (K := QStar) (TreeN.succ b))*(natCast (K := QStar) (TreeN.succ b)))*(inv (natCast (K := QStar) (r248Arity b))))*(inv (natCast (K := QStar) (TreeN.succ d))))*(inv (natCast (K := QStar) (TreeN.succ d))))*(natCast (K := QStar) (TreeN.succ d)))))+((((natCast (K := QStar) (TreeN.succ b))*(natCast (K := QStar) (TreeN.succ b)))*(inv (natCast (K := QStar) (r248Arity b))))*(inv (natCast (K := QStar) (TreeN.succ d)))))+((((((natCast (K := QStar) (TreeN.succ b))*(inv (natCast (K := QStar) (r248Arity b))))*(inv (natCast (K := QStar) (TreeN.succ d))))*(inv (natCast (K := QStar) (TreeN.succ d))))*(natCast (K := QStar) (TreeN.succ d)))*(natCast (K := QStar) (TreeN.succ d))))+(((((natCast (K := QStar) (TreeN.succ b))*(inv (natCast (K := QStar) (r248Arity b))))*(inv (natCast (K := QStar) (TreeN.succ d))))*(inv (natCast (K := QStar) (TreeN.succ d))))*(natCast (K := QStar) (TreeN.succ d))))+(-((((natCast (K := QStar) (TreeN.succ b))*(inv (natCast (K := QStar) (r248Arity b))))*(inv (natCast (K := QStar) (TreeN.succ d))))*(natCast (K := QStar) (TreeN.succ d)))))+(-(((natCast (K := QStar) (TreeN.succ b))*(inv (natCast (K := QStar) (r248Arity b))))*(inv (natCast (K := QStar) (TreeN.succ d))))))+(-((((natCast (K := QStar) (TreeN.succ b))*(inv (natCast (K := QStar) (TreeN.succ d))))*(inv (natCast (K := QStar) (TreeN.succ d))))*(natCast (K := QStar) (TreeN.succ d)))))+((natCast (K := QStar) (TreeN.succ b))*(inv (natCast (K := QStar) (TreeN.succ d)))))+(-(((((inv (natCast (K := QStar) (r248Arity b)))*(inv (natCast (K := QStar) (TreeN.succ d))))*(inv (natCast (K := QStar) (TreeN.succ d))))*(natCast (K := QStar) (TreeN.succ d)))*(natCast (K := QStar) (TreeN.succ d)))))+(-((((inv (natCast (K := QStar) (r248Arity b)))*(inv (natCast (K := QStar) (TreeN.succ d))))*(inv (natCast (K := QStar) (TreeN.succ d))))*(natCast (K := QStar) (TreeN.succ d)))))+(((inv (natCast (K := QStar) (r248Arity b)))*(inv (natCast (K := QStar) (TreeN.succ d))))*(natCast (K := QStar) (TreeN.succ d))))+((inv (natCast (K := QStar) (r248Arity b)))*(inv (natCast (K := QStar) (TreeN.succ d)))))+((((inv (natCast (K := QStar) (TreeN.succ d)))*(inv (natCast (K := QStar) (TreeN.succ d))))*(natCast (K := QStar) (TreeN.succ d)))*(natCast (K := QStar) (TreeN.succ d))))+((𝟙+𝟙)*(((inv (natCast (K := QStar) (TreeN.succ d)))*(inv (natCast (K := QStar) (TreeN.succ d))))*(natCast (K := QStar) (TreeN.succ d)))))+(-((inv (natCast (K := QStar) (TreeN.succ d)))*(natCast (K := QStar) (TreeN.succ d)))))+(-((𝟙+𝟙)*(inv (natCast (K := QStar) (TreeN.succ d))))))*(((𝟙+(natCast (K := QStar) (TreeN.succ b)))*(inv (natCast (K := QStar) (r248Arity b))))+-𝟙)))+((((((((-((natCast (K := QStar) (TreeN.succ b))*(inv (natCast (K := QStar) (TreeN.succ d)))))+((((inv (natCast (K := QStar) (r248Arity b)))*(inv (natCast (K := QStar) (r248Arity b))))*(inv (natCast (K := QStar) (TreeN.succ d))))*(natCast (K := QStar) (TreeN.succ d))))+(((inv (natCast (K := QStar) (r248Arity b)))*(inv (natCast (K := QStar) (r248Arity b))))*(inv (natCast (K := QStar) (TreeN.succ d)))))+(-((𝟙+𝟙)*(((inv (natCast (K := QStar) (r248Arity b)))*(inv (natCast (K := QStar) (TreeN.succ d))))*(natCast (K := QStar) (TreeN.succ d))))))+(-((𝟙+(𝟙+𝟙))*((inv (natCast (K := QStar) (r248Arity b)))*(inv (natCast (K := QStar) (TreeN.succ d)))))))+((inv (natCast (K := QStar) (TreeN.succ d)))*(natCast (K := QStar) (TreeN.succ d))))+((𝟙+𝟙)*(inv (natCast (K := QStar) (TreeN.succ d)))))*(((natCast (K := QStar) (TreeN.succ d))*(inv (natCast (K := QStar) (TreeN.succ d))))+-𝟙))) := polyCheck_sound (ρ := lookup [natCast (K := QStar) (TreeN.succ b),
    natCast (K := QStar) (TreeN.succ d),inv (natCast (K := QStar) (r248Arity b)),inv (natCast (K := QStar) (r248Arity d)),
    inv (natCast (K := QStar) (TreeN.succ d))]) r248C_cert_ggam
  rw [h1,h2,h3,add_neg_cancel] at hc
  simp only [mul_zero,add_zero] at hc
  exact hc

-- Ei,G,m,E
private theorem r248C_cert_tre : polyCheck
    (((PE.var TreeN.zero)*(PE.one+(-((PE.one+(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))))+((PE.var (TreeN.succ TreeN.zero))*((PE.one+(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))
    (((PE.var TreeN.zero)*(PE.one+(-(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))+((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))*(((PE.var (TreeN.succ TreeN.zero))*(PE.one+(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))))+(-((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(PE.var TreeN.zero)))))) = true := by
  decide +kernel

/-- **Trunkierungsenergie** `E(Z_N) = E(Z)·(1 − p^{−N})`. -/
theorem r248C_trunc_energy (b d : TreeN) (h : TreeN.PathLE b d) (N : TreeN) :
    omegaHaarFiniteEnergyPair (r248Trunc b d h N) (r248Trunc b d h N) =
      r248CEnergy b d*(𝟙 + -omegaNoteDecay (TreeN.succ b) N) := by
  induction N with
  | nil =>
    change omegaHaarFiniteEnergyPair (r248ConstPot b d) (r248ConstPot b d) = r248CEnergy b d*(𝟙 + -𝟙)
    rw [r248C_const_energy,add_neg_cancel,mul_zero]
  | cons u N ih =>
    cases u
    change omegaHaarFiniteEnergyPair (r248Trunc b d h (TreeN.succ N)) (r248Trunc b d h (TreeN.succ N)) =
      r248CEnergy b d*(𝟙 + -omegaNoteDecay (TreeN.succ b) (TreeN.succ N))
    rw [r248C_trunc_energy_step,ih,r248C_layer_energy_closed,← omegaNoteDecay_subdivision (TreeN.succ b) N]
    have hG : ((r248CGamma b d)*(𝟙+(natCast (K := QStar) (TreeN.succ b)))) = natCast (TreeN.succ b)*r248CEnergy b d := r248C_gamma_energy b d
    have hc : ((r248CEnergy b d)*(𝟙+-((𝟙+(natCast (K := QStar) (TreeN.succ b)))*(omegaNoteDecay (TreeN.succ b) (TreeN.succ N)))))+(r248CGamma b d)*((𝟙+(natCast (K := QStar) (TreeN.succ b)))*(omegaNoteDecay (TreeN.succ b) (TreeN.succ N))) = ((r248CEnergy b d)*(𝟙+-(omegaNoteDecay (TreeN.succ b) (TreeN.succ N))))+(omegaNoteDecay (TreeN.succ b) (TreeN.succ N))*(((r248CGamma b d)*(𝟙+(natCast (K := QStar) (TreeN.succ b))))+-((natCast (K := QStar) (TreeN.succ b))*(r248CEnergy b d))) := polyCheck_sound (ρ := lookup [r248CEnergy b d,r248CGamma b d,
      natCast (K := QStar) (TreeN.succ b),omegaNoteDecay (TreeN.succ b) (TreeN.succ N)]) r248C_cert_tre
    rw [hG,add_neg_cancel,mul_zero,add_zero] at hc
    exact hc

-- iP,m,X,ie
private theorem r248C_cert_ereg : polyCheck
    (((PE.var TreeN.zero)*(PE.var TreeN.zero))*((PE.var (TreeN.succ TreeN.zero))*((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))
    ((PE.var TreeN.zero)*(((PE.var (TreeN.succ TreeN.zero))*(PE.var TreeN.zero))*((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))) = true := by
  decide +kernel

-- m,e
theorem r248C_cert_qmp2 : polyCheck
    ((PE.one+(PE.var (TreeN.succ TreeN.zero)))+(-(PE.one+(PE.var TreeN.zero))))
    ((PE.var (TreeN.succ TreeN.zero))+(-(PE.var TreeN.zero))) = true := by
  decide +kernel

/-- `0 ≤ E(Z) ≤ 1`. -/
theorem r248C_energy_bounds (b d : TreeN) (h : TreeN.PathLE b d) :
    (𝟘 : QStar) ≤ r248CEnergy b d ∧ r248CEnergy b d ≤ 𝟙 := by
  have hP : (𝟘 : QStar) < natCast (r248Arity b) := natCast_pos (TreeN.zero_lt_succ _)
  have he : (𝟘 : QStar) < natCast (TreeN.succ d) := natCast_pos (TreeN.zero_lt_succ _)
  have hiP0 := le_of_lt (inv_pos hP)
  have hie0 := le_of_lt (inv_pos he)
  have hm0 : (𝟘 : QStar) ≤ natCast (TreeN.succ b) := TOField.natCast_nonneg _
  have hQP := (r248C_core b d h).2
  have hreg : r248CEnergy b d = inv (natCast (r248Arity b))*((natCast (TreeN.succ b)*inv (natCast (r248Arity b)))*
      ((natCast (r248Arity d)+-natCast (r248Arity b))*inv (natCast (TreeN.succ d)))) :=
    polyCheck_sound (ρ := lookup [inv (natCast (K := QStar) (r248Arity b)),natCast (K := QStar) (TreeN.succ b),
      natCast (K := QStar) (r248Arity d)+-natCast (r248Arity b),inv (natCast (K := QStar) (TreeN.succ d))]) r248C_cert_ereg
  rw [hreg]
  have hiP1 : inv (natCast (K := QStar) (r248Arity b)) ≤ 𝟙 := by
    have h' := TOField.inv_le_inv (zero_lt_one (K := QStar)) (r248C_one_le_q b)
    rw [inv_one] at h'
    exact h'
  have hmP : natCast (K := QStar) (TreeN.succ b)*inv (natCast (r248Arity b)) ≤ 𝟙 := by
    have hle : natCast (K := QStar) (TreeN.succ b) ≤ natCast (r248Arity b) := by
      change natCast (K := QStar) (TreeN.succ b) ≤ 𝟙+natCast (TreeN.succ b)
      have h' := TOField.le_add_of_nonneg_right (x := natCast (K := QStar) (TreeN.succ b)) (TOField.zero_le_one (K := QStar))
      rw [add_comm] at h'
      exact h'
    have h' := TOField.mul_le_mul_of_nonneg_right hiP0 hle
    rw [mul_inv_cancel' (LocalStar.ne_zero_of_pos hP)] at h'
    exact h'
  have hqe : (natCast (r248Arity d)+-natCast (r248Arity b))*inv (natCast (K := QStar) (TreeN.succ d)) ≤ 𝟙 := by
    have hle : natCast (K := QStar) (r248Arity d)+-natCast (r248Arity b) ≤ natCast (TreeN.succ d) := by
      rw [show natCast (K := QStar) (r248Arity d)+-natCast (r248Arity b) =
          natCast (TreeN.succ d)+-natCast (TreeN.succ b) from
        polyCheck_sound (ρ := lookup [natCast (K := QStar) (TreeN.succ b),natCast (K := QStar) (TreeN.succ d)]) r248C_cert_qmp2]
      have h' := TOField.add_le_add_left (natCast (K := QStar) (TreeN.succ d)) (TOField.neg_le_neg hm0)
      rw [neg_zero,add_zero] at h'
      exact h'
    have h' := TOField.mul_le_mul_of_nonneg_right hie0 hle
    rw [mul_inv_cancel' (LocalStar.ne_zero_of_pos he)] at h'
    exact h'
  have hmP0 := TOField.mul_nonneg hm0 hiP0
  have hqe0 := TOField.mul_nonneg hQP hie0
  refine ⟨TOField.mul_nonneg hiP0 (TOField.mul_nonneg hmP0 hqe0),?_⟩
  have h2 := TOField.mul_le_mul hmP0 hmP hqe0 hqe
  rw [one_mul] at h2
  have h3 := TOField.mul_le_mul hiP0 hiP1 (TOField.mul_nonneg hmP0 hqe0) h2
  rw [one_mul] at h3
  exact h3

-- Ei,x
private theorem r248C_cert_enx : polyCheck
    ((PE.var TreeN.zero)*(PE.one+(-(PE.var (TreeN.succ TreeN.zero)))))
    ((PE.var TreeN.zero)+(-((PE.var TreeN.zero)*(PE.var (TreeN.succ TreeN.zero))))) = true := by
  decide +kernel

theorem r248C_trunc_energy_converges (b d : TreeN) (h : TreeN.PathLE b d) :
    TreeR.ConvergesTo (fun n => TreeR.ofQ (omegaHaarFiniteEnergyPair (r248Trunc b d h n) (r248Trunc b d h n)))
      (TreeR.ofQ (r248CEnergy b d)) := by
  obtain ⟨hE0,hE1⟩ := r248C_energy_bounds b d h
  intro k
  refine ⟨k,fun n hn => ?_⟩
  dsimp only
  rw [r248C_trunc_energy]
  have hd0 := omegaNoteDecay_nonneg (TreeN.succ b) n
  have hy0 : (𝟘 : QStar) ≤ r248CEnergy b d*omegaNoteDecay (TreeN.succ b) n := TOField.mul_nonneg hE0 hd0
  have hyk : r248CEnergy b d*omegaNoteDecay (TreeN.succ b) n ≤ eps (K := QStar) k := by
    have h1 := TOField.mul_le_mul_of_nonneg_right hd0 hE1
    rw [one_mul] at h1
    exact TOField.le_trans h1 (TOField.le_trans (omegaNoteBranching_decay_le_eps b n) (eps_le_eps hn))
  have hx : r248CEnergy b d*(𝟙 + -omegaNoteDecay (TreeN.succ b) n) =
      r248CEnergy b d + -(r248CEnergy b d*omegaNoteDecay (TreeN.succ b) n) :=
    polyCheck_sound (ρ := lookup [r248CEnergy b d,omegaNoteDecay (TreeN.succ b) n]) r248C_cert_enx
  rw [hx]
  constructor
  · rw [← TreeR.ofQ_add]
    apply TreeR.ofQ_le_ofQ
    apply TOField.add_le_add_left
    exact TOField.le_trans (by have h' := TOField.neg_le_neg hy0; rw [neg_zero] at h'; exact h') (eps_nonneg _)
  · rw [← TreeR.ofQ_add]
    apply TreeR.ofQ_le_ofQ
    rw [add_assoc,add_comm (-(r248CEnergy b d*omegaNoteDecay (TreeN.succ b) n)) (eps k)]
    exact TOField.le_add_of_nonneg_right (TOField.sub_nonneg_of_le hyk)

/-- **Stufenenergie** über die tatsächliche Stufe: `E(r248Stage) = (p−1)(q−p)/(p²(q−1))`. -/
theorem r248C_stage_energy (root : OmegaNode TreeN.zero) (b d : TreeN) (h : TreeN.PathLE b d)
    (ht : R248FormTail b d h) :
    omegaHaarStageEnergy d (r248Stage root b d h ht) = TreeR.ofQ (r248CEnergy b d) := by
  have hconv := omegaHaarFormEnergyValue_stage_converges (natCast_pos (TreeN.zero_lt_succ (TreeN.succ d)))
    (le_of_lt (omegaHaarBranching_sub_one_pos d)) (r248MC b d h ht)
  exact TreeR.limit_unique hconv (r248C_trunc_energy_converges b d h)

/-- Profilenergie im gepinnten Träger (unabhängig vom Pinning `o`). -/
theorem r248C_profile_energy (o root : OmegaNode TreeN.zero) (b d : TreeN) (h : TreeN.PathLE b d) :
    omegaHaarCompletion_energy o (r248Profile o root b d h (r248C_formTail b d h)) = TreeR.ofQ (r248CEnergy b d) := by
  unfold r248Profile
  rw [omegaHaarCompletion_energy_includeUnion]
  change omegaHaarStageEnergy d (r248Stage root b d h (r248C_formTail b d h)) = _
  exact r248C_stage_energy root b d h _

/-- Für `p = q` verschwindet die Profilenergie. -/
theorem r248C_energy_diag (b : TreeN) : r248CEnergy b b = 𝟘 := by
  unfold r248CEnergy
  rw [add_neg_cancel,zero_mul,mul_zero,mul_zero]

/-! ## Konsistenz mit dem binären Fall (p = 2, R241C/R242C/R244) -/

/-- `D` für `p = 2` ist die R228/R242-Konstante `1/(2(q−1))`. -/
theorem r248C_const_binary (b : TreeN) : r248Constant TreeN.zero (TreeN.succ b) = r228QConstant b := by
  unfold r248Constant r228QConstant
  have h2 : ((𝟙 : QStar)+𝟙) ≠ 𝟘 := LocalStar.ne_zero_of_pos r241C_two_pos
  have he : (natCast (TreeN.succ (TreeN.succ b)) : QStar) ≠ 𝟘 := TField.natCast_succ_ne_zero (K := QStar) (TreeN.succ b)
  rw [TOField.inv_mul_distrib h2 he]
  show ((𝟙+𝟘)*inv (𝟙+(𝟙+𝟘)))*inv (natCast (TreeN.succ (TreeN.succ b))) = inv (𝟙+𝟙)*inv (natCast (TreeN.succ (TreeN.succ b)))
  rw [add_zero,one_mul]

-- x,h,ie,i2e
private theorem r248C_cert_ebin : polyCheck
    (((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ TreeN.zero)))*((PE.one+PE.zero)*(((PE.one+(PE.one+(PE.var TreeN.zero)))+(-(PE.one+(PE.one+PE.zero))))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))))
    (((PE.var (TreeN.succ TreeN.zero))*((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var TreeN.zero)))+(((PE.var (TreeN.succ TreeN.zero))*(PE.var TreeN.zero))*((-((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.one+(-(((PE.var (TreeN.succ TreeN.zero))*(PE.one+(PE.one+PE.zero)))*((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(PE.one+(PE.var TreeN.zero))))))))+(-(((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*(((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))*((PE.one+PE.one)*(PE.one+(PE.var TreeN.zero))))+(-PE.one))))))) = true := by
  decide +kernel

/-- **Binäre Konsistenz der Profilenergie:** für `p = 2` ist `E(Z) = (q−2)/(4(q−1)) = λ_q` (R244-Familienmode). -/
theorem r248C_energy_binary (b : TreeN) : r248CEnergy TreeN.zero (TreeN.succ b) = r244Lambda b := by
  have he : (natCast (TreeN.succ (TreeN.succ b)) : QStar) ≠ 𝟘 := TField.natCast_succ_ne_zero (K := QStar) (TreeN.succ b)
  have h2e : ((𝟙+𝟙)*natCast (K := QStar) (TreeN.succ (TreeN.succ b))) ≠ 𝟘 := by
    intro h0
    have hpos : (𝟘 : QStar) < (𝟙+𝟙)*natCast (TreeN.succ (TreeN.succ b)) :=
      TOField.mul_pos r241C_two_pos (natCast_pos (TreeN.zero_lt_succ _))
    exact LocalStar.ne_zero_of_pos hpos h0
  have hA : ((r242HalfQ)*(𝟙+(𝟙+𝟘))) = 𝟙 := by
    rw [mul_comm]
    exact natCast_twoPow_mul_eps TreeN.one
  have hB : ((inv (natCast (K := QStar) (TreeN.succ (TreeN.succ b))))*(𝟙+(natCast (K := QStar) (TreeN.succ b)))) = 𝟙 := inv_mul_cancel' he
  have hC : ((inv ((𝟙+𝟙)*natCast (K := QStar) (TreeN.succ (TreeN.succ b))))*((𝟙+𝟙)*(𝟙+(natCast (K := QStar) (TreeN.succ b))))) = 𝟙 := inv_mul_cancel' h2e
  have hc : ((r242HalfQ)*(r242HalfQ))*((𝟙+𝟘)*(((𝟙+(𝟙+(natCast (K := QStar) (TreeN.succ b))))+-(𝟙+(𝟙+𝟘)))*(inv (natCast (K := QStar) (TreeN.succ (TreeN.succ b)))))) = ((r242HalfQ)*((inv ((𝟙+𝟙)*natCast (K := QStar) (TreeN.succ (TreeN.succ b))))*(natCast (K := QStar) (TreeN.succ b))))+(((r242HalfQ)*(natCast (K := QStar) (TreeN.succ b)))*((-((inv ((𝟙+𝟙)*natCast (K := QStar) (TreeN.succ (TreeN.succ b))))*(𝟙+-(((r242HalfQ)*(𝟙+(𝟙+𝟘)))*((inv (natCast (K := QStar) (TreeN.succ (TreeN.succ b))))*(𝟙+(natCast (K := QStar) (TreeN.succ b))))))))+(-(((r242HalfQ)*(inv (natCast (K := QStar) (TreeN.succ (TreeN.succ b)))))*(((inv ((𝟙+𝟙)*natCast (K := QStar) (TreeN.succ (TreeN.succ b))))*((𝟙+𝟙)*(𝟙+(natCast (K := QStar) (TreeN.succ b)))))+-𝟙))))) := polyCheck_sound (ρ := lookup [natCast (K := QStar) (TreeN.succ b),r242HalfQ,
    inv (natCast (K := QStar) (TreeN.succ (TreeN.succ b))),inv ((𝟙+𝟙)*natCast (K := QStar) (TreeN.succ (TreeN.succ b)))]) r248C_cert_ebin
  have hz : (((r242HalfQ)*(natCast (K := QStar) (TreeN.succ b)))*((-((inv ((𝟙+𝟙)*natCast (K := QStar) (TreeN.succ (TreeN.succ b))))*(𝟙+-(((r242HalfQ)*(𝟙+(𝟙+𝟘)))*((inv (natCast (K := QStar) (TreeN.succ (TreeN.succ b))))*(𝟙+(natCast (K := QStar) (TreeN.succ b))))))))+(-(((r242HalfQ)*(inv (natCast (K := QStar) (TreeN.succ (TreeN.succ b)))))*(((inv ((𝟙+𝟙)*natCast (K := QStar) (TreeN.succ (TreeN.succ b))))*((𝟙+𝟙)*(𝟙+(natCast (K := QStar) (TreeN.succ b)))))+-𝟙))))) = 𝟘 := by
    rw [hA,hB,hC,mul_one,add_neg_cancel,mul_zero,mul_zero,neg_zero,zero_add,mul_zero]
  rw [hz] at hc
  exact hc.trans (add_zero _)

/-! ## Unbedingte Projektionssätze -/

theorem r248C_project_common (o root : OmegaNode TreeN.zero) (b d : TreeN) (h : TreeN.PathLE b d)
    (X : R174Vector o) (c : QStar)
    (hX : ∀ w : R248Word d, r241SectorInput o ⟨root,d⟩ X (omegaSelectedWordNode TreeN.zero root w) =
      TreeR.ofQ (c*r248Input b (ArityEmbedding.wordOmega w))) :
    omegaHaarCompletion_reminimize o ⟨root,d⟩ X =
      omegaHaarCompletion_scale o (TreeR.ofQ c) (r248Profile o root b d h (r248C_formTail b d h)) :=
  r248_project_common o root b d h (r248C_formTail b d h) (r248C_liftFormula root b d h) X c
    (r248C_const_bounds b d).1 (r248C_const_bounds b d).2 hX

theorem r248C_project_ancestor (o t : OmegaNode TreeN.zero) (b d : TreeN) (h : TreeN.PathLE b d)
    (A : TreeN → QStar) (hA : FinSum.sumC (r248Arity b) (fun c => A c.idx) = 𝟘)
    (c : Child (r248Arity b)) (s : R248Word b) :
    omegaHaarCompletion_reminimize o ⟨omegaSelectedWordNode TreeN.zero t (appL s [c]),d⟩ (r248Ancestor o t b A) =
      omegaHaarCompletion_scale o (TreeR.ofQ (r248Coeff b A c s*natCast (r248Arity b)))
        (r248Profile o (omegaSelectedWordNode TreeN.zero t (appL s [c])) b d h (r248C_formTail b d h)) :=
  r248_project_ancestor_of_lift o t b d h (r248C_formTail b d h) A hA c s (r248C_liftFormula _ b d h)
    (r248C_const_bounds b d).1 (r248C_const_bounds b d).2

end LocalStar.Rootless

