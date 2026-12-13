import RESEARCH_R229_P55_SPECTRAL_CLASSIFICATION.R229_MiddleRank
import RESEARCH_R240_ROTATION_ORDERS.R240_ConcretePairs
import RESEARCH_R228_P55_CLASSIFICATION.R228_ParametricCorrection
import RESEARCH_R241_Q_STAGE_BRIDGE.R241_StageBridge
import RESEARCH_R241_Q_STAGE_BRIDGE.R241C_QFormTail
import RESEARCH_R242_BINARY_RETURN.R242_AncestorInput
import RESEARCH_R242_BINARY_RETURN.R242_QLiftBridge
import RESEARCH_R242_BINARY_RETURN.R242_ReturnProfiles

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar.Rootless

open Energy FTree Ground PolyId

/-! # R242C – q-Liftformel für die tatsächliche vervollständigte Stufe (Übertrag von R95C/R96D)

Für `q = b+3` und die Stufe `r228QStage root b ht` (beliebiger Formschwanz `ht`) gilt:
* auf jedem ausgewählten Wort `w`: `H(w) = ½(1 − 2^{−m}) + C·q^{−|w|}` mit `m = r242Scan (wordOmega w)`,
  `C = r228QConstant b = 1/(2(q−1))`;
* außerhalb des Kegels: `H = C`.
Der Beweis überträgt die endliche Blocksumme (R95C T4/T5) und den Grenzübergang (R95C T6). -/

/-! ## Konstanten -/

private theorem r242C_m_pos (b : TreeN) : (𝟘 : QStar) < (𝟙+𝟙)*natCast (TreeN.succ (TreeN.succ b)) := by
  let m : QStar := natCast (TreeN.succ (TreeN.succ b))
  have hm : (𝟙 : QStar) ≤ m := by
    change (𝟙 : QStar) ≤ 𝟙+natCast (TreeN.succ b)
    exact TOField.le_add_of_nonneg_right (natCast_nonneg _)
  have hmn : (𝟘 : QStar) ≤ m := TOField.le_trans (TOField.le_of_lt TOField.zero_lt_one) hm
  have h : (𝟙 : QStar) ≤ (𝟙+𝟙)*m := by
    simp only [right_distrib,one_mul]
    exact TOField.le_trans hm (TOField.le_add_of_nonneg_right hmn)
  exact TOField.lt_of_lt_of_le TOField.zero_lt_one h

private theorem r242C_m_ne (b : TreeN) : (𝟙+𝟙)*natCast (K := QStar) (TreeN.succ (TreeN.succ b)) ≠ 𝟘 :=
  fun h0 => TOField.lt_irrefl _ (h0 ▸ r242C_m_pos b)

private theorem r242C_eq_mul_inv {y v c : QStar} (hy : y ≠ 𝟘) (h : y*v = c) : v = c*inv y := by
  rw [← h,mul_comm y v,mul_assoc,mul_inv_cancel' hy,mul_one]

private theorem r242C_cert_four : polyCheck
    ((((PE.one+PE.one)+(PE.one+PE.one))*(PE.var TreeN.zero))*((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))))
    ((((PE.one+PE.one)*(PE.var TreeN.zero))*(PE.var (TreeN.succ TreeN.zero)))*((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))+(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))) = true := by decide +kernel
private theorem r242C_alg_four (m c h : QStar) :
    (((𝟙+𝟙)+(𝟙+𝟙))*m)*(c*h) = (((𝟙+𝟙)*m)*c)*(h+h) :=
  polyCheck_sound (ρ := lookup [m,c,h]) r242C_cert_four

private theorem r242C_cert_two : polyCheck
    (((PE.one+PE.one)*(PE.var TreeN.zero))*(PE.var (TreeN.succ TreeN.zero)))
    ((PE.var (TreeN.succ TreeN.zero))*(PE.var TreeN.zero)+(PE.var (TreeN.succ TreeN.zero))*(PE.var TreeN.zero)) = true := by decide +kernel
private theorem r242C_alg_two (m c : QStar) : ((𝟙+𝟙)*m)*c = c*m+c*m :=
  polyCheck_sound (ρ := lookup [m,c]) r242C_cert_two

private theorem r242C_cert_swap3 : polyCheck
    ((PE.var TreeN.zero)*((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))))
    ((PE.var (TreeN.succ TreeN.zero))*((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(PE.var TreeN.zero))) = true := by decide +kernel
private theorem r242C_alg_swap3 (e c h : QStar) : e*(c*h) = c*(h*e) :=
  polyCheck_sound (ρ := lookup [e,c,h]) r242C_cert_swap3

private theorem r242C_half_twice : r242HalfQ+r242HalfQ = 𝟙 :=
  (eps_succ_add (K := QStar) TreeN.zero).trans eps_zero

/-- `C·(q−1) = ½`. -/
theorem r242C_const_half (b : TreeN) :
    r228QConstant b*natCast (TreeN.succ (TreeN.succ b)) = r242HalfQ := by
  have hc : (𝟙+𝟙)*natCast (K := QStar) (TreeN.succ (TreeN.succ b))*r228QConstant b = 𝟙 :=
    mul_inv_cancel' (r242C_m_ne b)
  rw [r242C_alg_two] at hc
  have h2 : (𝟙+𝟙)*(r228QConstant b*natCast (TreeN.succ (TreeN.succ b))) = 𝟙 := by
    rw [right_distrib,one_mul]; exact hc
  have h2' : (𝟙+𝟙)*r242HalfQ = 𝟙 := by
    rw [right_distrib,one_mul]; exact r242C_half_twice
  have hne : (𝟙+𝟙 : QStar) ≠ 𝟘 := by
    intro h0
    rw [h0,zero_mul] at h2'
    exact TField.zero_ne_one h2'
  rw [r242C_eq_mul_inv hne h2,r242C_eq_mul_inv hne h2']

/-- `s_n = C·2^{−(n+1)}`. -/
theorem r242C_scale (b n : TreeN) :
    r228QScale b n = r228QConstant b*eps (K := QStar) (TreeN.succ n) := by
  let y : QStar := ((𝟙+𝟙)+(𝟙+𝟙))*natCast (TreeN.succ (TreeN.succ b))
  have hy : y*(r228QConstant b*r242HalfQ) = 𝟙 := by
    change (((𝟙+𝟙)+(𝟙+𝟙))*natCast (K := QStar) (TreeN.succ (TreeN.succ b)))*(r228QConstant b*r242HalfQ) = 𝟙
    rw [r242C_alg_four,r242C_half_twice,mul_one]
    exact mul_inv_cancel' (r242C_m_ne b)
  have hyne : y ≠ 𝟘 := by
    intro h0
    rw [h0,zero_mul] at hy
    exact TField.zero_ne_one hy
  have hi : inv y = r228QConstant b*r242HalfQ := by
    rw [r242C_eq_mul_inv hyne hy,one_mul]
  unfold r228QScale
  change eps (K := QStar) n*inv y = _
  rw [hi,show eps (K := QStar) (TreeN.succ n) = r242HalfQ*eps n from eps_add (K := QStar) TreeN.one n]
  exact r242C_alg_swap3 _ _ _

/-! ## Buchstaben und Amplituden -/

theorem r242C_bin_idx (c : Child (TreeN.succ TreeN.one)) : c.idx = TreeN.zero ∨ c.idx = TreeN.one := by
  cases Child.decomp UnitChild.only c with
  | new he => exact Or.inr (by rw [he]; rfl)
  | old y he =>
    cases Child.decomp UnitChild.only y with
    | new hy => exact Or.inl (by rw [he,hy]; rfl)
    | old z _ => exact (TreeN.not_lt_zero _ z.lt).elim

private theorem r242C_first_ne_second (b : TreeN) : r228QFirst b ≠ r228QSecond b := by
  intro h
  have hi := congrArg Child.idx h
  change TreeN.zero = TreeN.one at hi
  cases hi

theorem r242C_amp_val (b n : TreeN) (x : Child (r228Q b)) :
    omegaFiniteSectorAmplitudeExtend (TreeN.succ b) (fun d => r228QAmplitude b n d.idx) x.idx = r228QTable b n x :=
  (congrFun (omegaFiniteSectorAmplitudeTable_extend (TreeN.succ b) (fun d => r228QAmplitude b n d.idx)) x).trans
    (congrFun (omegaFiniteSectorAmplitudeTable_extend (TreeN.succ b) (r228QTable b n)) x)

private theorem r242C_cert_binamp : polyCheck
    ((-((PE.one+PE.one)*(PE.var TreeN.zero)))+((PE.one+(PE.var (TreeN.succ TreeN.zero)))*(PE.var TreeN.zero)))
    (((PE.var (TreeN.succ TreeN.zero))+(-PE.one))*(PE.var TreeN.zero)) = true := by decide +kernel
private theorem r242C_alg_binamp (s m : QStar) : (-((𝟙+𝟙)*s))+((𝟙+m)*s) = (m+(-𝟙))*s :=
  polyCheck_sound (ρ := lookup [s,m]) r242C_cert_binamp

/-- Amplitude der Schicht `n` an einem binären Buchstaben: `(q−2)·s_n`. -/
theorem r242C_amp_bin (b n : TreeN) (c : Child (TreeN.succ TreeN.one)) :
    omegaFiniteSectorAmplitudeExtend (TreeN.succ b) (fun d => r228QAmplitude b n d.idx) c.idx =
      (natCast (TreeN.succ (TreeN.succ b))+(-𝟙))*(r228QConstant b*eps (K := QStar) (TreeN.succ n)) := by
  rw [← r242C_scale]
  have hv := r242C_amp_val b n (r228QChild b c)
  change omegaFiniteSectorAmplitudeExtend (TreeN.succ b) (fun d => r228QAmplitude b n d.idx) c.idx = _ at hv
  rw [hv]
  unfold r228QTable
  cases r242C_bin_idx c with
  | inl h0 =>
    have h1 : r228QChild b c = r228QFirst b := Child.ext (h0.trans rfl)
    have h2 : r228QChild b c ≠ r228QSecond b := fun e => r242C_first_ne_second b (h1.symm.trans e)
    rw [FinSum.delta_eq _ h1,FinSum.delta_ne _ h2,add_zero]
    exact r242C_alg_binamp _ _
  | inr h0 =>
    have h2 : r228QChild b c = r228QSecond b := Child.ext (h0.trans rfl)
    have h1 : r228QChild b c ≠ r228QFirst b := fun e => r242C_first_ne_second b (e.symm.trans h2)
    rw [FinSum.delta_ne _ h1,FinSum.delta_eq _ h2,add_zero]
    exact r242C_alg_binamp _ _

/-- Amplitude der Schicht `n` an einem nicht-binären Buchstaben: `−2·s_n`. -/
theorem r242C_amp_exit (b n : TreeN) (x : Child (r228Q b)) (hx : ¬ TreeN.PathLT x.idx (TreeN.succ TreeN.one)) :
    omegaFiniteSectorAmplitudeExtend (TreeN.succ b) (fun d => r228QAmplitude b n d.idx) x.idx =
      -((𝟙+𝟙)*(r228QConstant b*eps (K := QStar) (TreeN.succ n))) := by
  rw [← r242C_scale,r242C_amp_val]
  unfold r228QTable
  have h1 : x ≠ r228QFirst b := fun e => hx (by rw [e]; exact TreeN.zero_lt_succ _)
  have h2 : x ≠ r228QSecond b := fun e => hx (by rw [e]; exact TreeN.lt_succ_self TreeN.one)
  rw [FinSum.delta_ne _ h1,FinSum.delta_ne _ h2,add_zero,add_zero]

/-! ## Binäre Wörter im q-Baum -/

theorem r242C_wordOmega_bin (b : TreeN) (u : Word (Child (TreeN.succ TreeN.one))) :
    ArityEmbedding.wordOmega (r228QWord b u) = ArityEmbedding.wordOmega u := by
  induction u with
  | nil => rfl
  | cons c u ih => exact congrArg (List.cons c.idx) ih

theorem r242C_word_split (b : TreeN) (w : Word (Child (r228Q b))) :
    (∃ u : Word (Child (TreeN.succ TreeN.one)), w = r228QWord b u) ∨
    (∃ t : Word (Child (r228Q b)), ∃ x : Child (r228Q b), ∃ u : Word (Child (TreeN.succ TreeN.one)),
      ¬ TreeN.PathLT x.idx (TreeN.succ TreeN.one) ∧ w = appL t (x :: r228QWord b u)) := by
  induction w with
  | nil => exact Or.inl ⟨[],rfl⟩
  | cons c w ih =>
    cases ih with
    | inl h =>
      obtain ⟨u,hu⟩ := h
      cases TreeN.decLT c.idx (TreeN.succ TreeN.one) with
      | isTrue hc =>
        refine Or.inl ⟨⟨c.idx,hc⟩ :: u,?_⟩
        rw [hu]
        exact congrArg (fun z => z :: r228QWord b u) (Child.ext (x := c) (y := r228QChild b ⟨c.idx,hc⟩) rfl)
      | isFalse hc =>
        exact Or.inr ⟨[],c,u,hc,by rw [hu]; rfl⟩
    | inr h =>
      obtain ⟨t,x,u,hx,hu⟩ := h
      exact Or.inr ⟨c::t,x,u,hx,by rw [hu]; rfl⟩

theorem r242C_scan_exit(b : TreeN) (x : Child (r228Q b)) (hx : ¬ TreeN.PathLT x.idx (TreeN.succ TreeN.one)) :
    ∀ (s y : Word (Child (r228Q b))),
      omegaSectorScan (TreeN.succ TreeN.one) (ArityEmbedding.wordOmega (appL s (x :: y))) =
        (false,(omegaSectorScan (TreeN.succ TreeN.one) (ArityEmbedding.wordOmega y)).2) := by
  intro s
  induction s with
  | nil =>
    intro y
    exact omegaSectorScan_exit (TreeN.succ TreeN.one) x.idx _ hx
  | cons d s ih =>
    intro y
    change omegaSectorScan (TreeN.succ TreeN.one) (d.idx :: ArityEmbedding.wordOmega (appL s (x :: y))) = _
    rw [omegaSectorScan_frozen _ _ _ (by rw [ih y]),ih y]

theorem r242C_scan_bin (b : TreeN) (u : Word (Child (TreeN.succ TreeN.one))) :
    r242Scan (ArityEmbedding.wordOmega (r228QWord b u)) = Word.depth u := by
  unfold r242Scan
  rw [r242C_wordOmega_bin,omegaSectorScan_selected]

theorem r242C_scan_exitWord (b : TreeN) (x : Child (r228Q b)) (hx : ¬ TreeN.PathLT x.idx (TreeN.succ TreeN.one))
    (t : Word (Child (r228Q b))) (u : Word (Child (TreeN.succ TreeN.one))) :
    r242Scan (ArityEmbedding.wordOmega (appL t (x :: r228QWord b u))) = Word.depth u := by
  unfold r242Scan
  rw [r242C_scan_exit b x hx,r242C_wordOmega_bin,omegaSectorScan_selected]

theorem r242C_bin_no_exit (b : TreeN) (x : Child (r228Q b)) (hx : ¬ TreeN.PathLT x.idx (TreeN.succ TreeN.one)) :
    ∀ (u' : Word (Child (TreeN.succ TreeN.one))) (s y : Word (Child (r228Q b))),
      r228QWord b u' ≠ appL s (x :: y) := by
  intro u'
  induction u' with
  | nil =>
    intro s y he
    cases s with
    | nil => cases he
    | cons d s => cases he
  | cons c u' ih =>
    intro s y he
    cases s with
    | nil =>
      have hc := congrArg Child.idx (List.cons.inj he).1
      change c.idx = x.idx at hc
      exact hx (hc ▸ c.lt)
    | cons d s => exact ih s y (List.cons.inj he).2

/-! ## Endliche Lifts (Übertrag R95C T5/Schichtschritt) -/

theorem r242C_blockLift (b : TreeN) (root : OmegaNode TreeN.zero) (u : Word (Child (r228Q b)))
    (A : TreeN → QStar) (hA : FinSum.sumC (r228Q b) (fun c => A c.idx) = 𝟘) :
    omegaHaarFiniteLift (TreeN.succ b) root
        (omegaCylinderCodePot (natCast_pos (TreeN.zero_lt_succ _)) (omegaHaarBlockCode u A)) =
      fun v => omegaShiftedHaarMode (TreeN.succ (TreeN.succ b)) (omegaSelectedWordNode TreeN.zero root u)
        (omegaFiniteSectorAmplitudeExtend (TreeN.succ b) (fun c => A c.idx)) v := by
  funext v
  let hq : (𝟘 : QStar) < natCast (r228Q b) := natCast_pos (TreeN.zero_lt_succ _)
  let p := omegaCylinderCodePot hq (omegaHaarBlockCode u A)
  have hval := omegaHaarBlockCodePot_values hq u A hA
  have hamp : ∀ u', omegaHaarCodeAmplitude (TreeN.succ b) p u' =
      if u' = u then omegaFiniteSectorAmplitudeExtend (TreeN.succ b) (fun c => A c.idx) else fun _ => 𝟘 := by
    intro u'
    unfold omegaHaarCodeAmplitude
    by_cases hu : u' = u
    · rw [ite_eq_left hu]
      apply congrArg (omegaFiniteSectorAmplitudeExtend (TreeN.succ b))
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
  change omegaHaarCoefficientPotential (TreeN.succ b) root p v + p.fn [] = _
  rw [show p.fn [] = 𝟘 from hval [],add_zero,
    omegaHaarCoefficientPotential_on (TreeN.succ b) root v p N (TreeN.le_maxN_left _ _)]
  let f := fun _ : Word (Child (r228Q b)) =>
    omegaShiftedHaarMode (TreeN.succ (TreeN.succ b)) (omegaSelectedWordNode TreeN.zero root u)
      (omegaFiniteSectorAmplitudeExtend (TreeN.succ b) (fun c => A c.idx)) v
  have he : sumL (Tfull (r228Q b) N).verts (fun u' => omegaShiftedHaarMode (TreeN.succ (TreeN.succ b))
      (omegaSelectedWordNode TreeN.zero root u') (omegaHaarCodeAmplitude (TreeN.succ b) p u') v) =
      sumL (Tfull (r228Q b) N).verts (fun u' => pt u u' * f u') := by
    apply sumL_congr
    intro u' _
    rw [hamp u']
    by_cases hu : u' = u
    · subst u'
      rw [ite_eq_left rfl,pt_self,one_mul]
    · rw [ite_eq_right hu,omegaShiftedHaarMode_zeroAmplitude,pt_ne hu,zero_mul]
  rw [he]
  exact sumL_pt_mem (Tfull (r228Q b) N).nodup ((Tfull_mem N u).mpr (TreeN.le_maxN_right _ _)) f

theorem r242C_zeroLift (b : TreeN) (root : OmegaNode TreeN.zero) :
    omegaHaarFiniteLift (TreeN.succ b) root (FinPot.zero : FinPot (r228Q b)) = fun _ => 𝟘 := by
  funext v
  change omegaHaarCoefficientPotential (TreeN.succ b) root FinPot.zero v + 𝟘 = 𝟘
  rw [add_zero]
  apply sumL_eq_zero
  intro u _
  have h0 : omegaHaarCodeAmplitude (TreeN.succ b) (FinPot.zero : FinPot (r228Q b)) u = fun _ => 𝟘 := by
    funext k
    unfold omegaHaarCodeAmplitude omegaFiniteSectorAmplitudeExtend
    split <;> rfl
  rw [h0]
  exact omegaShiftedHaarMode_zeroAmplitude _ _ _

theorem r242C_blockPotSumLift (b : TreeN) (root : OmegaNode TreeN.zero)
    (A : Word (Child (r228Q b)) → TreeN → QStar) (L : List (Word (Child (r228Q b))))
    (hA : ∀ u, FinSum.sumC (r228Q b) (fun c => A u c.idx) = 𝟘) (v : OmegaNode TreeN.zero) :
    omegaHaarFiniteLift (TreeN.succ b) root (omegaHaarBlockPotSum (natCast_pos (TreeN.zero_lt_succ _)) A L) v =
      sumL L (fun u => omegaShiftedHaarMode (TreeN.succ (TreeN.succ b)) (omegaSelectedWordNode TreeN.zero root u)
        (omegaFiniteSectorAmplitudeExtend (TreeN.succ b) (fun c => A u c.idx)) v) := by
  induction L with
  | nil => exact congrFun (r242C_zeroLift b root) v
  | cons u L ih =>
    change omegaHaarFiniteLift (TreeN.succ b) root
      ((omegaCylinderCodePot (natCast_pos (TreeN.zero_lt_succ _)) (omegaHaarBlockCode u (A u))).add
        (omegaHaarBlockPotSum (natCast_pos (TreeN.zero_lt_succ _)) A L)) v = _
    rw [omegaHaarFiniteLift_add]
    dsimp only
    rw [r242C_blockLift b root u (A u) (hA u),ih]
    rfl

theorem r242C_trunc_nil (b N : TreeN) : (r228QTrunc b N).fn [] = r228QConstant b := by
  induction N with
  | nil => exact omegaHaarConstantCodePot_nil _ _ _
  | cons c N ih =>
    cases c
    change (r228QTrunc b N).fn [] + (r228QLayer b N).fn [] = _
    rw [ih,r228_q_layer_values,
      sumL_eq_zero (f := fun u => omegaHaarBlockValue u (r228QAmplitude b N) []) (fun _ _ => rfl),add_zero]

theorem r242C_lift_exterior (b : TreeN) (root v : OmegaNode TreeN.zero) (p : FinPot (r228Q b))
    (hv : ¬ OmegaInCone TreeN.zero root v) :
    omegaHaarFiniteLift (TreeN.succ b) root p v = p.fn [] := by
  change omegaHaarCoefficientPotential (TreeN.succ b) root p v + p.fn [] = _
  have hs : omegaHaarCoefficientPotential (TreeN.succ b) root p v = 𝟘 := by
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

theorem r242C_trunc_exterior (b : TreeN) (root v : OmegaNode TreeN.zero) (N : TreeN)
    (hv : ¬ OmegaInCone TreeN.zero root v) :
    omegaHaarFiniteLift (TreeN.succ b) root (r228QTrunc b N) v = r228QConstant b :=
  (r242C_lift_exterior b root v _ hv).trans (r242C_trunc_nil b N)

/-- Beitrag der Schicht `N` am Knoten `v`. -/
def r242CLayer (b : TreeN) (root : OmegaNode TreeN.zero) (N : TreeN) (v : OmegaNode TreeN.zero) : QStar :=
  sumL (r228QLayerWords b N)
    (fun u => omegaShiftedHaarMode (TreeN.succ (TreeN.succ b)) (omegaSelectedWordNode TreeN.zero root u)
      (omegaFiniteSectorAmplitudeExtend (TreeN.succ b) (fun c => r228QAmplitude b N c.idx)) v)

theorem r242C_trunc_step_lift (b : TreeN) (root v : OmegaNode TreeN.zero) (N : TreeN) :
    omegaHaarFiniteLift (TreeN.succ b) root (r228QTrunc b (TreeN.succ N)) v =
      omegaHaarFiniteLift (TreeN.succ b) root (r228QTrunc b N) v + r242CLayer b root N v := by
  change omegaHaarFiniteLift (TreeN.succ b) root ((r228QTrunc b N).add (r228QLayer b N)) v = _
  rw [omegaHaarFiniteLift_add]
  dsimp only
  unfold r228QLayer
  rw [r242C_blockPotSumLift b root (fun _ => r228QAmplitude b N) _ (fun _ => r228_q_amplitude_balanced b N) v]
  rfl

/-- **T6-Übertrag.** Stufenpotential = schließlich konstanter Wert der endlichen Lifts. -/
theorem r242C_stagePotential_of_eventually (b : TreeN) (ht : R228QFormTail b) (root v : OmegaNode TreeN.zero)
    (r : QStar) (M : TreeN)
    (h : ∀ n, TreeN.PathLE M n → omegaHaarFiniteLift (TreeN.succ b) root (r228QTrunc b n) v = r) :
    omegaHaarStagePotential root (TreeN.succ b) (r228QStage root b ht) v = TreeR.ofQ r := by
  let hq : (𝟘 : QStar) < natCast (r228Q b) := natCast_pos (TreeN.zero_lt_succ _)
  let hp : (𝟘 : QStar) ≤ natCast (r228Q b) + -𝟙 :=
    le_of_lt (omegaHaarBranching_sub_one_pos (TreeN.succ b))
  have hconv := omegaHaarRealLiftMC_pointwise (TreeN.succ b) root hq hp
    (omegaHaarFormBalanceMC hq hp (r228QMC b ht))
    (fun n => omegaHaarBalancePot_balanced hq ((r228QMC b ht).seq n))
    TreeZ.zeroZ (TreeN.succ TreeN.zero) (TreeN.succ_ne_zero TreeN.zero) v
  have hseq : (fun n => TreeR.ofQ (omegaHaarFiniteLift (TreeN.succ b) root
      ((omegaHaarFormBalanceMC hq hp (r228QMC b ht)).seq n) v)) =
      fun n => TreeR.ofQ (omegaHaarFiniteLift (TreeN.succ b) root (r228QTrunc b n) v) := by
    funext n
    change TreeR.ofQ (omegaHaarFiniteLift (TreeN.succ b) root (omegaHaarBalancePot (r228QTrunc b n)) v) = _
    rw [omegaHaarFiniteLift_congr (TreeN.succ b) root (r228_q_trunc_balance_fixed b n)]
  rw [hseq] at hconv
  exact TreeR.limit_unique hconv (r95C_converges_eventually _ r M h)

theorem r242C_stage_exterior (b : TreeN) (ht : R228QFormTail b) (root v : OmegaNode TreeN.zero)
    (hv : ¬ OmegaInCone TreeN.zero root v) :
    omegaHaarStagePotential root (TreeN.succ b) (r228QStage root b ht) v = TreeR.ofQ (r228QConstant b) :=
  r242C_stagePotential_of_eventually b ht root v _ TreeN.zero (fun n _ => r242C_trunc_exterior b root v n hv)


theorem r242C_constLift (b : TreeN) (root v : OmegaNode TreeN.zero) :
    omegaHaarFiniteLift (TreeN.succ b) root (r228QConstPot b) v = r228QConstant b := by
  change omegaHaarCoefficientPotential (TreeN.succ b) root (r228QConstPot b) v + (r228QConstPot b).fn [] = _
  rw [show (r228QConstPot b).fn [] = r228QConstant b from omegaHaarConstantCodePot_nil _ _ _]
  have hs : omegaHaarCoefficientPotential (TreeN.succ b) root (r228QConstPot b) v = 𝟘 := by
    apply sumL_eq_zero
    intro u _
    have h0 : omegaHaarCodeAmplitude (TreeN.succ b) (r228QConstPot b) u = fun _ => 𝟘 := by
      funext k
      unfold omegaHaarCodeAmplitude omegaFiniteSectorAmplitudeExtend
      split
      · exact omegaHaarConstantCodePot_cons _ _ _ _ _
      · rfl
    rw [h0]
    exact omegaShiftedHaarMode_zeroAmplitude _ _ _
  rw [hs,zero_add]

/-! ## Schichtauswertung (Übertrag R95C T4) -/

theorem r242C_layer_at (b : TreeN) (root : OmegaNode TreeN.zero) (N : TreeN)
    (u0 : Word (Child (TreeN.succ TreeN.one))) (hu0 : Word.depth u0 = N)
    (t : Word (Child (r228Q b))) :
    r242CLayer b root N (omegaSelectedWordNode TreeN.zero root (appL t (r228QWord b u0))) =
      omegaNoteSectorProfile (TreeN.succ (TreeN.succ b)) (Word.depth t)
        (omegaFiniteSectorAmplitudeExtend (TreeN.succ b) (fun c => r228QAmplitude b N c.idx)
          (omegaSectorFirst (ArityEmbedding.wordOmega t))) := by
  let Ã := omegaFiniteSectorAmplitudeExtend (TreeN.succ b) (fun c => r228QAmplitude b N c.idx)
  let F := omegaNoteSectorProfile (TreeN.succ (TreeN.succ b)) (Word.depth t) (Ã (omegaSectorFirst (ArityEmbedding.wordOmega t)))
  unfold r242CLayer r228QLayerWords
  rw [FTree.sumL_mapL]
  have he : sumL (omegaSectorWords (TreeN.succ TreeN.one) N) (fun u' =>
      omegaShiftedHaarMode (TreeN.succ (TreeN.succ b)) (omegaSelectedWordNode TreeN.zero root (r228QWord b u')) Ã
        (omegaSelectedWordNode TreeN.zero root (appL t (r228QWord b u0)))) =
      sumL (omegaSectorWords (TreeN.succ TreeN.one) N) (fun u' => pt u0 u' * F) := by
    apply sumL_congr
    intro u' hu'
    by_cases h : u' = u0
    · subst u'
      rw [pt_self,one_mul,omegaSelectedWordNode_appL,omegaShiftedHaarMode_selected]
    · rw [pt_ne h,zero_mul]
      apply omegaShiftedHaarMode_exterior
      intro hc
      obtain ⟨a,ha⟩ := (omegaSelectedCone_iff_suffix TreeN.zero root (r228QWord b u')
        (appL t (r228QWord b u0))).mp hc
      have hd : Word.depth (r228QWord b u0) = Word.depth (r228QWord b u') := by
        rw [r228_q_word_depth,r228_q_word_depth,hu0,omegaSectorWords_depth _ N u' hu']
      apply h
      apply r228_q_word_injective b
      cases omegaHaarAppL_split t a _ _ ha with
      | inl hx => exact (omegaHaarSuffix_same_depth _ _ hd hx).symm
      | inr hx => exact omegaHaarSuffix_same_depth _ _ hd.symm hx
  rw [he]
  have hm : InL u0 (omegaSectorWords (TreeN.succ TreeN.one) N) := by
    rw [← hu0]
    exact omegaSectorWords_complete _ u0
  exact sumL_pt_mem (omegaSectorWords_nodup _ N) hm (fun _ => F)

theorem r242C_layer_off (b : TreeN) (root : OmegaNode TreeN.zero) (N : TreeN) (w : Word (Child (r228Q b)))
    (h : ∀ u', InL u' (omegaSectorWords (TreeN.succ TreeN.one) N) →
      ¬ ∃ t : Word (Child (r228Q b)), w = appL t (r228QWord b u')) :
    r242CLayer b root N (omegaSelectedWordNode TreeN.zero root w) = 𝟘 := by
  unfold r242CLayer r228QLayerWords
  rw [FTree.sumL_mapL]
  apply sumL_eq_zero
  intro u' hu'
  apply omegaShiftedHaarMode_exterior
  intro hc
  exact h u' hu' ((omegaSelectedCone_iff_suffix TreeN.zero root _ w).mp hc)

theorem r242C_layer_deep (b : TreeN) (root : OmegaNode TreeN.zero) (N : TreeN) (w : Word (Child (r228Q b)))
    (h : TreeN.PathLE (Word.depth w) N) :
    r242CLayer b root N (omegaSelectedWordNode TreeN.zero root w) = 𝟘 := by
  unfold r242CLayer r228QLayerWords
  rw [FTree.sumL_mapL]
  apply sumL_eq_zero
  intro u' hu'
  letI : Decidable (OmegaInCone TreeN.zero (omegaSelectedWordNode TreeN.zero root (r228QWord b u'))
      (omegaSelectedWordNode TreeN.zero root w)) := omegaConeDecidable _ _
  by_cases hc : OmegaInCone TreeN.zero (omegaSelectedWordNode TreeN.zero root (r228QWord b u'))
      (omegaSelectedWordNode TreeN.zero root w)
  · obtain ⟨a,ha⟩ := (omegaSelectedCone_iff_suffix TreeN.zero root _ w).mp hc
    have hdb : Word.depth (r228QWord b u') = N := by
      rw [r228_q_word_depth]; exact omegaSectorWords_depth _ N u' hu'
    have hge : TreeN.PathLE N (Word.depth w) := by
      rw [ha,WordAlg.depth_appL,hdb,TreeN.add_comm]
      exact TreeN.le_add N (Word.depth a)
    have hd : Word.depth w = Word.depth (r228QWord b u') := by
      rw [hdb]; exact TreeN.le_antisymm h hge
    have hweq := omegaHaarSuffix_same_depth w (r228QWord b u') hd ⟨a,ha⟩
    rw [hweq]
    exact omegaShiftedHaarMode_root _ _ _
  · exact omegaShiftedHaarMode_exterior _ _ _ _ hc

theorem r242C_trunc_stable (b : TreeN) (root v : OmegaNode TreeN.zero) (N0 : TreeN)
    (hz : ∀ J, TreeN.PathLE N0 J → r242CLayer b root J v = 𝟘) :
    ∀ N, TreeN.PathLE N0 N →
      omegaHaarFiniteLift (TreeN.succ b) root (r228QTrunc b N) v =
        omegaHaarFiniteLift (TreeN.succ b) root (r228QTrunc b N0) v := by
  intro N
  induction N with
  | nil =>
    intro h
    rw [TreeN.le_antisymm h (TreeN.zero_le N0)]
  | cons c N ih =>
    intro h
    cases c
    rcases TreeN.eq_or_lt_of_le h with e | hlt
    · rw [e]
    · have hN : TreeN.PathLE N0 N := TreeN.le_of_lt_succ hlt
      refine (r242C_trunc_step_lift b root v N).trans ?_
      rw [hz N hN,add_zero,ih hN]

/-! ## Geschlossene Form der endlichen Lifts -/

def r242C_i4 : TreeN := TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))

-- C, m, d
private theorem r242C_cert_base : polyCheck (r95C_v r95C_i0)
    ((r95C_v r95C_i0)+(r95C_v r95C_i0)*((((r95C_v r95C_i1)+(-PE.one))*(PE.one+(-PE.one)))+
      (-((r95C_v r95C_i2)*PE.one))+(r95C_v r95C_i2))) = true := by decide +kernel

-- C, m, E, d1, D
private theorem r242C_cert_step : polyCheck
    (((r95C_v r95C_i0)+(r95C_v r95C_i0)*((((r95C_v r95C_i1)+(-PE.one))*(PE.one+(-((r95C_v r95C_i2)+(r95C_v r95C_i2)))))+
      (-((r95C_v r95C_i3)*((r95C_v r95C_i2)+(r95C_v r95C_i2))))+(r95C_v r242C_i4)))+
      (((r95C_v r95C_i1)+(-PE.one))*((r95C_v r95C_i0)*(r95C_v r95C_i2)))*(PE.one+(-(r95C_v r95C_i3))))
    ((r95C_v r95C_i0)+(r95C_v r95C_i0)*((((r95C_v r95C_i1)+(-PE.one))*(PE.one+(-(r95C_v r95C_i2))))+
      (-(((PE.one+(r95C_v r95C_i1))*(r95C_v r95C_i3))*(r95C_v r95C_i2)))+(r95C_v r242C_i4))) = true := by decide +kernel

/-- Endlicher Lift auf `t ++ bin u0` bei Trunkierung `|u0|`:
`C + C·((q−2)(1 − 2^{−J}) − q^{−|t|}·2^{−J} + q^{−|w|})`. -/
theorem r242C_lift_binarySuffix (b : TreeN) (root : OmegaNode TreeN.zero) :
    ∀ (u0 : Word (Child (TreeN.succ TreeN.one))) (t : Word (Child (r228Q b))),
      omegaHaarFiniteLift (TreeN.succ b) root (r228QTrunc b (Word.depth u0))
          (omegaSelectedWordNode TreeN.zero root (appL t (r228QWord b u0))) =
        r228QConstant b+r228QConstant b*(((natCast (TreeN.succ (TreeN.succ b))+(-𝟙))*(𝟙+(-eps (K := QStar) (Word.depth u0))))+
          (-(omegaNoteDecay (TreeN.succ (TreeN.succ b)) (Word.depth t)*eps (K := QStar) (Word.depth u0)))+
          omegaNoteDecay (TreeN.succ (TreeN.succ b)) (Word.depth (appL t (r228QWord b u0)))) := by
  intro u0
  induction u0 with
  | nil =>
    intro t
    change omegaHaarFiniteLift (TreeN.succ b) root (r228QConstPot b) _ =
      r228QConstant b+r228QConstant b*(((natCast (TreeN.succ (TreeN.succ b))+(-𝟙))*(𝟙+(-eps (K := QStar) TreeN.zero)))+
          (-(omegaNoteDecay (TreeN.succ (TreeN.succ b)) (Word.depth t)*eps (K := QStar) TreeN.zero))+
          omegaNoteDecay (TreeN.succ (TreeN.succ b)) (Word.depth (appL t [])))
    rw [r242C_constLift,eps_zero,appL_nil]
    exact polyCheck_sound (ρ := lookup [r228QConstant b,natCast (TreeN.succ (TreeN.succ b)),
      omegaNoteDecay (TreeN.succ (TreeN.succ b)) (Word.depth t)]) r242C_cert_base
  | cons c u0 ih =>
    intro t
    let ic : Child (r228Q b) := r228QChild b c
    have hw : appL t (r228QWord b (c::u0)) = appL (appL t [ic]) (r228QWord b u0) := by
      rw [appL_assoc]
      rfl
    have hdt : Word.depth (appL t [ic]) = TreeN.succ (Word.depth t) := by
      rw [WordAlg.depth_appL,show Word.depth ([ic] : Word (Child (r228Q b))) = TreeN.one from rfl,
        TreeN.add_comm (Word.depth t) TreeN.one]
      rfl
    have hfirst : omegaSectorFirst (ArityEmbedding.wordOmega (appL t [ic])) = c.idx :=
      (omegaSectorFirst_wordOmega_suffix t [] ic).trans rfl
    have hstep := r242C_trunc_step_lift b root
      (omegaSelectedWordNode TreeN.zero root (appL t (r228QWord b (c::u0)))) (Word.depth u0)
    change omegaHaarFiniteLift (TreeN.succ b) root (r228QTrunc b (TreeN.succ (Word.depth u0))) _ = _
    rw [hstep,hw,ih (appL t [ic]),r242C_layer_at b root (Word.depth u0) u0 rfl (appL t [ic]),hfirst,
      r242C_amp_bin,hdt]
    unfold omegaNoteSectorProfile
    rw [← eps_succ_add (K := QStar) (Word.depth u0),
      ← omegaNoteDecay_subdivision (TreeN.succ (TreeN.succ b)) (Word.depth t)]
    exact polyCheck_sound (ρ := lookup [r228QConstant b,natCast (TreeN.succ (TreeN.succ b)),
      eps (K := QStar) (TreeN.succ (Word.depth u0)),
      omegaNoteDecay (TreeN.succ (TreeN.succ b)) (TreeN.succ (Word.depth t)),
      omegaNoteDecay (TreeN.succ (TreeN.succ b)) (Word.depth (appL (appL t [ic]) (r228QWord b u0)))]) r242C_cert_step

theorem r242C_lift_pureBinary (b : TreeN) (root : OmegaNode TreeN.zero) (u0 : Word (Child (TreeN.succ TreeN.one)))
    (N : TreeN) (hN : TreeN.PathLE (Word.depth u0) N) :
    omegaHaarFiniteLift (TreeN.succ b) root (r228QTrunc b N)
        (omegaSelectedWordNode TreeN.zero root (appL [] (r228QWord b u0))) =
      r228QConstant b+r228QConstant b*(((natCast (TreeN.succ (TreeN.succ b))+(-𝟙))*(𝟙+(-eps (K := QStar) (Word.depth u0))))+
          (-(omegaNoteDecay (TreeN.succ (TreeN.succ b)) (Word.depth ([] : Word (Child (r228Q b))))*eps (K := QStar) (Word.depth u0)))+
          omegaNoteDecay (TreeN.succ (TreeN.succ b)) (Word.depth (appL [] (r228QWord b u0)))) := by
  rw [r242C_trunc_stable b root _ (Word.depth u0)
    (fun J hJ => r242C_layer_deep b root J _ (by rw [show Word.depth (appL [] (r228QWord b u0)) = Word.depth u0 from r228_q_word_depth b u0]; exact hJ)) N hN]
  exact r242C_lift_binarySuffix b root u0 []

-- C, m, E, d1, D
private theorem r242C_cert_exit : polyCheck
    (((r95C_v r95C_i0)+(r95C_v r95C_i0)*((((r95C_v r95C_i1)+(-PE.one))*(PE.one+(-((r95C_v r95C_i2)+(r95C_v r95C_i2)))))+
      (-((r95C_v r95C_i3)*((r95C_v r95C_i2)+(r95C_v r95C_i2))))+(r95C_v r242C_i4)))+
      (-((PE.one+PE.one)*((r95C_v r95C_i0)*(r95C_v r95C_i2))))*(PE.one+(-(r95C_v r95C_i3))))
    (((r95C_v r95C_i0)*(r95C_v r95C_i1))*(PE.one+(-((r95C_v r95C_i2)+(r95C_v r95C_i2))))+
      (r95C_v r95C_i0)*(r95C_v r242C_i4)) = true := by decide +kernel

/-- Austrittswörter `w = t ++ [x] ++ bin u0` mit nicht-binärem `x`: `C(q−1)(1 − 2^{−J}) + C·q^{−|w|}`. -/
theorem r242C_lift_exit (b : TreeN) (root : OmegaNode TreeN.zero) (x : Child (r228Q b))
    (hx : ¬ TreeN.PathLT x.idx (TreeN.succ TreeN.one))
    (u0 : Word (Child (TreeN.succ TreeN.one))) (t : Word (Child (r228Q b)))
    (N : TreeN) (hN : TreeN.PathLE (TreeN.succ (Word.depth u0)) N) :
    omegaHaarFiniteLift (TreeN.succ b) root (r228QTrunc b N)
        (omegaSelectedWordNode TreeN.zero root (appL t (x :: r228QWord b u0))) =
      (r228QConstant b*natCast (TreeN.succ (TreeN.succ b)))*(𝟙+(-eps (K := QStar) (Word.depth u0)))+
        r228QConstant b*omegaNoteDecay (TreeN.succ (TreeN.succ b)) (Word.depth (appL t (x :: r228QWord b u0))) := by
  let w := appL t (x :: r228QWord b u0)
  have hw : w = appL (appL t [x]) (r228QWord b u0) := by
    change appL t (x :: r228QWord b u0) = _
    rw [appL_assoc]
    rfl
  have hz : ∀ J, TreeN.PathLE (TreeN.succ (Word.depth u0)) J →
      r242CLayer b root J (omegaSelectedWordNode TreeN.zero root w) = 𝟘 := by
    intro J hJ
    apply r242C_layer_off
    intro u' hu' ⟨a,ha⟩
    have hdb : Word.depth (r228QWord b u') = J := by
      rw [r228_q_word_depth]; exact omegaSectorWords_depth _ J u' hu'
    change appL t (x :: r228QWord b u0) = appL a (r228QWord b u') at ha
    cases omegaHaarAppL_split t a _ _ ha with
    | inl hx' =>
      obtain ⟨s,hs⟩ := hx'
      have hge : TreeN.PathLE J (TreeN.succ (Word.depth u0)) := by
        have hd := congrArg (fun z : Word (Child (r228Q b)) => Word.depth z) hs
        change TreeN.succ (Word.depth (r228QWord b u0)) = Word.depth (appL s (r228QWord b u')) at hd
        rw [WordAlg.depth_appL,hdb,r228_q_word_depth,TreeN.add_comm] at hd
        rw [hd]
        exact TreeN.le_add J (Word.depth s)
      have hdeq : Word.depth (x :: r228QWord b u0) = Word.depth (r228QWord b u') := by
        rw [hdb]
        change TreeN.succ (Word.depth (r228QWord b u0)) = J
        rw [r228_q_word_depth]
        exact TreeN.le_antisymm hJ hge
      have hs' := omegaHaarSuffix_same_depth _ _ hdeq ⟨s,hs⟩
      exact r242C_bin_no_exit b x hx u' [] (r228QWord b u0) hs'.symm
    | inr hx' =>
      obtain ⟨s,hs⟩ := hx'
      exact r242C_bin_no_exit b x hx u' s (r228QWord b u0) hs
  have hstab := r242C_trunc_stable b root (omegaSelectedWordNode TreeN.zero root w) (TreeN.succ (Word.depth u0)) hz N hN
  change omegaHaarFiniteLift (TreeN.succ b) root (r228QTrunc b N) (omegaSelectedWordNode TreeN.zero root w) = _
  rw [hstab,r242C_trunc_step_lift]
  have hdt : Word.depth (appL t [x]) = TreeN.succ (Word.depth t) := by
    rw [WordAlg.depth_appL,show Word.depth ([x] : Word (Child (r228Q b))) = TreeN.one from rfl,
      TreeN.add_comm (Word.depth t) TreeN.one]
    rfl
  have hfirst : omegaSectorFirst (ArityEmbedding.wordOmega (appL t [x])) = x.idx :=
    (omegaSectorFirst_wordOmega_suffix t [] x).trans rfl
  rw [show Word.depth (appL t (x :: r228QWord b u0)) =
      Word.depth (appL (appL t [x]) (r228QWord b u0)) from congrArg Word.depth hw]
  rw [hw,r242C_lift_binarySuffix b root u0 (appL t [x]),r242C_layer_at b root (Word.depth u0) u0 rfl (appL t [x]),
    hfirst,r242C_amp_exit b _ x hx,hdt]
  unfold omegaNoteSectorProfile
  rw [← eps_succ_add (K := QStar) (Word.depth u0)]
  exact polyCheck_sound (ρ := lookup [r228QConstant b,natCast (TreeN.succ (TreeN.succ b)),
    eps (K := QStar) (TreeN.succ (Word.depth u0)),
    omegaNoteDecay (TreeN.succ (TreeN.succ b)) (TreeN.succ (Word.depth t)),
    omegaNoteDecay (TreeN.succ (TreeN.succ b)) (Word.depth (appL (appL t [x]) (r228QWord b u0)))]) r242C_cert_exit

/-! ## Stufenpotential (T6) und Liftformel -/

-- C, m, e, d
private theorem r242C_cert_pure : polyCheck
    ((r95C_v r95C_i0)+(r95C_v r95C_i0)*((((r95C_v r95C_i1)+(-PE.one))*(PE.one+(-(r95C_v r95C_i2))))+
      (-(PE.one*(r95C_v r95C_i2)))+(r95C_v r95C_i3)))
    (((r95C_v r95C_i0)*(r95C_v r95C_i1))*(PE.one+(-(r95C_v r95C_i2)))+(r95C_v r95C_i0)*(r95C_v r95C_i3)) = true := by decide +kernel

theorem r242C_stage_pureBinary (b : TreeN) (ht : R228QFormTail b) (root : OmegaNode TreeN.zero)
    (u0 : Word (Child (TreeN.succ TreeN.one))) :
    omegaHaarStagePotential root (TreeN.succ b) (r228QStage root b ht)
        (omegaSelectedWordNode TreeN.zero root (r228QWord b u0)) =
      TreeR.ofQ ((r228QConstant b*natCast (TreeN.succ (TreeN.succ b)))*(𝟙+(-eps (K := QStar) (Word.depth u0)))+
        r228QConstant b*omegaNoteDecay (TreeN.succ (TreeN.succ b)) (Word.depth u0)) := by
  apply r242C_stagePotential_of_eventually b ht root _ _ (Word.depth u0)
  intro N hN
  refine (r242C_lift_pureBinary b root u0 N hN).trans ?_
  rw [show omegaNoteDecay (TreeN.succ (TreeN.succ b)) (Word.depth ([] : Word (Child (r228Q b)))) = 𝟙 from rfl,
    show Word.depth (appL [] (r228QWord b u0)) = Word.depth u0 from r228_q_word_depth b u0]
  exact polyCheck_sound (ρ := lookup [r228QConstant b,natCast (TreeN.succ (TreeN.succ b)),
    eps (K := QStar) (Word.depth u0),omegaNoteDecay (TreeN.succ (TreeN.succ b)) (Word.depth u0)]) r242C_cert_pure

theorem r242C_stage_exit (b : TreeN) (ht : R228QFormTail b) (root : OmegaNode TreeN.zero) (x : Child (r228Q b))
    (hx : ¬ TreeN.PathLT x.idx (TreeN.succ TreeN.one))
    (u0 : Word (Child (TreeN.succ TreeN.one))) (t : Word (Child (r228Q b))) :
    omegaHaarStagePotential root (TreeN.succ b) (r228QStage root b ht)
        (omegaSelectedWordNode TreeN.zero root (appL t (x :: r228QWord b u0))) =
      TreeR.ofQ ((r228QConstant b*natCast (TreeN.succ (TreeN.succ b)))*(𝟙+(-eps (K := QStar) (Word.depth u0)))+
        r228QConstant b*omegaNoteDecay (TreeN.succ (TreeN.succ b)) (Word.depth (appL t (x :: r228QWord b u0)))) :=
  r242C_stagePotential_of_eventually b ht root _ _ (TreeN.succ (Word.depth u0)) (r242C_lift_exit b root x hx u0 t)

/-- **R242C.** Liftformel für jede Stufe `r228QStage root b ht` (jeder Formschwanz `ht`). -/
theorem r242C_qLift_of_tail (root : OmegaNode TreeN.zero) (b : TreeN) (ht : R228QFormTail b) :
    (∀ w : Word (Child (r228Q b)),
      omegaHaarStagePotential root (TreeN.succ b) (r228QStage root b ht) (omegaSelectedWordNode TreeN.zero root w) =
        TreeR.ofQ (r242HalfQ*(𝟙 + -eps (K := QStar) (r242Scan (ArityEmbedding.wordOmega w)))+
          r228QConstant b*omegaNoteDecay (TreeN.succ (TreeN.succ b)) (Word.depth w))) ∧
    (∀ v : OmegaNode TreeN.zero, ¬ OmegaInCone TreeN.zero root v →
      omegaHaarStagePotential root (TreeN.succ b) (r228QStage root b ht) v = TreeR.ofQ (r228QConstant b)) := by
  refine ⟨fun w => ?_,fun v hv => r242C_stage_exterior b ht root v hv⟩
  rcases r242C_word_split b w with ⟨u,rfl⟩ | ⟨t,x,u,hx,rfl⟩
  · rw [r242C_stage_pureBinary,r242C_scan_bin,r228_q_word_depth,r242C_const_half]
  · rw [r242C_stage_exit b ht root x hx,r242C_scan_exitWord b x hx,r242C_const_half]


/-! ## Abschluss für die tatsächliche Stufe `r242QStage` -/

/-- **R242C, Hauptsatz.** Die geforderte q-Liftformel gilt für alle `b`. -/
theorem r242C_qLiftFormula (root : OmegaNode TreeN.zero) (b : TreeN) : R242QLiftFormula root b :=
  r242C_qLift_of_tail root b (r241C_q_formTail b)

theorem r242C_q4_liftFormula (root : OmegaNode TreeN.zero) : R242QLiftFormula root TreeN.one :=
  r242C_qLiftFormula root TreeN.one

theorem r242C_q6_liftFormula (root : OmegaNode TreeN.zero) : R242QLiftFormula root r241Q6Parameter :=
  r242C_qLiftFormula root r241Q6Parameter

/-! ## R242-Schnittstellen ohne Lift-Hypothese -/

theorem r242C_q4_projection_pinned (o v : OmegaNode TreeN.zero) :
    (omegaHaarNamedEnergyCompletion_pinned o (omegaHaarCompletion_reminimize o (r240QuaternaryIndex o) (r229Witness o))).potential v =
      omegaHaarStagePotential (r240QuaternaryIndex o).root (TreeN.succ TreeN.one) (r242QStage (r240QuaternaryIndex o).root TreeN.one) v +
        -omegaHaarStagePotential (r240QuaternaryIndex o).root (TreeN.succ TreeN.one) (r242QStage (r240QuaternaryIndex o).root TreeN.one) o :=
  r242_q4_projection_pinned o v (r242C_q4_liftFormula _)

theorem r242C_q6_projection_pinned (o v : OmegaNode TreeN.zero) :
    (omegaHaarNamedEnergyCompletion_pinned o (omegaHaarCompletion_reminimize o (r240SenaryDepthTwoIndex o) (r240DepthTwoWitness o))).potential v =
      TreeR.ofQ r242K6*(omegaHaarStagePotential (r240SenaryDepthTwoIndex o).root (TreeN.succ r241Q6Parameter) (r242QStage (r240SenaryDepthTwoIndex o).root r241Q6Parameter) v +
        -omegaHaarStagePotential (r240SenaryDepthTwoIndex o).root (TreeN.succ r241Q6Parameter) (r242QStage (r240SenaryDepthTwoIndex o).root r241Q6Parameter) o) :=
  r242_q6_projection_pinned o v (r242C_q6_liftFormula _)

theorem r242C_q4_inside_error (o : OmegaNode TreeN.zero) (s : Word (Child (TreeN.succ TreeN.one))) :
    r242Q4Error o (omegaSelectedWordNode TreeN.zero o (appL s [r96D_c0b])) =
      TreeR.ofQ (-(r242HalfQ*(𝟙 + -r240LambdaQ4)*eps (K := QStar) (Word.depth s))+
        r240LambdaQ4*omegaNoteDecay (TreeN.succ (TreeN.succ TreeN.one)) (Word.depth s)) :=
  r242_q4_inside_error o s (r242C_q4_liftFormula _)

theorem r242C_q4_outside_error (o : OmegaNode TreeN.zero) (s : Word (Child (TreeN.succ TreeN.one)))
    (c : Child (TreeN.succ TreeN.one)) (hc : c.idx ≠ TreeN.zero) :
    r242Q4Error o (omegaSelectedWordNode TreeN.zero o (appL s [c])) =
      TreeR.ofQ (-(r240LambdaQ4*eps (K := QStar) (TreeN.succ (Word.depth s)))) :=
  r242_q4_outside_error o s c hc (r242C_q4_liftFormula _)

theorem r242C_q6_inside_error (o : OmegaNode TreeN.zero) (s : Word (Child (TreeN.succ TreeN.one))) :
    r242Q6Error o (omegaSelectedWordNode TreeN.zero o (appL (appL s [r96D_c0b]) [r96D_c0b])) =
      TreeR.ofQ (-(r242C6*(𝟙 + -r242QuarterQ)*eps (K := QStar) (Word.depth s))+
        (r242QuarterQ*r242QuarterQ)*omegaNoteDecay (TreeN.succ (TreeN.succ r241Q6Parameter)) (Word.depth s)) :=
  r242_q6_inside_error o s (r242C_q6_liftFormula _)

theorem r242C_q6_outside_first_error (o : OmegaNode TreeN.zero) (s : Word (Child (TreeN.succ TreeN.one)))
    (c : Child (TreeN.succ TreeN.one)) (hc : c.idx ≠ TreeN.zero) :
    r242Q6Error o (omegaSelectedWordNode TreeN.zero o (appL s [c])) =
      TreeR.ofQ (-(r242QuarterQ*r242QuarterQ*eps (K := QStar) (TreeN.succ (Word.depth s)))) :=
  r242_q6_outside_first_error o s c hc (r242C_q6_liftFormula _)

theorem r242C_q6_outside_second_error (o : OmegaNode TreeN.zero) (s : Word (Child (TreeN.succ TreeN.one)))
    (c : Child (TreeN.succ TreeN.one)) (hc : c.idx ≠ TreeN.zero) :
    r242Q6Error o (omegaSelectedWordNode TreeN.zero o (appL (appL s [c]) [r96D_c0b])) =
      TreeR.ofQ (-(r242QuarterQ*(r242HalfQ*r242HalfQ + -(r242QuarterQ*r242QuarterQ))*eps (K := QStar) (Word.depth s))) :=
  r242_q6_outside_second_error o s c hc (r242C_q6_liftFormula _)

end LocalStar.Rootless
