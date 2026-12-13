import Rootless_Global.G560HaarRootModeStage

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy FTree Ground

def omegaHaarWitnessBinaryIndex (o : OmegaNode TreeN.zero) : OmegaHaarAnchorIndex := ⟨o,TreeN.zero⟩

def omegaHaarWitnessTernaryIndex (o : OmegaNode TreeN.zero) : OmegaHaarAnchorIndex :=
  ⟨omegaStep TreeN.zero o TreeN.zero,TreeN.one⟩

def omegaHaarWitnessBinaryAmplitude : OmegaFiniteSectorAmplitude TreeN.zero :=
  fun c => if c.idx = TreeN.zero then 𝟙 else -𝟙

def omegaHaarWitnessTernaryAmplitude : OmegaFiniteSectorAmplitude TreeN.one :=
  fun c => if c.idx = TreeN.succ TreeN.one then -((𝟙 + 𝟙) + (𝟙 + 𝟙)) else 𝟙 + 𝟙

theorem omegaHaarWitnessBinary_balanced : FinSum.sumC (TreeN.succ TreeN.one) omegaHaarWitnessBinaryAmplitude = 𝟘 := by
  change (𝟘 : QStar) + 𝟙 + -𝟙 = 𝟘
  rw [zero_add,add_neg_cancel]

theorem omegaHaarWitnessTernary_balanced : FinSum.sumC (TreeN.succ (TreeN.succ TreeN.one)) omegaHaarWitnessTernaryAmplitude = 𝟘 := by
  change (𝟘 : QStar) + (𝟙 + 𝟙) + (𝟙 + 𝟙) + -((𝟙 + 𝟙) + (𝟙 + 𝟙)) = 𝟘
  rw [zero_add,add_neg_cancel]

def omegaHaarWitnessBinaryStage (o : OmegaNode TreeN.zero) : OmegaHaarBalancedStage TreeN.zero :=
  omegaHaarRootModeStage (omegaHaarWitnessBinaryIndex o) omegaHaarWitnessBinaryAmplitude 𝟙

def omegaHaarWitnessTernaryStage (o : OmegaNode TreeN.zero) : OmegaHaarBalancedStage TreeN.one :=
  omegaHaarRootModeStage (omegaHaarWitnessTernaryIndex o) omegaHaarWitnessTernaryAmplitude 𝟘

def omegaHaarWitnessBinaryPotential (o : OmegaNode TreeN.zero) : OmegaNode TreeN.zero → TreeR QStar :=
  omegaHaarStagePotential o TreeN.zero (omegaHaarWitnessBinaryStage o)

def omegaHaarWitnessTernaryPotential (o : OmegaNode TreeN.zero) : OmegaNode TreeN.zero → TreeR QStar :=
  omegaHaarStagePotential (omegaStep TreeN.zero o TreeN.zero) TreeN.one (omegaHaarWitnessTernaryStage o)

theorem omegaHaarWitnessBinary_formula (o : OmegaNode TreeN.zero) :
    omegaHaarWitnessBinaryPotential o = fun v => TreeR.ofQ (omegaShiftedHaarMode TreeN.one o
      (omegaFiniteSectorAmplitudeExtend TreeN.zero omegaHaarWitnessBinaryAmplitude) v + 𝟙) :=
  omegaHaarRootModeStage_potential (omegaHaarWitnessBinaryIndex o) omegaHaarWitnessBinaryAmplitude 𝟙 omegaHaarWitnessBinary_balanced

theorem omegaHaarWitnessTernary_formula (o : OmegaNode TreeN.zero) :
    omegaHaarWitnessTernaryPotential o = fun v => TreeR.ofQ (omegaShiftedHaarMode (TreeN.succ TreeN.one)
      (omegaStep TreeN.zero o TreeN.zero) (omegaFiniteSectorAmplitudeExtend TreeN.one omegaHaarWitnessTernaryAmplitude) v) := by
  have h := omegaHaarRootModeStage_potential (omegaHaarWitnessTernaryIndex o) omegaHaarWitnessTernaryAmplitude 𝟘 omegaHaarWitnessTernary_balanced
  funext v
  exact (congrFun h v).trans (congrArg TreeR.ofQ (add_zero _))

theorem omegaHaarWitnessBinary_suffix (o : OmegaNode TreeN.zero) (s : Word (Child (TreeN.succ TreeN.one)))
    (c : Child (TreeN.succ TreeN.one)) :
    omegaHaarWitnessBinaryPotential o (omegaSelectedWordNode TreeN.zero o (appL s [c])) =
      TreeR.ofQ (omegaNoteSectorProfile TreeN.one (TreeN.succ (Word.depth s)) (omegaHaarWitnessBinaryAmplitude c) + 𝟙) := by
  rw [omegaHaarWitnessBinary_formula]
  dsimp only
  rw [omegaShiftedHaarMode_selected,omegaSectorFirst_wordOmega_suffix s [] c]
  rw [WordAlg.depth_appL,show Word.depth ([c] : Word (Child (TreeN.succ TreeN.one))) = TreeN.one from rfl,
    TreeN.add_comm (Word.depth s) TreeN.one]
  change TreeR.ofQ (omegaNoteSectorProfile TreeN.one (TreeN.succ (Word.depth s))
    (omegaFiniteSectorAmplitudeExtend TreeN.zero omegaHaarWitnessBinaryAmplitude c.idx) + 𝟙) = _
  rw [show omegaFiniteSectorAmplitudeExtend TreeN.zero omegaHaarWitnessBinaryAmplitude c.idx = omegaHaarWitnessBinaryAmplitude c from
    congrFun (omegaFiniteSectorAmplitudeTable_extend TreeN.zero omegaHaarWitnessBinaryAmplitude) c]

theorem omegaHaarWitnessTernary_first_map (s : Word (Child (TreeN.succ TreeN.one))) (h : s ≠ []) :
    ∃ c : Child (TreeN.succ TreeN.one), omegaSectorFirst (ArityEmbedding.wordOmega
      (ArityEmbedding.mapWord Child.inclSucc s)) = c.idx := by
  induction s with
  | nil => exact (h rfl).elim
  | cons c s ih =>
    cases s with
    | nil => exact ⟨c,rfl⟩
    | cons d t =>
      obtain ⟨e,he⟩ := ih (fun h => nomatch h)
      exact ⟨e,he⟩

theorem omegaHaarWitnessTernary_onBinary (o : OmegaNode TreeN.zero) (s : Word (Child (TreeN.succ TreeN.one)))
    (h : s ≠ []) :
    omegaHaarWitnessTernaryPotential o (omegaSelectedWordNode TreeN.zero (omegaStep TreeN.zero o TreeN.zero) s) =
      TreeR.ofQ (omegaNoteSectorProfile (TreeN.succ TreeN.one) (Word.depth s) (𝟙 + 𝟙)) := by
  let v := omegaStep TreeN.zero o TreeN.zero
  let i : Child (TreeN.succ TreeN.one) → Child (TreeN.succ (TreeN.succ TreeN.one)) := Child.inclSucc
  have hv := omegaSelectedWordNode_embedding TreeN.zero v _ _ i (fun _ => rfl) s
  change omegaHaarWitnessTernaryPotential o (omegaSelectedWordNode TreeN.zero v s) = _
  rw [← hv,omegaHaarWitnessTernary_formula]
  dsimp only
  rw [omegaShiftedHaarMode_selected,ArityEmbedding.depth_mapWord]
  obtain ⟨c,hc⟩ := omegaHaarWitnessTernary_first_map s h
  change omegaSectorFirst (ArityEmbedding.wordOmega (ArityEmbedding.mapWord i s)) = c.idx at hc
  rw [hc]
  have ha : omegaFiniteSectorAmplitudeExtend TreeN.one omegaHaarWitnessTernaryAmplitude c.idx = 𝟙 + 𝟙 := by
    have he := congrFun (omegaFiniteSectorAmplitudeTable_extend TreeN.one omegaHaarWitnessTernaryAmplitude) (i c)
    change omegaFiniteSectorAmplitudeExtend TreeN.one omegaHaarWitnessTernaryAmplitude c.idx = omegaHaarWitnessTernaryAmplitude (i c) at he
    rw [he]
    unfold omegaHaarWitnessTernaryAmplitude
    apply ite_eq_right
    intro heq
    have hl := c.lt
    change c.idx = TreeN.succ TreeN.one at heq
    rw [heq] at hl
    exact (TreeN.lt_irrefl _ hl)
  rw [ha]

theorem omegaHaarWitnessTernary_exterior (o : OmegaNode TreeN.zero) (s : Word (Child (TreeN.succ TreeN.one)))
    (c : Child (TreeN.succ TreeN.one)) (hc : c.idx ≠ TreeN.zero) :
    omegaHaarWitnessTernaryPotential o (omegaSelectedWordNode TreeN.zero o (appL s [c])) = 𝟘 := by
  let c0 : Child (TreeN.succ TreeN.one) := Child.first (TreeN.zero_lt_succ _)
  have hout : ¬ OmegaInCone TreeN.zero (omegaStep TreeN.zero o TreeN.zero) (omegaSelectedWordNode TreeN.zero o (appL s [c])) := by
    intro h
    change OmegaInCone TreeN.zero (omegaSelectedWordNode TreeN.zero o [c0]) (omegaSelectedWordNode TreeN.zero o (appL s [c])) at h
    obtain ⟨t,ht⟩ := (omegaSelectedCone_iff_suffix TreeN.zero o [c0] (appL s [c])).mp h
    have he : ([c] : Word (Child (TreeN.succ TreeN.one))) = [c0] := by
      cases omegaHaarAppL_split s t [c] [c0] ht with
      | inl h => exact omegaHaarSuffix_same_depth [c] [c0] rfl h
      | inr h => exact (omegaHaarSuffix_same_depth [c0] [c] rfl h).symm
    apply hc
    exact congrArg Child.idx (List.cons.inj he).1
  rw [omegaHaarWitnessTernary_formula]
  dsimp only
  rw [omegaShiftedHaarMode_exterior _ _ _ _ hout,TreeR.ofQ_zero]

theorem omegaHaarWitnessDecay_square (b n k : TreeN) (h : TreeN.PathLE k n) :
    TreeR.ofQ (omegaNoteDecay (TreeN.succ b) n) * TreeR.ofQ (omegaNoteDecay (TreeN.succ b) n) ≤ TreeR.ofQ (eps (K := QStar) k) := by
  let d := omegaNoteDecay (TreeN.succ b) n
  have hd : 𝟘 ≤ d := omegaNoteDecay_nonneg _ _
  have hb : d ≤ eps (K := QStar) k := TOField.le_trans (omegaNoteBranching_decay_le_eps b n) (eps_le_eps h)
  have h1 : d ≤ 𝟙 := by
    have hh := TOField.le_trans hb (eps_le_eps (K := QStar) (TreeN.zero_le k))
    rw [eps_zero] at hh
    exact hh
  rw [← TreeR.ofQ_mul]
  apply TreeR.ofQ_le_ofQ
  have hh := TOField.mul_le_mul hd hb hd h1
  rw [mul_one] at hh
  exact hh

theorem omegaHaarWitnessResidual_pos (x y : QStar) :
    (𝟙+𝟙)*(𝟙 + -y) + -(𝟙*(𝟙 + -x)+𝟙) = x + -(y+y) := by
  rw [LocalStar.two_mul',one_mul,LocalStar.sub_add_sub_comm,add_right_comm (𝟙 : QStar) (-x) 𝟙,CRing.neg_sub' x (𝟙+𝟙)]
  calc
    _ = (x + -(𝟙+𝟙)) + ((𝟙+𝟙) + -(y+y)) := add_comm _ _
    _ = x + ((-(𝟙+𝟙) + (𝟙+𝟙)) + -(y+y)) := by rw [add_assoc,← add_assoc (-(𝟙+𝟙))]
    _ = _ := by rw [neg_add_cancel,zero_add]

theorem omegaHaarWitnessResidual_neg (x : QStar) :
    (𝟘 : QStar) + -((-𝟙)*(𝟙 + -x)+𝟙) = -x := by
  rw [zero_add,neg_mul,one_mul,CRing.neg_sub' x 𝟙,LocalStar.sub_add_cancel']

theorem omegaHaarWitnessResidual_square (x y : TreeR QStar) (k : TreeN)
    (hx : x*x ≤ TreeR.ofQ (eps (K := QStar) (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ k))))))
    (hy : y*y ≤ TreeR.ofQ (eps (K := QStar) (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ k)))))) :
    (x + -(y+y)) * (x + -(y+y)) ≤ TreeR.ofQ (eps (K := QStar) k) := by
  let m := TreeN.succ (TreeN.succ k)
  have hy' := TreeR.le_trans (omegaReal_square_triangle y y) (TreeR.add_le_add
    (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg hy) (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg hy))
  rw [omegaRealFourEps_shift m] at hy'
  have hx' := TreeR.le_trans hx (TreeR.ofQ_le_ofQ (eps_le_eps (K := QStar)
    (TreeN.le_trans (TreeN.le_of_lt (TreeN.lt_succ_self m)) (TreeN.le_of_lt (TreeN.lt_succ_self (TreeN.succ m))))))
  have h := omegaReal_square_triangle x (-(y+y))
  rw [neg_mul_neg] at h
  apply TreeR.le_trans h
  have hh := TreeR.add_le_add (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg hx')
    (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg hy')
  rw [omegaRealFourEps_shift k] at hh
  exact hh

theorem omegaHaarWitnessTernary_binaryNull (o : OmegaNode TreeN.zero) :
    OmegaSelectedRealMeanSquareNull o (TreeN.succ TreeN.one)
      (fun v => omegaHaarWitnessTernaryPotential o v + -omegaHaarWitnessBinaryPotential o v) := by
  intro k
  let l := TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ k)))
  refine ⟨TreeN.succ l,fun H hH => ?_⟩
  apply omegaRealCylinderPair_square_bound (TreeN.succ TreeN.one) H (natCast_pos (TreeN.zero_lt_succ _))
  intro w hw
  obtain ⟨j,hj⟩ := TreeN.exists_of_le hH
  let n := l+j
  have he : H = n+TreeN.one := by
    rw [hj,TreeN.add_comm n TreeN.one] <;> rfl
  obtain ⟨s,t,hs,ht,hw',_⟩ := omegaHaarCylinder_split n TreeN.one w ((omegaSectorWords_depth _ H w hw).trans he)
  have hn : TreeN.PathLE l n := TreeN.le_add l j
  have hns : s ≠ [] := by
    intro h
    have hz : n = TreeN.zero := hs.symm.trans (congrArg Word.depth h)
    rw [hz] at hn
    exact TreeN.not_lt_of_le hn (TreeN.zero_lt_succ _)
  cases t with
  | nil => cases ht
  | cons c t =>
    cases t with
    | nil =>
      change (omegaHaarWitnessTernaryPotential o (omegaSelectedWordNode TreeN.zero o w) +
        -omegaHaarWitnessBinaryPotential o (omegaSelectedWordNode TreeN.zero o w)) *
        (omegaHaarWitnessTernaryPotential o (omegaSelectedWordNode TreeN.zero o w) +
        -omegaHaarWitnessBinaryPotential o (omegaSelectedWordNode TreeN.zero o w)) ≤ _
      rw [hw',omegaHaarWitnessBinary_suffix]
      by_cases hc : c.idx = TreeN.zero
      · have hnode : omegaSelectedWordNode TreeN.zero o (appL s [c]) =
            omegaSelectedWordNode TreeN.zero (omegaStep TreeN.zero o TreeN.zero) s := by
          rw [omegaSelectedWordNode_appL]
          change omegaSelectedWordNode TreeN.zero (omegaStep TreeN.zero o c.idx) s = _
          rw [hc]
        rw [hnode,omegaHaarWitnessTernary_onBinary o s hns]
        have ha : omegaHaarWitnessBinaryAmplitude c = 𝟙 := by unfold omegaHaarWitnessBinaryAmplitude; rw [ite_eq_left hc]
        rw [ha,hs]
        let x := omegaNoteDecay TreeN.one (TreeN.succ n)
        let y := omegaNoteDecay (TreeN.succ TreeN.one) n
        change (TreeR.ofQ ((𝟙+𝟙)*(𝟙 + -y)) + -TreeR.ofQ (𝟙*(𝟙 + -x)+𝟙)) *
          (TreeR.ofQ ((𝟙+𝟙)*(𝟙 + -y)) + -TreeR.ofQ (𝟙*(𝟙 + -x)+𝟙)) ≤ _
        rw [← TreeR.ofQ_neg,← TreeR.ofQ_add,omegaHaarWitnessResidual_pos x y,TreeR.ofQ_add,TreeR.ofQ_neg,TreeR.ofQ_add]
        exact omegaHaarWitnessResidual_square (TreeR.ofQ x) (TreeR.ofQ y) k
          (omegaHaarWitnessDecay_square TreeN.zero (TreeN.succ n) l (TreeN.le_trans hn (TreeN.le_of_lt (TreeN.lt_succ_self n))))
          (omegaHaarWitnessDecay_square TreeN.one n l hn)
      · rw [omegaHaarWitnessTernary_exterior o s c hc]
        have ha : omegaHaarWitnessBinaryAmplitude c = -𝟙 := by unfold omegaHaarWitnessBinaryAmplitude; rw [ite_eq_right hc]
        rw [ha,hs]
        let x := omegaNoteDecay TreeN.one (TreeN.succ n)
        change (𝟘 + -TreeR.ofQ ((-𝟙)*(𝟙 + -x)+𝟙)) * (𝟘 + -TreeR.ofQ ((-𝟙)*(𝟙 + -x)+𝟙)) ≤ _
        rw [← TreeR.ofQ_zero (K := QStar),← TreeR.ofQ_neg,← TreeR.ofQ_add,omegaHaarWitnessResidual_neg x,TreeR.ofQ_neg,neg_mul_neg]
        exact omegaHaarWitnessDecay_square TreeN.zero (TreeN.succ n) k
          (TreeN.le_trans (TreeN.le_trans (TreeN.le_of_lt (TreeN.lt_succ_self k))
            (TreeN.le_trans (TreeN.le_of_lt (TreeN.lt_succ_self (TreeN.succ k)))
              (TreeN.le_trans (TreeN.le_of_lt (TreeN.lt_succ_self (TreeN.succ (TreeN.succ k))))
                (TreeN.le_of_lt (TreeN.lt_succ_self (TreeN.succ (TreeN.succ (TreeN.succ k))))))))
            (TreeN.le_trans hn (TreeN.le_of_lt (TreeN.lt_succ_self n))))
    | cons d t => cases ht

end Rootless
end LocalStar
