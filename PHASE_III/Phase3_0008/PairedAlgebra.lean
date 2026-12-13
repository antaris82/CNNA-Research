import Phase3_0008.LinearSeries

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

theorem p3h_neg_coeff (c : P3gStreams) (i : TreeN) :
    p3gStreamCoeff (p3gNegStreams c) i = -p3gStreamCoeff c i := by
  unfold p3gStreamCoeff p3gStreamName
  cases h : (p3gPairAddress i).2 <;> rfl

theorem p3h_neg_square (c : P3gStreams) (n : TreeN) :
    p3gSquareSum (p3gStreamCoeff (p3gNegStreams c)) n = p3gSquareSum (p3gStreamCoeff c) n := by
  unfold p3gSquareSum
  apply SComplex.sumRL_congr
  intro i hi
  rw [p3h_neg_coeff,neg_mul_neg]

def p3hBlockNeg (D : P3gBlockData) : P3gBlockData := ⟨p3gNegStreams D.streams,D.modulus,by
  intro k n m hn hm
  rw [p3h_neg_square,p3h_neg_square]
  exact D.tail k n m hn hm⟩

theorem p3h_block_neg_limit (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b) (D : P3gBlockData) :
    p3gBlockLimit o b x ρ (p3hBlockNeg D) = omegaHaarCompletion_neg o (p3gBlockLimit o b x ρ D) := by
  apply p3h_limit_neg o _ _ _ _ (p3g_block_limit_converges o b x ρ D) (p3g_block_limit_converges o b x ρ (p3hBlockNeg D))
  intro n
  unfold p3gBlockPartial
  rw [show p3gStreamCoeff (p3hBlockNeg D).streams = (fun i => -p3gStreamCoeff D.streams i) from funext (p3h_neg_coeff D.streams)]
  exact p3h_partial_neg o b (x::ρ) _ _

theorem p3h_block_J_square (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b) (D : P3gBlockData) :
    p3gBlockLimit o b x ρ (p3gBlockJ (p3gBlockJ D)) = omegaHaarCompletion_neg o (p3gBlockLimit o b x ρ D) := by
  rw [← p3h_block_neg_limit o b x ρ D]
  apply p3g_block_limit_congr o b x ρ
  intro i
  exact (p3g_stream_J_square D i).trans (p3h_neg_coeff D.streams i).symm

theorem p3h_block_JK_anticommute (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b) (D : P3gBlockData) :
    p3gBlockLimit o b x ρ (p3gBlockJ (p3gBlockK D)) = omegaHaarCompletion_neg o (p3gBlockLimit o b x ρ (p3gBlockK (p3gBlockJ D))) := by
  rw [← p3h_block_neg_limit o b x ρ (p3gBlockK (p3gBlockJ D))]
  apply p3g_block_limit_congr o b x ρ
  intro i
  exact (p3g_stream_JK_anticommute D i).trans (p3h_neg_coeff (p3gBlockK (p3gBlockJ D)).streams i).symm

def p3hAddStreams (c d : P3gStreams) : P3gStreams := ⟨fun n => addSeq (c.evenName n) (d.evenName n),fun n => addSeq (c.oddName n) (d.oddName n)⟩

theorem p3h_add_coeff (c d : P3gStreams) (i : TreeN) :
    p3gStreamCoeff (p3hAddStreams c d) i = p3gStreamCoeff c i + p3gStreamCoeff d i := by
  unfold p3gStreamCoeff p3gStreamName
  cases h : (p3gPairAddress i).2 <;> rfl

def p3hAddModulus (D F : P3gBlockData) (k : TreeN) : TreeN :=
  TreeN.maxN (D.modulus (TreeN.succ (TreeN.succ k))) (F.modulus (TreeN.succ (TreeN.succ k)))

theorem p3h_add_tail (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b) (D F : P3gBlockData) :
    p3gBlockTail (p3hAddStreams D.streams F.streams) (p3hAddModulus D F) := by
  intro k n m hn hm
  rw [← p3g_partial_sqdist o b x ρ _ _ _ (p3g_twice_mono n m hm)]
  rw [show p3gStreamCoeff (p3hAddStreams D.streams F.streams) = (fun i => p3gStreamCoeff D.streams i + p3gStreamCoeff F.streams i) from funext (p3h_add_coeff D.streams F.streams),p3h_partial_add,p3h_partial_add]
  apply TreeR.le_trans (p3h_sqdist_add_bound o _ _ _ _)
  rw [p3g_partial_sqdist o b x ρ _ _ _ (p3g_twice_mono n m hm),p3g_partial_sqdist o b x ρ _ _ _ (p3g_twice_mono n m hm),← omegaRealFourEps_shift k]
  exact TreeR.add_le_add (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg
    (D.tail _ n m (TreeN.le_trans (TreeN.le_maxN_left _ _) hn) hm))
    (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg
    (F.tail _ n m (TreeN.le_trans (TreeN.le_maxN_right _ _) hn) hm))

def p3hBlockAdd (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b) (D F : P3gBlockData) : P3gBlockData :=
  ⟨p3hAddStreams D.streams F.streams,p3hAddModulus D F,p3h_add_tail o b x ρ D F⟩

theorem p3h_block_add_limit (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b) (D F : P3gBlockData) :
    p3gBlockLimit o b x ρ (p3hBlockAdd o b x ρ D F) = omegaHaarCompletion_add o (p3gBlockLimit o b x ρ D) (p3gBlockLimit o b x ρ F) := by
  apply p3h_limit_add o _ _ _ _ _ _ (p3g_block_limit_converges o b x ρ D) (p3g_block_limit_converges o b x ρ F) (p3g_block_limit_converges o b x ρ (p3hBlockAdd o b x ρ D F))
  intro n
  unfold p3gBlockPartial
  rw [show p3gStreamCoeff (p3hBlockAdd o b x ρ D F).streams = (fun i => p3gStreamCoeff D.streams i + p3gStreamCoeff F.streams i) from funext (p3h_add_coeff D.streams F.streams)]
  exact p3h_partial_add o b (x::ρ) _ _ _

def p3hScaleStreams (r : CSeq QStar) (c : P3gStreams) : P3gStreams := ⟨fun n => mulSeq r (c.evenName n),fun n => mulSeq r (c.oddName n)⟩

theorem p3h_scale_coeff (r : CSeq QStar) (c : P3gStreams) (i : TreeN) :
    p3gStreamCoeff (p3hScaleStreams r c) i = TreeR.mkR r * p3gStreamCoeff c i := by
  unfold p3gStreamCoeff p3gStreamName
  cases h : (p3gPairAddress i).2 <;> rfl

def p3hScaleModulus (D : P3gBlockData) (C : QStar) (k : TreeN) : TreeN := D.modulus (omegaCylinderTraceModulus C k)

theorem p3h_scale_tail (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b) (D : P3gBlockData)
    (r : CSeq QStar) (C : QStar) (hC : 𝟘 ≤ C) (hr : TreeR.mkR r * TreeR.mkR r ≤ TreeR.ofQ C) :
    p3gBlockTail (p3hScaleStreams r D.streams) (p3hScaleModulus D C) := by
  intro k n m hn hm
  rw [← p3g_partial_sqdist o b x ρ _ _ _ (p3g_twice_mono n m hm)]
  rw [show p3gStreamCoeff (p3hScaleStreams r D.streams) = (fun i => TreeR.mkR r * p3gStreamCoeff D.streams i) from funext (p3h_scale_coeff r D.streams),p3h_partial_scale,p3h_partial_scale,p3h_sqdist_scale]
  let j := omegaCylinderTraceModulus C k
  have hd := D.tail j n m hn hm
  rw [← p3g_partial_sqdist o b x ρ _ _ _ (p3g_twice_mono n m hm)] at hd
  have h1 := TreeR.mul_le_mul_of_nonneg_left (omegaReal_square_nonneg (TreeR.mkR r)) hd
  have h2 := TreeR.mul_le_mul_of_nonneg_left (TreeR.ofQ_le_ofQ (eps_nonneg (K := QStar) j)) hr
  rw [mul_comm (TreeR.ofQ (eps j)) (TreeR.mkR r * TreeR.mkR r),mul_comm (TreeR.ofQ (eps j)) (TreeR.ofQ C),← TreeR.ofQ_mul] at h2
  have h3 := omegaCylinderTraceModulus_bound C hC k j (TreeN.le_refl j)
  have h4 : eps (K := QStar) k * eps k ≤ eps k := by
    have hh := TOField.mul_le_mul_of_nonneg_left (eps_nonneg (K := QStar) k) (eps_le_one (K := QStar) k)
    rw [mul_one] at hh
    exact hh
  exact TreeR.le_trans h1 (TreeR.le_trans h2 (TreeR.ofQ_le_ofQ (TOField.le_trans h3 h4)))

def p3hBlockScale (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b) (D : P3gBlockData)
    (r : CSeq QStar) (C : QStar) (hC : 𝟘 ≤ C) (hr : TreeR.mkR r * TreeR.mkR r ≤ TreeR.ofQ C) : P3gBlockData :=
  ⟨p3hScaleStreams r D.streams,p3hScaleModulus D C,p3h_scale_tail o b x ρ D r C hC hr⟩

theorem p3h_block_scale_limit (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b) (D : P3gBlockData)
    (r : CSeq QStar) (C : QStar) (hC : 𝟘 ≤ C) (hr : TreeR.mkR r * TreeR.mkR r ≤ TreeR.ofQ C) :
    p3gBlockLimit o b x ρ (p3hBlockScale o b x ρ D r C hC hr) = omegaHaarCompletion_scale o (TreeR.mkR r) (p3gBlockLimit o b x ρ D) := by
  apply p3h_limit_scale o _ _ _ _ _ (p3g_block_limit_converges o b x ρ D) (p3g_block_limit_converges o b x ρ (p3hBlockScale o b x ρ D r C hC hr))
  intro n
  unfold p3gBlockPartial
  rw [show p3gStreamCoeff (p3hBlockScale o b x ρ D r C hC hr).streams = (fun i => TreeR.mkR r * p3gStreamCoeff D.streams i) from funext (p3h_scale_coeff r D.streams)]
  exact p3h_partial_scale o b (x::ρ) _ _ _

def p3hRealized (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b) (X : R174Vector o) : Prop :=
  ∃ D : P3gBlockData, p3gBlockLimit o b x ρ D = X

theorem p3h_realized_add (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b) (A B : R174Vector o)
    (hA : p3hRealized o b x ρ A) (hB : p3hRealized o b x ρ B) : p3hRealized o b x ρ (omegaHaarCompletion_add o A B) := by
  obtain ⟨D,rfl⟩ := hA
  obtain ⟨F,rfl⟩ := hB
  exact ⟨p3hBlockAdd o b x ρ D F,p3h_block_add_limit o b x ρ D F⟩

theorem p3h_realized_scale (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b) (A : R174Vector o)
    (hA : p3hRealized o b x ρ A) (r : TreeR QStar) : p3hRealized o b x ρ (omegaHaarCompletion_scale o r A) := by
  obtain ⟨D,rfl⟩ := hA
  induction r using TreeR.ind_mkR with
  | h c =>
    obtain ⟨B,hB⟩ := TreeR.archimedean (TreeR.mkR c * TreeR.mkR c)
    exact ⟨p3hBlockScale o b x ρ D c (natCast B) (TOField.natCast_nonneg B) (TreeR.le_of_lt hB),p3h_block_scale_limit o b x ρ D c _ _ _⟩

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3h_neg_coeff
#print axioms LocalStar.Rootless.p3h_neg_square
#print axioms LocalStar.Rootless.p3hBlockNeg
#print axioms LocalStar.Rootless.p3h_block_neg_limit
#print axioms LocalStar.Rootless.p3h_block_J_square
#print axioms LocalStar.Rootless.p3h_block_JK_anticommute
#print axioms LocalStar.Rootless.p3hAddStreams
#print axioms LocalStar.Rootless.p3h_add_coeff
#print axioms LocalStar.Rootless.p3hAddModulus
#print axioms LocalStar.Rootless.p3h_add_tail
#print axioms LocalStar.Rootless.p3hBlockAdd
#print axioms LocalStar.Rootless.p3h_block_add_limit
#print axioms LocalStar.Rootless.p3hScaleStreams
#print axioms LocalStar.Rootless.p3h_scale_coeff
#print axioms LocalStar.Rootless.p3hScaleModulus
#print axioms LocalStar.Rootless.p3h_scale_tail
#print axioms LocalStar.Rootless.p3hBlockScale
#print axioms LocalStar.Rootless.p3h_block_scale_limit
#print axioms LocalStar.Rootless.p3hRealized
#print axioms LocalStar.Rootless.p3h_realized_add
#print axioms LocalStar.Rootless.p3h_realized_scale
