import ThirdWriteDraft
import RiseWriteDraft

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.ReferenceRecord
open JoinedStar JoinedMean SharedTicks MutualRead ThirdWrite

variable (p : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "B" => omegaHaarCompletion_pair p
local notation "A" => omegaHaarCompletion_add p
local notation "G" => omegaHaarCompletion_neg p
local notation "Z" => omegaHaarCompletion_zero p
local notation "E" => omegaHaarCompletion_energy p
local notation "D" => omegaHaarCompletion_difference p
local notation "F" => TreeR QStar

theorem signedEnergy (a : Bool) (x : H) : E (signed p a x) = E x := by
    cases a
    · exact Interleave.same_energy p x
    · rfl

theorem bound (r x y : H) (hr : B r r = 𝟙)
    (hx : B r x = 𝟙) (hy : B r y = 𝟙) (hxy : B x y = 𝟘) :
    (𝟙 + 𝟙 : F) + (𝟙 + 𝟙) ≤ E x + E y := by
    have hg : B (A x y) (A x y) = E x + E y := by
      rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_comm p y x,hxy,
        omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self,add_zero,zero_add]
    have hs : B (A r r) (A r r) = (𝟙 + 𝟙 : F) + (𝟙 + 𝟙) := by
      rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,hr]
    have ht : B (A r r) (A x y) = (𝟙 + 𝟙 : F) + (𝟙 + 𝟙) := by
      rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,hx,hy]
    have he := omegaHaarCompletion_energy_nonneg p (D (A x y) (A r r))
    rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_difference_left,
        omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_comm p (A x y) (A r r),hg,hs,ht,add_neg_cancel,neg_zero,add_zero] at he
    have hk := TreeR.add_le_add_right ((𝟙 + 𝟙 : F) + (𝟙 + 𝟙)) he
    rw [zero_add,add_assoc (E x + E y),neg_add_cancel,add_zero] at hk
    exact hk

/-- Quantitative version before sign alignment: the real overlap pays the missing energy. -/
theorem bound_gap (r x y : H) (hr : B r r = 𝟙)
    (hx : B r x = 𝟙) (hy : B r y = 𝟙) :
    (𝟙 + 𝟙 : F) + (𝟙 + 𝟙) ≤ (E x + E y) + (B x y + B x y) := by
    have hg : B (A x y) (A x y) = (E x + E y) + (B x y + B x y) := by
      rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_comm p y x,
        omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self]
      rw [← add_assoc,add_assoc (E x),add_assoc (E x),add_comm (B x y + B x y),add_assoc]
    have hs : B (A r r) (A r r) = (𝟙 + 𝟙 : F) + (𝟙 + 𝟙) := by
      rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,hr]
    have ht : B (A r r) (A x y) = (𝟙 + 𝟙 : F) + (𝟙 + 𝟙) := by
      rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,hx,hy]
    have he := omegaHaarCompletion_energy_nonneg p (D (A x y) (A r r))
    rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_difference_left,
        omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_comm p (A x y) (A r r),hg,hs,ht,add_neg_cancel,neg_zero,add_zero] at he
    have hk := TreeR.add_le_add_right ((𝟙 + 𝟙 : F) + (𝟙 + 𝟙)) he
    rw [zero_add,add_assoc ((E x + E y) + (B x y + B x y)),neg_add_cancel,add_zero] at hk
    exact hk

def Ref (r x : H) : Prop := B r x = 𝟙 ∨ B r x = -𝟙

theorem signed_bound (r x y : H) (hr : B r r = 𝟙)
    (hx : Ref p r x) (hy : Ref p r y) (hxy : B x y = 𝟘) :
    (𝟙 + 𝟙 : F) + (𝟙 + 𝟙) ≤ E x + E y := by
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact bound p r x y hr hx hy hxy
    · have ha : B r (G y) = 𝟙 := by rw [omegaHaarCompletion_pair_neg_right,hy,neg_neg]
      have hb : B x (G y) = 𝟘 := by rw [omegaHaarCompletion_pair_neg_right,hxy,neg_zero]
      have h := bound p r x (G y) hr hx ha hb
      rw [Interleave.same_energy] at h
      exact h
    · have ha : B r (G x) = 𝟙 := by rw [omegaHaarCompletion_pair_neg_right,hx,neg_neg]
      have hb : B (G x) y = 𝟘 := by rw [omegaHaarCompletion_pair_neg_left,hxy,neg_zero]
      have h := bound p r (G x) y hr ha hy hb
      rw [Interleave.same_energy] at h
      exact h
    · have ha : B r (G x) = 𝟙 := by rw [omegaHaarCompletion_pair_neg_right,hx,neg_neg]
      have hc : B r (G y) = 𝟙 := by rw [omegaHaarCompletion_pair_neg_right,hy,neg_neg]
      have hb : B (G x) (G y) = 𝟘 := by rw [omegaHaarCompletion_pair_neg_left,
        omegaHaarCompletion_pair_neg_right,neg_neg,hxy]
      have h := bound p r (G x) (G y) hr ha hc hb
      rw [Interleave.same_energy,Interleave.same_energy] at h
      exact h

theorem no_pair (r x y : H) (hr : B r r = 𝟙)
    (hx : Ref p r x) (hy : Ref p r y)
    (h : E x + E y < (𝟙 + 𝟙 : F) + (𝟙 + 𝟙)) : B x y ≠ 𝟘 := by
    intro he
    exact TreeR.lt_irrefl _ (TreeR.lt_of_lt_of_le h (signed_bound p r x y hr hx hy he))

variable (i : Child (r248Arity TreeN.zero))
local notation "r" => z p i
local notation "X" => prep p i

inductive Turn where
    | upper
    | lower
    | write

def step (k : Turn) (x : H) :=
    match k with
    | .upper => W0 p x
    | .lower => W1 p i x
    | .write => write p i x

def run (l : List Turn) (x : H) : H :=
    match l with
    | [] => x
    | t :: l' => run l' (step p i t x)

theorem step_energy (t : Turn) (x : H) : E (step p i t x) = E x := by
    rw [← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self p x]
    cases t
    · exact StrictChoice.upper_pair p x x
    · exact StrictChoice.lower_pair p i x x
    · exact write_pair p i x x

theorem run_energy (l : List Turn) (x : H) : E (run p i l x) = E x := by
    induction l generalizing x with
    | nil => rfl
    | cons t l ih => rw [run,ih,step_energy]

theorem step_ref (t : Turn) (x : H) (h : Ref p r x) : Ref p r (step p i t x) := by
    obtain ⟨hu,hv,hw⟩ := ref_safe p i x
    unfold Ref at h ⊢
    cases t
    · change B r (W0 p x) = 𝟙 ∨ B r (W0 p x) = -𝟙
      rw [hu]
      exact h
    · change B r (W1 p i x) = 𝟙 ∨ B r (W1 p i x) = -𝟙
      rw [hv]
      exact h
    · change B r (write p i x) = 𝟙 ∨ B r (write p i x) = -𝟙
      rw [hw]
      rcases h with h | h
      · exact Or.inr (congrArg Neg.neg h)
      · rw [h,neg_neg]
        exact Or.inl rfl

theorem run_ref (l : List Turn) (x : H) (h : Ref p r x) : Ref p r (run p i l x) := by
    induction l generalizing x with
    | nil => exact h
    | cons t l ih =>
      exact ih _ (step_ref p i t x h)

theorem protected_no_pair (l m : List Turn) (x y : H)
    (hx : Ref p r x) (hy : Ref p r y)
    (h : E x + E y < (𝟙 + 𝟙 : F) + (𝟙 + 𝟙)) :
    B (run p i l x) (run p i m y) ≠ 𝟘 := by
    apply no_pair p r _ _ (z_unit p i) (run_ref p i l x hx) (run_ref p i m y hy)
    rw [run_energy,run_energy]
    exact h

local notation "o" => TreeN.zero
local notation "k" => TreeN.one
local notation "n" => StarSampling.seven
local notation "P" => omegaHaarCompletion_reminimize
local notation "R" => Interleave.lost p i
local notation "Q" => ReverseRead.lost p i

theorem branch_energy (w : OmegaNode o) (j : Child (r248Arity k)) :
    omegaHaarCompletion_pair w (Interleave.branch w j) (Interleave.branch w j) =
      ofQ (r248CEnergy k n) := by
    unfold Interleave.branch
    rw [omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarCompletion_reminimize_idem]
    have he : P w (r249Base w k) (ffMCSibV w k j) = ffMCSibV w k j := r249_eval_fixed w k [] j
    calc
      _ = omegaHaarCompletion_pair w (P w (r249Base w k) (ffMCSibV w k j)) (P w (StarCompression.cut w k n j) (ffMCSibV w k j)) := by rw [he]
      _ = _ := by
        rw [omegaHaarCompletion_reminimize_selfAdjoint w (r249Base w k),
      StarCompression.one_column w k n (TreeN.le_of_lt SharedTicks.one_seven) j j,
      r249_amp_selected,mul_one,omegaHaarCompletion_pair_scale_right]
        change ofQ (r248CEnergy k n) * omegaHaarCompletion_pair w (r249Eval w k [] j) (r249Eval w k [] j) = _
        rw [r249_eval_unit,mul_one]

theorem branch_orth (w : OmegaNode o) (a b : Child (r248Arity k)) (h : a ≠ b) :
    omegaHaarCompletion_pair w (Interleave.branch w a) (Interleave.branch w b) = 𝟘 := by
    unfold Interleave.branch
    exact omegaHaarCompletion_reminimize_disjoint_pair_zero w _ _ _ _
      (p3gp_sibling_disjoint w n n a.idx b.idx (fun e => h (Child.ext e)))

theorem packet_energy :
    E R = ofQ (r248CEnergy k n) + (ofQ (r248CEnergy k n) + ofQ (r248CEnergy k n)) := by
    let l := Interleave.embed Interleave.left
    let m := Interleave.embed Interleave.right
    let h := JoinedStar.fresh
    have d1 : l ≠ m := by intro e; cases congrArg Child.idx e
    have d2 : l ≠ h := by intro e; cases congrArg Child.idx e
    have d3 : m ≠ h := by intro e; cases congrArg Child.idx e
    rw [← omegaHaarCompletion_pair_self,Interleave.lost,r252_rebase_pair,Interleave.packet]
    change omegaHaarCompletion_pair (v p i)
      (omegaHaarCompletion_add (v p i) (Interleave.branch (v p i) l)
        (omegaHaarCompletion_add (v p i) (Interleave.branch (v p i) m) (Interleave.branch (v p i) h)))
      (omegaHaarCompletion_add (v p i) (Interleave.branch (v p i) l)
        (omegaHaarCompletion_add (v p i) (Interleave.branch (v p i) m) (Interleave.branch (v p i) h))) = _
    simp only [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
      branch_energy,branch_orth _ _ _ d1,branch_orth _ _ _ d2,branch_orth _ _ _ d3,
      branch_orth _ _ _ (Ne.symm d1),branch_orth _ _ _ (Ne.symm d2),
      branch_orth _ _ _ (Ne.symm d3),zero_add,add_zero]

theorem residual_energy :
    E Q = ofQ (StarCompression.gain o k) := by
    let x := ffMCSibV p o i
    have h : Q = omegaHaarCompletion_reflection p (r249Base (v p i) k) (E0 p x) := by
      unfold ReverseRead.lost omegaHaarCompletion_reflection
      rw [← shared_read p i x]
      rfl
    rw [h,omegaHaarCompletion_reflection_energy,← omegaHaarCompletion_pair_self,
      E0,StarCompression.star_pair,StarCompression.star_idem]
    have he := StarCompression.full_column p o k (TreeN.zero_le _) i
    have he' := congrArg (fun y => B x y) he
    rw [← omegaHaarCompletion_reminimize_selfAdjoint] at he'
    have hf : P p (r249Base p o) x = x := r249_eval_fixed p o [] i
    rw [hf,omegaHaarCompletion_pair_scale_right] at he'
    change B x _ = ofQ (StarCompression.gain o k) * B (r249Eval p o [] i) (r249Eval p o [] i) at he'
    rw [r249_eval_unit,mul_one] at he'
    exact he'

theorem fixed_orth (x y : H) (hx : first p x = x) (hy : first p y = G y) :
    B x y = 𝟘 := by
    have e := first_self p x y
    rw [hx,hy,omegaHaarCompletion_pair_neg_right] at e
    apply TreeR.mul_left_cancel_of_ne (x := omegaRealTwo)
    · exact Interleave.two_ne
    rw [omegaRealTwo_mul_eq_add,mul_zero]
    exact (congrArg (fun t => B x y + t) e.symm).trans (add_neg_cancel _)

theorem prep_ref (a b : Bool) : B r (X a b) = 𝟙 := by
    have hh := ContrastMemory.M_self p i r (X a b)
    rw [same_mean,retained,z_unit] at hh
    exact hh.symm

theorem prep_energy (a b : Bool) : E (X a b) = 𝟙 + (E R + E Q) := by
    rw [same_energy]
    have hr := Interleave.orthogonal p i
    have hq := fixed_orth p r Q (z_first p i) (ReverseRead.negative p i)
    have hqr := fixed_orth p R Q (Interleave.fixed_first p i) (ReverseRead.negative p i)
    change E (A r (A R Q)) = _
    rw [← omegaHaarCompletion_pair_self p (A r (A R Q))]
    simp only [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
      omegaHaarCompletion_pair_comm p R r,omegaHaarCompletion_pair_comm p Q r,
      omegaHaarCompletion_pair_comm p Q R,hr,hq,hqr,z_unit,
      zero_add,add_zero]
    rw [omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self]

theorem gain_same : StarCompression.gain k n = StarCompression.gain o k := by
    have e := StarSampling.ternary_nine.trans StarSampling.binary_triple.symm
    unfold StarSampling.four at e
    have hd (x : QStar) : ((𝟙 + 𝟙 : QStar) * x) = x + x := by rw [right_distrib,one_mul]
    have eq (x : QStar) : ((𝟙 + 𝟙 : QStar) * ((𝟙 + 𝟙 : QStar) * x)) = (x + x) + (x + x) := by rw [hd,hd]
    rw [← eq,← eq] at e
    have hn : (𝟙 + 𝟙 : QStar) ≠ 𝟘 := by intro h; exact TOField.lt_irrefl _ (h ▸ r241C_two_pos)
    have h := mul_left_cancel' hn e
    exact mul_left_cancel' hn h

theorem packet_twice : E R = RiseWrite.quarter + RiseWrite.quarter := by
    have h : r249M k * StarCompression.gain k n = r248CEnergy k n * r249P k := by
      rw [← StarCompression.gain_eq,← mul_assoc, mul_comm (r249M k) (r248CEnergy k n * inv (r249M k)),
        mul_assoc (r248CEnergy k n),inv_mul_cancel' (TField.natCast_succ_ne_zero (K:=QStar) k),mul_one]
    have h2 : r249M k = (𝟙 + 𝟙 : QStar) := by change 𝟙 + natCast TreeN.one = _;rw [natCast_one]
    have h3 : r249P k = (𝟙 + (𝟙 + 𝟙) : QStar) := by change 𝟙 + r249M k = _;rw [h2]
    rw [h2,h3,right_distrib,one_mul,left_distrib,left_distrib,mul_one,gain_same] at h
    have h' := congrArg (fun x : QStar => ofQ x) h
    repeat rw [ofQ_add] at h'
    rw [packet_energy]
    exact h'.symm

theorem prep_exact (a b : Bool) :
    E (X a b) = 𝟙 + ((RiseWrite.quarter + RiseWrite.quarter) + RiseWrite.quarter) := by
    rw [prep_energy,packet_twice,residual_energy]
    rfl

theorem prep_small (a b : Bool) : E (X a b) < (𝟙 + 𝟙 : F) := by
    have hp : (𝟘 : F) < RiseWrite.quarter := ofQ_lt_ofQ (StarCompression.gain_bound o k (TreeN.zero_lt_succ _)).1
    have e := TreeR.add_lt_add_right (E (X a b)) hp
    rw [zero_add,add_comm RiseWrite.quarter,prep_exact] at e
    rw [add_assoc (𝟙 : F),add_assoc (RiseWrite.quarter + RiseWrite.quarter),RiseWrite.quarter_four] at e
    rw [prep_exact]
    exact e

theorem prep_protected_no_pair (l m : List Turn) (a b c d : Bool) :
    B (run p i l (X a b)) (run p i m (X c d)) ≠ 𝟘 := by
    apply protected_no_pair p i l m
    · exact Or.inl (prep_ref p i a b)
    · exact Or.inl (prep_ref p i c d)
    have h := TreeR.add_lt_add_right (𝟙 + 𝟙 : F) (prep_small p i c d)
    rw [add_comm (E (X c d))] at h
    exact TreeR.lt_trans (TreeR.add_lt_add_right (E (X c d)) (prep_small p i a b)) h

end LocalStar.Rootless.ReferenceRecord
