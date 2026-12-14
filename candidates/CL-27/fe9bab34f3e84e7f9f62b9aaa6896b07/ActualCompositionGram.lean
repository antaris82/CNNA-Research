import SkewObstruction
import RESEARCH_R249_GENERAL_BLOCKS.R249_BlockPairing
import Phase3_0100.RankBlockSpan

namespace LocalStar.CNNA27
open CSR CRing TField TreeR
open LocalStar.Rootless

set_option maxHeartbeats 6000000
set_option maxRecDepth 3500

@[reducible] def path : Nat → TreeN
  | 0 => TreeN.zero
  | n+1 => TreeN.succ (path n)

def childF : (n : Nat) → Fin n → Child (path n)
  | 0, i => Fin.elim0 i
  | n+1, i => Fin.cases (Child.zeroC UnitChild.only (path n))
      (fun j => Child.shift UnitChild.only (childF n j)) i

def finChild : (n : Nat) → Child (path n) → Fin n
  | 0, c => False.elim (Child.zero_empty c)
  | n+1, c =>
    match Child.zeroOrShift UnitChild.only c with
    | .zero _ => 0
    | .shifted j _ => (finChild n j).succ

theorem child_surj : ∀ (n : Nat) (c : Child (path n)), ∃ i : Fin n, childF n i = c
  | 0,c => False.elim (Child.zero_empty c)
  | n+1,c => by
    cases Child.zeroOrShift UnitChild.only c with
    | zero h => exact ⟨0,h.symm⟩
    | shifted j h =>
      obtain ⟨i,hi⟩ := child_surj n j
      exact ⟨i.succ,(congrArg (Child.shift UnitChild.only) hi).trans h.symm⟩

private theorem childFin : ∀ (n : Nat) (i : Fin n), finChild n (childF n i) = i
  | 0,i => Fin.elim0 i
  | n+1,i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · change (finChild n (childF n j)).succ = j.succ
      rw [childFin]

theorem finChild_inv (n : Nat) (c : Child (path n)) : childF n (finChild n c) = c := by
  obtain ⟨i,hi⟩ := child_surj n c
  rw [← hi,childFin]

theorem sum_child : ∀ (n : Nat) (f : Child (path n) → QStar),
    FinSum.sumC (path n) f = sumF n (fun i => f (childF n i))
  | 0,_ => rfl
  | n+1,f => by
    change FinSum.sumC (UnitChild.only :: path n) f =
      f (Child.zeroC UnitChild.only (path n)) + sumF n (fun i => f (Child.shift UnitChild.only (childF n i)))
    exact (FinSum.sumC_first (path n) UnitChild.only f).trans
      (congrArg (fun z => f (Child.zeroC UnitChild.only (path n)) + z)
        (sum_child n (fun i => f (Child.shift UnitChild.only i))))

def actF {n} (M : Mat n) (x : Fin n → QStar) (i : Fin n) : QStar :=
  sumF n (fun j => M i j*x j)

private theorem act_add {n} (M : Mat n) (x y : Fin n → QStar) :
    actF M (fun i => x i+y i) = fun i => actF M x i+actF M y i := by
  funext i
  unfold actF
  simp only [left_distrib,sum_add]

private theorem act_sc {n} (r : QStar) (M : Mat n) (x : Fin n → QStar) :
    actF M (fun i => r*x i) = fun i => r*actF M x i := by
  funext i
  unfold actF
  rw [← sum_mul]
  apply congrArg (sumF n)
  funext j
  exact (fun a b c : QStar => show a*(b*c) = b*(a*c) by cnna27_ring) _ _ _

private theorem act_eye {n} (q : QStar) (x : Fin n → QStar) :
    actF (eyeM q) x = fun i => q*x i := by
  funext i
  unfold actF eyeM
  rw [← sum_delta i (q*x i)]
  apply congrArg (sumF n)
  funext j
  by_cases h : i=j
  · subst j
    simp only [ite_true]
  · simp only [ite_eq_right h,ite_eq_right (Ne.symm h),zero_mul]

private theorem act_comp {n} (M N : Mat n) (x : Fin n → QStar) :
    actF M (actF N x) = actF (mulM M N) x := by
  funext i
  unfold actF mulM
  calc
    _ = sumF n (fun j => sumF n (fun l => M i j*(N j l*x l))) := by
      apply congrArg (sumF n)
      funext j
      rw [sum_mul]
    _ = sumF n (fun l => sumF n (fun j => M i j*(N j l*x l))) := sum_swap _
    _ = _ := by
      apply congrArg (sumF n)
      funext l
      rw [mul_comm _ (x l),← sum_mul]
      apply congrArg (sumF n)
      funext j
      exact (fun a b c : QStar => show a*(b*c) = c*(a*b) by cnna27_ring) _ _ _

private theorem dot_move {n} (M : Mat n) (x y : Fin n → QStar) :
    dotF (actF M x) y = dotF x (actF (trM M) y) := by
  unfold actF dotF trM
  calc
    _ = sumF n (fun i => sumF n (fun j => y i*(M i j*x j))) := by
      apply congrArg (sumF n)
      funext i
      rw [sum_mul,mul_comm]
    _ = sumF n (fun j => sumF n (fun i => y i*(M i j*x j))) := sum_swap _
    _ = _ := by
      apply congrArg (sumF n)
      funext j
      rw [← sum_mul]
      apply congrArg (sumF n)
      funext i
      exact (fun a b c : QStar => show c*(a*b) = b*(a*c) by cnna27_ring) _ _ _

def had {n} (i j : Fin n) : QStar :=
  if (((i.val &&& j.val).testBit 0 ^^ (i.val &&& j.val).testBit 1) ^^
      (i.val &&& j.val).testBit 2) then -𝟙 else 𝟙

theorem had_symm (n) : trM (had (n := n)) = had := by
  funext i j
  unfold trM had
  rw [Nat.and_comm j.val i.val]

private theorem had0 {n} (i : Fin (n+1)) : had 0 i = 𝟙 := by
  change (if (((0 &&& i.val).testBit 0 ^^ (0 &&& i.val).testBit 1) ^^ (0 &&& i.val).testBit 2) then -𝟙 else 𝟙) = 𝟙
  rw [Nat.zero_and]
  rfl

private theorem each4 (P : Fin 4 → Prop)
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (i : Fin 4) : P i :=
  Fin.cases h0 (Fin.cases h1 (Fin.cases h2 (Fin.cases h3 (fun j => Fin.elim0 j)))) i

private theorem each8 (P : Fin 8 → Prop)
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) (i : Fin 8) : P i :=
  Fin.cases h0 (Fin.cases h1 (Fin.cases h2 (Fin.cases h3 (Fin.cases h4 (Fin.cases h5
    (Fin.cases h6 (Fin.cases h7 (fun j => Fin.elim0 j)))))))) i

theorem had4_orth : mulM (had (n := 4)) had = eyeM (natCast (path 4)) := by
  funext i j
  refine each4 (fun i => mulM had had i j = eyeM (natCast (path 4)) i j) ?_ ?_ ?_ ?_ i
  all_goals refine each4 (fun j => mulM had had _ j = eyeM (natCast (path 4)) _ j) ?_ ?_ ?_ ?_ j
  all_goals rfl

theorem had8_orth : mulM (had (n := 8)) had = eyeM (natCast (path 8)) := by
  funext i j
  refine each8 (fun i => mulM had had i j = eyeM (natCast (path 8)) i j) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ i
  all_goals refine each8 (fun j => mulM had had _ j = eyeM (natCast (path 8)) _ j) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ j
  all_goals rfl

def patch {n} (a : QStar) (x : Fin (n+1) → QStar) : Fin (n+1) → QStar :=
  Fin.cases a (fun i => x i.succ)

private theorem patch_id {n} (x : Fin (n+1) → QStar) : patch (x 0) x = x := by
  funext i
  refine Fin.cases rfl (fun _ => rfl) i

private theorem patch_of_zero {n} {x : Fin (n+1) → QStar} (h : x 0 = 𝟘) : patch 𝟘 x = x := by
  rw [← h,patch_id]

private theorem act0 {n} (x : Fin (n+1) → QStar) : actF had x 0 = sumF (n+1) x := by
  unfold actF
  apply congrArg (sumF (n+1))
  funext i
  rw [had0,one_mul]

private theorem twiceH {n} {q : QStar} (h : mulM (had (n := n)) had = eyeM q)
    (x : Fin n → QStar) : actF had (actF had x) = fun i => q*x i := by
  rw [act_comp,h,act_eye]

abbrev Aug (n : Nat) := QStar × {x : Fin n → QStar // sumF n x = 𝟘}

def toAug {n} {q : QStar} (h : mulM (had (n := n+1)) had = eyeM q)
    (x : Fin (n+1) → QStar) : Aug (n+1) :=
  ⟨x 0,⟨actF had (patch 𝟘 x),by
    rw [← act0]
    exact (congrFun (twiceH h (patch 𝟘 x)) 0).trans (mul_zero q)⟩⟩

def fromAug {n} (q : QStar) (y : Aug (n+1)) : Fin (n+1) → QStar :=
  patch y.1 (fun i => inv q * actF had y.2.1 i)

private theorem left_inverse {n} {q : QStar} (hq : q ≠ 𝟘)
    (h : mulM (had (n := n+1)) had = eyeM q) (x : Fin (n+1) → QStar) :
    fromAug q (toAug h x) = x := by
  unfold fromAug toAug
  funext j
  refine Fin.cases rfl (fun i => ?_) j
  change inv q * actF had (actF had (patch 𝟘 x)) i.succ = x i.succ
  rw [twiceH h,← mul_assoc,mul_comm (inv q) q,mul_inv_cancel' hq,one_mul]
  rfl

private theorem right_inverse {n} {q : QStar} (hq : q ≠ 𝟘)
    (h : mulM (had (n := n+1)) had = eyeM q) (y : Aug (n+1)) :
    toAug h (fromAug q y) = y := by
  apply Prod.ext
  · rfl
  apply Subtype.ext
  change actF had (patch 𝟘 (patch y.1 (fun i => inv q*actF had y.2.1 i))) = y.2.1
  have he : patch 𝟘 (patch y.1 (fun i => inv q*actF had y.2.1 i)) =
      patch 𝟘 (fun i => inv q*actF had y.2.1 i) := by
    funext j
    exact Fin.cases rfl (fun _ => rfl) j
  rw [he,patch_of_zero (by rw [act0,y.2.2,mul_zero]),act_sc,twiceH h]
  funext i
  rw [← mul_assoc,mul_comm (inv q) q,mul_inv_cancel' hq,one_mul]

def addAug {n} (a b : Aug n) : Aug n :=
  ⟨a.1+b.1,⟨fun i => a.2.1 i+b.2.1 i,by rw [sum_add,a.2.2,b.2.2,zero_add]⟩⟩

private theorem to_add {n} {q : QStar} (h : mulM (had (n := n+1)) had = eyeM q)
    (x y : Fin (n+1) → QStar) : toAug h (fun i => x i+y i) = addAug (toAug h x) (toAug h y) := by
  apply Prod.ext
  · rfl
  apply Subtype.ext
  change actF had (patch 𝟘 (fun i => x i+y i)) = fun i => actF had (patch 𝟘 x) i+actF had (patch 𝟘 y) i
  rw [← act_add]
  apply congrArg (actF had)
  funext i
  exact Fin.cases (zero_add _).symm (fun _ => rfl) i

def unitAug (n : Nat) : Aug n := ⟨𝟙,⟨fun _ => 𝟘,sum_zero _⟩⟩

private theorem to_unit {n} {q : QStar} (h : mulM (had (n := n+1)) had = eyeM q) :
    toAug h (basisF 0) = unitAug (n+1) := by
  apply Prod.ext
  · rfl
  apply Subtype.ext
  have hz : patch 𝟘 (basisF (0 : Fin (n+1))) = fun _ => 𝟘 := by
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    change (if j.succ = (0 : Fin (n+1)) then (𝟙 : QStar) else 𝟘) = 𝟘
    rw [ite_eq_right (Fin.succ_ne_zero j)]
  rw [show (toAug h (basisF 0)).2.1 = actF had (patch 𝟘 (basisF 0)) from rfl,hz]
  funext i
  simp only [actF,unitAug,mul_zero,sum_zero]

theorem had_dot {n} {q : QStar} (h : mulM (had (n := n)) had = eyeM q)
    (x y : Fin n → QStar) : dotF (actF had x) (actF had y) = q*dotF x y := by
  rw [dot_move,had_symm,twiceH h]
  unfold dotF
  rw [← sum_mul]
  apply congrArg (sumF n)
  funext i
  exact (fun a b c : QStar => show a*(b*c) = b*(a*c) by cnna27_ring) _ _ _

private theorem dot_patch {n} (x : Fin (n+1) → QStar) :
    dotF (patch 𝟘 x) (patch 𝟘 x) = dotF (fun i => x i.succ) (fun i => x i.succ) := by
  change 𝟘*𝟘 + dotF (fun i : Fin n => x i.succ) (fun i => x i.succ) = _
  rw [mul_zero,zero_add]

def extTable {n} (x : Fin (n+2) → QStar) : TreeN → QStar :=
  omegaFiniteSectorAmplitudeExtend (path n) (fun c => x (finChild (n+2) c))

theorem ext_at {n} (x : Fin (n+2) → QStar) (c : Child (path (n+2))) :
    extTable x c.idx = x (finChild (n+2) c) :=
  congrFun (omegaFiniteSectorAmplitudeTable_extend (path n) _) c

private theorem ext_sum {n} (x : Fin (n+2) → QStar) :
    FinSum.sumC (path (n+2)) (fun c => extTable x c.idx) = sumF (n+2) x := by
  rw [sum_child]
  apply congrArg (sumF (n+2))
  funext i
  rw [ext_at,childFin]

private theorem ext_dot {n} (x y : Fin (n+2) → QStar) :
    FinSum.sumC (path (n+2)) (fun c => extTable x c.idx*extTable y c.idx) = dotF x y := by
  rw [sum_child]
  unfold dotF
  apply congrArg (sumF (n+2))
  funext i
  rw [ext_at,ext_at,childFin]

def actualBlock {n} (o : OmegaNode TreeN.zero) (w : R248Word (path n))
    (y : {x : Fin (n+2) → QStar // sumF (n+2) x = 𝟘}) : R174Vector o :=
  r249Block o (path n) w (extTable y.1)

theorem actual_block_injective {n} (o : OmegaNode TreeN.zero) (w : R248Word (path n))
    {x y : {x : Fin (n+2) → QStar // sumF (n+2) x = 𝟘}}
    (h : actualBlock o w x = actualBlock o w y) : x=y := by
  apply Subtype.ext
  funext i
  let c := childF (n+2) i
  have hx : FinSum.sumC (path (n+2)) (fun d => extTable x.1 d.idx) = 𝟘 :=
    (ext_sum x.1).trans x.2
  have hy : FinSum.sumC (path (n+2)) (fun d => extTable y.1 d.idx) = 𝟘 :=
    (ext_sum y.1).trans y.2
  have he := congrArg (fun z => omegaHaarCompletion_pair o z (r249Eval o (path n) w c)) h
  change omegaHaarCompletion_pair o (r249Block o (path n) w (extTable x.1)) (r249Eval o (path n) w c) =
    omegaHaarCompletion_pair o (r249Block o (path n) w (extTable y.1)) (r249Eval o (path n) w c) at he
  rw [r249_eval_pair _ _ _ _ _ hx,r249_eval_pair _ _ _ _ _ hy,ext_at,ext_at] at he
  dsimp only [c] at he
  rw [childFin] at he
  exact TreeR.ofQ_injective he

theorem actual_block_covers {n} (o : OmegaNode TreeN.zero) (w : R248Word (path n))
    (a : TreeN → QStar) (ha : FinSum.sumC (path (n+2)) (fun c => a c.idx) = 𝟘) :
    ∃ x : {x : Fin (n+2) → QStar // sumF (n+2) x = 𝟘},
      actualBlock o w x = r249Block o (path n) w a := by
  let f := fun i : Fin (n+2) => a (childF (n+2) i).idx
  have hf : sumF (n+2) f = 𝟘 := (sum_child (n+2) (fun c => a c.idx)).symm.trans ha
  refine ⟨⟨f,hf⟩,p3cx_block_congr o (path n) w (extTable f) a ((ext_sum f).trans hf) ha ?_⟩
  intro c
  rw [ext_at]
  change a (childF (n+2) (finChild (n+2) c)).idx = a c.idx
  rw [finChild_inv]

theorem actual_block_add {n} (o : OmegaNode TreeN.zero) (w : R248Word (path n))
    (x y : Aug (n+2)) :
    actualBlock o w (addAug x y).2 = omegaHaarCompletion_add o (actualBlock o w x.2) (actualBlock o w y.2) := by
  let a := extTable x.2.1
  let b := extTable y.2.1
  have ha : FinSum.sumC (path (n+2)) (fun d => a d.idx) = 𝟘 := (ext_sum x.2.1).trans x.2.2
  have hb : FinSum.sumC (path (n+2)) (fun d => b d.idx) = 𝟘 := (ext_sum y.2.1).trans y.2.2
  refine (p3cx_block_congr o (path n) w (extTable (addAug x y).2.1) (fun i => a i+b i)
    ((ext_sum (addAug x y).2.1).trans (addAug x y).2.2) ?_ ?_).trans (p3cx_block_add o (path n) w a b ha hb)
  · rw [FinSum.sumC_add,ha,hb,zero_add]
  · intro j
    unfold a b
    rw [ext_at,ext_at,ext_at]
    rfl

def actualNorm {n} (o : OmegaNode TreeN.zero) (w : R248Word (path n))
    (y : Aug (n+2)) : TreeR QStar :=
  let v := r249Block o (path n) w (extTable y.2.1)
  TreeR.ofQ (y.1*y.1) + omegaHaarCompletion_pair o v v

theorem actual_chart_norm {n} (o : OmegaNode TreeN.zero) (w : R248Word (path n))
    (h : mulM (had (n := n+2)) had = eyeM (r249P (path n))) (x : Fin (n+2) → QStar) :
    actualNorm o w (toAug h x) = TreeR.ofQ (Q (r249M (path n)) x) := by
  let q := r249P (path n)
  let a := (toAug h x).2.1
  have ha : FinSum.sumC (path (n+2)) (fun c => extTable a c.idx) = 𝟘 := by
    rw [ext_sum]
    exact (toAug h x).2.2
  have hq : q ≠ 𝟘 := omegaNoteArity_ne_zero (TreeN.succ (path n))
  have hs : (𝟙 + -inv q)*q = r249M (path n) := by
    rw [right_distrib,one_mul,neg_mul,mul_comm (inv q) q,mul_inv_cancel' hq]
    exact r249_p_minus_one (path n)
  dsimp only [actualNorm]
  rw [r249_block_pair_same _ _ _ _ _ ha ha,ext_dot,← TreeR.ofQ_add]
  apply congrArg TreeR.ofQ
  change x 0*x 0 + (𝟙 + -inv q)*dotF (actF had (patch 𝟘 x)) (actF had (patch 𝟘 x)) = _
  rw [had_dot h,dot_patch,← mul_assoc,hs]
  rfl

structure ActualComposition {n} (o : OmegaNode TreeN.zero) (w : R248Word (path n)) where
  mul : Aug (n+2) → Aug (n+2) → Aug (n+2)
  oneLeft : ∀ x, mul (unitAug _) x = x
  oneRight : ∀ x, mul x (unitAug _) = x
  addLeft : ∀ x y z, mul (addAug x y) z = addAug (mul x z) (mul y z)
  addRight : ∀ x y z, mul x (addAug y z) = addAug (mul x y) (mul x z)
  multi : ∀ x y, actualNorm o w (mul x y) = actualNorm o w x * actualNorm o w y

theorem transfer {n} (o : OmegaNode TreeN.zero) (w : R248Word (path n))
    (h : mulM (had (n := n+2)) had = eyeM (r249P (path n))) (c : ActualComposition o w) :
    Nonempty (Composition (n+1) (r249M (path n))) := by
  let q := r249P (path n)
  have hq : q ≠ 𝟘 := omegaNoteArity_ne_zero (TreeN.succ (path n))
  let m := fun x y => fromAug q (c.mul (toAug h x) (toAug h y))
  have hm : ∀ x y, toAug h (m x y) = c.mul (toAug h x) (toAug h y) := fun x y => right_inverse hq h _
  have inj : ∀ {x y}, toAug h x = toAug h y → x=y := fun e => by
    have ee := congrArg (fromAug q) e
    simpa only [left_inverse hq h] using ee
  refine ⟨⟨m,?_,?_,?_,?_,?_⟩⟩
  · intro x
    apply inj
    rw [hm,to_unit,c.oneLeft]
  · intro x
    apply inj
    rw [hm,to_unit,c.oneRight]
  · intro x y z
    apply inj
    rw [hm,to_add,c.addLeft,to_add,hm,hm]
  · intro x y z
    apply inj
    rw [hm,to_add,c.addRight,to_add,hm,hm]
  · intro x y
    apply TreeR.ofQ_injective
    rw [TreeR.ofQ_mul,← actual_chart_norm o w h,← actual_chart_norm o w h,← actual_chart_norm o w h,hm]
    exact c.multi _ _

theorem actual_four_no_composition (o : OmegaNode TreeN.zero) (w : R248Word (path 2)) :
    ¬ Nonempty (ActualComposition o w) := by
  intro ⟨c⟩
  apply no_four
  exact transfer o w had4_orth c

theorem actual_eight_no_composition (o : OmegaNode TreeN.zero) (w : R248Word (path 6)) :
    ¬ Nonempty (ActualComposition o w) := by
  intro ⟨c⟩
  apply no_eight
  exact transfer o w had8_orth c
end LocalStar.CNNA27
