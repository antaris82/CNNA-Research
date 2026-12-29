import AnglePair

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.JointStep CNNA.SixArmBudget CNNA.HeldTurns CNNA.HeldBudget
open CNNA.D2AnglePair

namespace CNNA.D2AngleGlobal

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "G" => r173RotationUnit
local notation "M" => r173RotationMul
local notation "U" => r173RotationOne
local notation "D" => r173RotationNorm
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "L" => TreeN.PathLE
local notation "P" => TreeN.PathLT

def term (a x y : F) : F := (a+a)*(y*y) + -(x*y+x*y)

def qform (a : F) (y : TreeN → F) : TreeN → F
    | [] => 𝟘
    | _::n => qform a y n + term a (y n) (y (s n))

theorem ground_step (a p q r x y Q : F) (hp : 𝟘 < p) (hq : 𝟘 ≤ q)
        (hrec : r+p=(a+a)*q) (hprev : q*(x*x) ≤ p*Q) :
        r*(y*y) ≤ q*(Q+term a x y) := by
    have hr : r = (a+a)*q + -p := by
      have he := congrArg (fun t : F => t + -p) hrec
      rwa [add_assoc,add_neg_cancel,add_zero] at he
    let A := PE.var o
    let B := PE.var (s o)
    let C₀ := PE.var (s (s o))
    let X := PE.var (s (s (s o)))
    let Y := PE.var (s (s (s (s o))))
    have he : q*(q*(x*x)) + p*(q*term a x y) =
        (q*x + -(p*y))*(q*x + -(p*y)) + p*(r*(y*y)) := by
      rw [hr]
      unfold term
      exact polyCheck_sound (lookup [a,p,q,x,y]) (show polyCheck
        (C₀*(C₀*(X*X)) + B*(C₀*((A+A)*(Y*Y) + -(X*Y+X*Y))))
        ((C₀*X + -(B*Y))*(C₀*X + -(B*Y)) + B*(((A+A)*C₀ + -B)*(Y*Y))) = true from by decide +kernel)
    have h₁ := TreeR.mul_le_mul_of_nonneg_left hq hprev
    have h₂ := TreeR.add_le_add_right (p*(q*term a x y)) h₁
    rw [he,mul_left_comm q p,← left_distrib,← left_distrib] at h₂
    have h₃ := TreeR.add_le_add_right (p*(r*(y*y))) (c109_mul_self_nonneg (q*x + -(p*y)))
    rw [zero_add] at h₃
    have h₄ := TreeR.le_trans h₃ h₂
    apply TreeR.le_of_not_lt
    intro hlt
    exact TreeR.not_lt_of_le h₄ (TreeR.mul_lt_mul_of_pos_left hp hlt)

theorem ground_prefix (a : F) (q y : TreeN → F) (hy0 : y o = 𝟘) (hq0 : q o = 𝟘)
        (hrec : ∀ j, q (s (s j))+q j=(a+a)*q (s j)) (n : TreeN)
        (hp : ∀ j, P o j → L j n → 𝟘 < q j) :
        q (s n)*(y n*y n) ≤ q n*qform a y n := by
    induction n with
    | nil =>
      change q (s o)*(y o*y o) ≤ q o*𝟘
      rw [hy0,hq0,zero_mul,mul_zero]
      exact TreeR.le_refl _
    | cons h n ih =>
      cases h
      cases n with
      | nil =>
        have he := hrec o
        rw [hq0,add_zero] at he
        change q (s (s o))*(y (s o)*y (s o)) ≤ q (s o)*(𝟘+term a (y o) (y (s o)))
        rw [he,hy0,zero_add,term,zero_mul,zero_add,neg_zero,add_zero,mul_comm (a+a) (q (s o)),mul_assoc]
        exact TreeR.le_refl _
      | cons d n =>
        cases d
        have hp' : ∀ j, P o j → L j (s n) → 𝟘 < q j :=
          fun j hj hj' => hp j hj (TreeN.le_trans hj' (TreeN.le_of_lt (TreeN.lt_succ_self _)))
        have hv := ih hp'
        have h₀ := hp (s n) (TreeN.zero_lt_succ n) (TreeN.le_of_lt (TreeN.lt_succ_self _))
        have h₁ := hp (s (s n)) (TreeN.zero_lt_succ _) (TreeN.le_refl _)
        exact ground_step a _ _ _ _ _ _ h₀ (TreeR.le_of_lt h₁) (hrec (s n)) hv

theorem ground_nonneg (a : F) (q y : TreeN → F) (n : TreeN)
        (hy0 : y o=𝟘) (hyn : y n=𝟘) (hq0 : q o=𝟘)
        (hrec : ∀ j, q (s (s j))+q j=(a+a)*q (s j))
        (hp : ∀ j, P o j → P j n → 𝟘 < q j) (hn : 𝟘 ≤ q n) :
        𝟘 ≤ qform a y n := by
    cases n with
    | nil => exact TreeR.le_refl _
    | cons h n =>
      cases h
      cases n with
      | nil =>
        change y (s o)=𝟘 at hyn
        change 𝟘≤𝟘+term a (y o) (y (s o))
        rw [hy0,hyn,term]
        simp only [mul_zero,neg_zero,add_zero]
        exact TreeR.le_refl _
      | cons d n =>
        cases d
        have hp' : ∀ j, P o j → L j (s n) → 𝟘 < q j :=
          fun j hj hj' => hp j hj (TreeN.lt_of_le_of_lt hj' (TreeN.lt_succ_self _))
        have hv := ground_prefix a q y hy0 hq0 hrec (s n) hp'
        have h₀ := hp (s n) (TreeN.zero_lt_succ n) (TreeN.lt_succ_self _)
        have h₁ := TreeR.le_trans (c109_mul_nonneg hn (c109_mul_self_nonneg _)) hv
        change y (s (s n))=𝟘 at hyn
        change 𝟘≤qform a y (s n)+term a (y (s n)) (y (s (s n)))
        rw [hyn,term]
        simp only [mul_zero,neg_zero,add_zero]
        apply TreeR.le_of_not_lt
        intro hlt
        have ht := TreeR.mul_lt_mul_of_pos_left h₀ hlt
        rw [mul_zero] at ht
        exact TreeR.not_lt_of_le h₁ ht

def dot (x y : C) : F := x.1*y.1+x.2*y.2
def boundary (t y : C) : F := dot t y+dot t y
def vterm (a : F) (x y : C) : F := term a x.1 y.1+term a x.2 y.2

private def pMul (x y : PE × PE) : PE × PE :=
    (x.1*y.1 + -(x.2*y.2),x.2*y.1+x.1*y.2)
private def pSub (x y : PE × PE) : PE × PE := (x.1 + -y.1,x.2 + -y.2)
private def pDot (x y : PE × PE) : PE := x.1*y.1+x.2*y.2
private def pB (x y : PE × PE) : PE := pDot x y+pDot x y
private def pChord (x : PE × PE) : PE := pDot (pSub (PE.one,PE.zero) x) (pSub (PE.one,PE.zero) x)
private def pTerm (a x y : PE) : PE := (a+a)*(y*y) + -(x*y+x*y)
private def pVT (a : PE) (x y : PE × PE) : PE := pTerm a x.1 y.1+pTerm a x.2 y.2

theorem local_balance (w v z t : C) (hw : G w) (hv : G v) (hz : G z) :
        chord v + boundary (M w t) (csub z t) =
          chord w + vterm w.1 (csub z t) (csub (M v z) (M w t)) +
          boundary (M w (M w t)) (csub (M v z) (M w t)) := by
    let W : PE × PE := (PE.var o,PE.var (s o))
    let V : PE × PE := (PE.var (s (s o)),PE.var (s (s (s o))))
    let Z : PE × PE := (PE.var (s (s (s (s o)))),PE.var (s (s (s (s (s o))))))
    let T : PE × PE := (PE.var (s (s (s (s (s (s o)))))),PE.var (s (s (s (s (s (s (s o))))))))
    let Y := pSub (pMul V Z) (pMul W T)
    have he : chord v + boundary (M w t) (csub z t) =
          chord w + vterm w.1 (csub z t) (csub (M v z) (M w t)) +
          boundary (M w (M w t)) (csub (M v z) (M w t)) +
          (D w + -𝟙)*(boundary t (M v z) + -𝟙) +
          (D v + -𝟙)*(𝟙 + -((w.1+w.1)*D z)) +
          (D z + -𝟙)*((v.1+v.1) + -(w.1+w.1)) := by
      exact polyCheck_sound (lookup [w.1,w.2,v.1,v.2,z.1,z.2,t.1,t.2]) (show polyCheck
        (pChord V + pB (pMul W T) (pSub Z T))
        (pChord W + pVT W.1 (pSub Z T) Y + pB (pMul W (pMul W T)) Y +
         (pDot W W + -PE.one)*(pB T (pMul V Z) + -PE.one) +
         (pDot V V + -PE.one)*(PE.one + -((W.1+W.1)*pDot Z Z)) +
         (pDot Z Z + -PE.one)*((V.1+V.1) + -(W.1+W.1))) = true from by decide +kernel)
    rw [show D w=𝟙 from hw,show D v=𝟙 from hv,show D z=𝟙 from hz] at he
    simp only [add_neg_cancel,zero_mul,add_zero] at he
    exact he

def ref (w : C) (n : TreeN) : C := desired U (fun _ => w) n

def diff (w : C) (v : TreeN → C) (n : TreeN) : C := csub (desired U v n) (ref w n)

def flux (w : C) (v : TreeN → C) (n : TreeN) : F := boundary (ref w (s n)) (diff w v n)

theorem ref_step (w : C) (n : TreeN) : ref w (s n) = M w (ref w n) := rfl

theorem diff_zero (w : C) (v : TreeN → C) : diff w v o = (𝟘,𝟘) := by
    apply Prod.ext
    · change 𝟙 + -𝟙 = (𝟘:F)
      rw [add_neg_cancel]
    · change 𝟘 + -𝟘 = (𝟘:F)
      rw [add_neg_cancel]

theorem boundary_zero (t : C) : boundary t (𝟘,𝟘) = 𝟘 := by
    unfold boundary dot
    simp only [mul_zero,add_zero]

theorem cost_balance (w : C) (v : TreeN → C) (hw : G w) (hv : ∀ j, G (v j)) (n : TreeN) :
        chordSum U v n = chordSum U (fun _ => w) n +
          qform w.1 (fun j => (diff w v j).1) n +
          qform w.1 (fun j => (diff w v j).2) n + flux w v n := by
    induction n with
    | nil =>
      change 𝟘 = 𝟘+𝟘+𝟘+boundary (ref w (s o)) (diff w v o)
      rw [diff_zero,boundary_zero,add_zero,add_zero,add_zero]
    | cons h n ih =>
      cases h
      have hz : G (desired U v n) := by
        unfold r173RotationUnit
        rw [desired_norm U v hv]
        exact r173Rotation_one_unit
      have he := local_balance w (v n) (desired U v n) (ref w n) hw (hv n) hz
      change chord (v n)+flux w v n = chord w+
        vterm w.1 (diff w v n) (diff w v (s n))+flux w v (s n) at he
      change chord (v n)+chordSum U v n = chord w+chordSum U (fun _ => w) n +
        (qform w.1 (fun j => (diff w v j).1) n + term w.1 (diff w v n).1 (diff w v (s n)).1) +
        (qform w.1 (fun j => (diff w v j).2) n + term w.1 (diff w v n).2 (diff w v (s n)).2) + flux w v (s n)
      rw [ih]
      let A := PE.var o
      let B := PE.var (s o)
      let C₀ := PE.var (s (s o))
      let D₀ := PE.var (s (s (s o)))
      let E := PE.var (s (s (s (s o))))
      have hr : chord (v n)+(chordSum U (fun _ => w) n+
          qform w.1 (fun j => (diff w v j).1) n + qform w.1 (fun j => (diff w v j).2) n + flux w v n) =
          (chord (v n)+flux w v n)+(chordSum U (fun _ => w) n+
          qform w.1 (fun j => (diff w v j).1) n + qform w.1 (fun j => (diff w v j).2) n) :=
        polyCheck_sound (lookup [chord (v n),chordSum U (fun _ => w) n,
          qform w.1 (fun j => (diff w v j).1) n,qform w.1 (fun j => (diff w v j).2) n,flux w v n])
          (show polyCheck (A+(B+C₀+D₀+E)) ((A+E)+(B+C₀+D₀)) = true from by decide +kernel)
      rw [hr,he,vterm]
      let X := PE.var (s (s (s (s (s o)))))
      let Y := PE.var (s (s (s (s (s (s o))))))
      exact polyCheck_sound (lookup [chord w,chordSum U (fun _ => w) n,
        qform w.1 (fun j => (diff w v j).1) n,qform w.1 (fun j => (diff w v j).2) n,
        flux w v (s n),term w.1 (diff w v n).1 (diff w v (s n)).1,
        term w.1 (diff w v n).2 (diff w v (s n)).2])
        (show polyCheck ((A+(X+Y)+E)+(B+C₀+D₀)) (A+B+(C₀+X)+(D₀+Y)+E) = true from by decide +kernel)

theorem ref_recurrence (w : C) (hw : G w) (j : TreeN) :
        (ref w (s (s j))).2+(ref w j).2 = (w.1+w.1)*(ref w (s j)).2 := by
    let t := ref w j
    let A := PE.var o
    let B := PE.var (s o)
    let X := PE.var (s (s o))
    let Y := PE.var (s (s (s o)))
    have he : (M w (M w t)).2+t.2 = (w.1+w.1)*(M w t).2+(𝟙 + -D w)*t.2 :=
      polyCheck_sound (lookup [w.1,w.2,t.1,t.2]) (show polyCheck
        (B*(A*X + -(B*Y)) + A*(B*X+A*Y)+Y)
        ((A+A)*(B*X+A*Y)+(PE.one + -(A*A+B*B))*Y) = true from by decide +kernel)
    rw [show D w=𝟙 from hw,add_neg_cancel,zero_mul,add_zero] at he
    exact he

def ground (i : Bool) (w : C) (j : TreeN) : F := if i then (ref w j).2 else -(ref w j).2

theorem ground_zero (i : Bool) (w : C) : ground i w o = 𝟘 := by
    cases i
    · change -(𝟘:F)=𝟘
      rw [neg_zero]
    · rfl

theorem ground_rec (i : Bool) (w : C) (hw : G w) (j : TreeN) :
        ground i w (s (s j))+ground i w j=(w.1+w.1)*ground i w (s j) := by
    cases i
    · change -(ref w (s (s j))).2 + -(ref w j).2 = (w.1+w.1)*(-(ref w (s j)).2)
      rw [← neg_add,ref_recurrence w hw j,mul_neg]
    · exact ref_recurrence w hw j

def ShortArc (w : C) (n : TreeN) : Prop := ∃ i : Bool, 𝟘 ≤ ground i w n ∧
        ∀ j, P o j → P j n → 𝟘 < ground i w j

theorem diff_end (w : C) (v : TreeN → C) (n : TreeN) (he : desired U v n = ref w n) : diff w v n = (𝟘,𝟘) := by
    unfold diff
    rw [he]
    apply Prod.ext
    · change (ref w n).1 + -(ref w n).1 = (𝟘:F)
      rw [add_neg_cancel]
    · change (ref w n).2 + -(ref w n).2 = (𝟘:F)
      rw [add_neg_cancel]

theorem global_min (w : C) (v : TreeN → C) (n : TreeN) (hw : G w) (hv : ∀ j, G (v j))
        (hs : ShortArc w n) (he : desired U v n = ref w n) :
        chordSum U (fun _ => w) n ≤ chordSum U v n := by
    obtain ⟨i,hn,hp⟩ := hs
    have h₀ := diff_zero w v
    have h₁ := diff_end w v n he
    have hx := ground_nonneg w.1 (ground i w) (fun j => (diff w v j).1) n
        (congrArg Prod.fst h₀) (congrArg Prod.fst h₁) (ground_zero i w) (ground_rec i w hw) hp hn
    have hy := ground_nonneg w.1 (ground i w) (fun j => (diff w v j).2) n
        (congrArg Prod.snd h₀) (congrArg Prod.snd h₁) (ground_zero i w) (ground_rec i w hw) hp hn
    have hf : flux w v n=𝟘 := by unfold flux; rw [h₁,boundary_zero]
    rw [cost_balance w v hw hv n,hf,add_zero]
    have h := TreeR.add_le_add_left (chordSum U (fun _ => w) n) (c109_add_nonneg hx hy)
    rwa [add_zero,← add_assoc] at h

theorem chord_sum_nonneg (v : TreeN → C) (n : TreeN) : 𝟘 ≤ chordSum U v n := by
    induction n with
    | nil => exact TreeR.le_refl _
    | cons h n ih =>
      cases h
      exact c109_add_nonneg (chord_nonneg (v n)) ih

theorem chord_sum_one (n : TreeN) : chordSum U (fun _ => U) n=𝟘 := by
    induction n with
    | nil => rfl
    | cons h n ih =>
      cases h
      change chord U+chordSum U (fun _ => U) n=𝟘
      rw [ih,add_zero,chord,r173RotationNorm]
      change (𝟙 + -𝟙)*(𝟙 + -𝟙)+(𝟘 + -𝟘)*(𝟘 + -𝟘)=(𝟘:F)
      rw [add_neg_cancel,add_neg_cancel,zero_mul,add_zero]

theorem global_min_or_one (w : C) (v : TreeN → C) (n : TreeN) (hw : G w) (hv : ∀ j, G (v j))
        (hs : w=U ∨ ShortArc w n) (he : desired U v n = ref w n) :
        chordSum U (fun _ => w) n ≤ chordSum U v n := by
    rcases hs with h|h
    · rw [h,chord_sum_one]
      exact chord_sum_nonneg v n
    · exact global_min w v n hw hv h he

def turns (u : C) (v : TreeN → C) (j : TreeN) : C := M u (v j)

theorem turns_unit (u : C) (v : TreeN → C) (hu : G u) (hv : ∀ j, G (v j)) (j : TreeN) : G (turns u v j) :=
    r173Rotation_mul_unit _ _ hu (hv j)

theorem turns_chords (u : C) (v : TreeN → C) (hu : G u) (n : TreeN) :
        chordSum u (turns u v) n=chordSum U v n := by
    induction n with
    | nil => rfl
    | cons h n ih =>
      cases h
      change D (csub u (M u (v n)))+chordSum u (turns u v) n = chord (v n)+chordSum U v n
      rw [common_chord u (v n) hu,ih]

theorem turns_desired (u x : C) (v : TreeN → C) (n : TreeN) :
        desired x (turns u v) n = M (ref u n) (M (desired U v n) x) := by
    induction n with
    | nil =>
      change x=M U (M U x)
      rw [r173Rotation_mul_comm U (M U x),r173Rotation_mul_one,r173Rotation_mul_comm U x,r173Rotation_mul_one]
    | cons h n ih =>
      cases h
      change M (M u (v n)) (desired x (turns u v) n) = M (M u (ref u n)) (M (M (v n) (desired U v n)) x)
      rw [ih,← r173Rotation_mul_assoc (ref u n) (desired U v n) x,
          ← r173Rotation_mul_assoc (M u (v n)) (M (ref u n) (desired U v n)) x,
          c106_mul_four u (v n) (ref u n) (desired U v n),r173Rotation_mul_assoc (M u (ref u n))]

theorem bank_global_min (p : OmegaNode o) (c : CNNA.SixArm.Site) (b : TreeN) (u x w : C) (v : TreeN → C) (n : TreeN)
        (hu : G u) (hw : G w) (hv : ∀ j, G (v j)) (hs : w=U ∨ ShortArc w n) (he : desired U v n = ref w n) :
        let t := turns u (fun _ => w)
        let a := turns u v
        CNNA.SixArm.bank p c (CNNA.SixArm.path p c b u (prepare p c b u x a n) n) =
          CNNA.SixArm.bank p c (CNNA.SixArm.path p c b u (prepare p c b u x t n) n) ∧
        inputPrefix (CNNA.SixArm.inlet p c (prepare p c b u x t n)) n ≤
          inputPrefix (CNNA.SixArm.inlet p c (prepare p c b u x a n)) n := by
    dsimp only
    constructor
    · rw [bank_reaches p c b u x _ _ _ hu (TreeN.le_refl _),
          bank_reaches p c b u x _ _ _ hu (TreeN.le_refl _),turns_desired u x v n,
          turns_desired u x (fun _ => w) n,he]
      rfl
    · have h₁ := CNNA.HeldRefinement.actual_cost_split p c b u x (turns u (fun _ => w)) n hu (turns_unit u _ hu (fun _ => hw))
      have h₂ := CNNA.HeldRefinement.actual_cost_split p c b u x (turns u v) n hu (turns_unit u v hu hv)
      dsimp only at h₁ h₂
      rw [h₁,h₂]
      apply TreeR.add_le_add_left
      have h₃ := global_min_or_one w v n hw hv hs he
      rw [← turns_chords u (fun _ => w) hu n,← turns_chords u v hu n] at h₃
      have h₄ := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt (native_outlet_amplitude_pos b)) h₃
      have h₅ := TreeR.mul_le_mul_of_nonneg_left (CNNA.HeldRefinement.recip_nonneg b) h₄
      have h₆ := TreeR.mul_le_mul_of_nonneg_left (norm_nonneg x) h₅
      rw [mul_comm (D x),mul_comm (D x)] at h₆
      exact h₆

theorem uniform_chords (w : C) (n : TreeN) : chordSum U (fun _ => w) n=natR n*chord w := by
    induction n with
    | nil =>
      change 𝟘=natR o*chord w
      rw [show (natR o:F)=𝟘 from ofQ_zero,zero_mul]
    | cons h n ih =>
      cases h
      change chord w+chordSum U (fun _ => w) n=natR (s n)*chord w
      rw [ih,HeldBudget.count_succ,right_distrib,one_mul]

theorem actual_uniform_cost (p : OmegaNode o) (c : CNNA.SixArm.Site) (b : TreeN) (u x w : C) (n : TreeN)
        (hu : G u) (hw : G w) :
        let t := turns u (fun _ => w)
        (cl104Beta b*cl104Beta b)*inputPrefix (CNNA.SixArm.inlet p c (prepare p c b u x t n)) n =
          (natR n*baseCost b+cl104A b*(natR n*chord w))*D x := by
    dsimp only
    have h := actual_budget p c b u x (turns u (fun _ => w)) n hu (turns_unit u _ hu (fun _ => hw))
    dsimp only at h
    rw [turns_chords u (fun _ => w) hu n,uniform_chords] at h
    exact h

theorem bank_minimum_with_value (p : OmegaNode o) (c : CNNA.SixArm.Site) (b : TreeN) (u x w : C) (v : TreeN → C) (n : TreeN)
        (hu : G u) (hw : G w) (hv : ∀ j, G (v j)) (hs : w=U ∨ ShortArc w n) (he : desired U v n = ref w n) :
        let t := turns u (fun _ => w)
        let a := turns u v
        CNNA.SixArm.bank p c (CNNA.SixArm.path p c b u (prepare p c b u x a n) n) =
          CNNA.SixArm.bank p c (CNNA.SixArm.path p c b u (prepare p c b u x t n) n) ∧
        inputPrefix (CNNA.SixArm.inlet p c (prepare p c b u x t n)) n ≤
          inputPrefix (CNNA.SixArm.inlet p c (prepare p c b u x a n)) n ∧
        (cl104Beta b*cl104Beta b)*inputPrefix (CNNA.SixArm.inlet p c (prepare p c b u x t n)) n =
          (natR n*baseCost b+cl104A b*(natR n*((𝟙+𝟙) + -((𝟙+𝟙)*w.1))))*D x := by
    dsimp only
    have hh := bank_global_min p c b u x w v n hu hw hv hs he
    refine ⟨hh.1,hh.2,?_⟩
    rw [← chord_linear w hw]
    exact actual_uniform_cost p c b u x w n hu hw

end CNNA.D2AngleGlobal
