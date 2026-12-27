import Phase3_0269.SixArmBudget
import Phase3_0269.RealProtectedDecision

namespace CNNA.SixArmDecision

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit CNNA.JointStep
open CNNA.SixArmBudget CNNA.RealProtectedDecision
open ListOps

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "D" => r173RotationNorm
local notation "M" => r173RotationMul
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "NK" => OmegaHaarNamedEnergyCauchy
local notation "J" => omegaHaarNamedEnergy_class
local notation "R" => nativeOutletSurvival
local notation "E" => (fun k => (ofQ (eps k) : F))
local infix:50 " ≤ₚ " => TreeN.PathLE

private theorem le_add_nonneg (a : F) {b : F} (h : 𝟘 ≤ b) : a ≤ a+b := by
    have hh := TreeR.add_le_add_left a h
    rw [add_zero] at hh
    exact hh

private theorem zero_le_sub {a b : F} (h : a ≤ b) : 𝟘 ≤ b + -a :=
    (TreeR.nonneg_iff _).2 h

private theorem cancel_le_right {a b k : F} (h : a+k ≤ b+k) : a ≤ b := by
    have hh := TreeR.add_le_add_right (-k) h
    rw [add_assoc,add_neg_cancel,add_zero,add_assoc,add_neg_cancel,add_zero] at hh
    exact hh

def reserve (b : TreeN) (u : C) (w : State) (I : F) (n : TreeN) : F :=
    D (run b u w n).x + (I + -inputPrefix w.inlet n)

def ledger (b : TreeN) (u : C) (hu : r173RotationUnit u) (w : State)
        (I : F) (hI : ∀ n, inputPrefix w.inlet n ≤ I) :
        RealProtectedDecision.Ledger (D w.x+I) where
    left := book plus b u w
    right := book minus b u w
    rest := reserve b u w I
    balance := by
        intro n
        unfold reserve
        rw [← add_assoc,add_comm (book plus b u w n+book minus b u w n) _,
            prefix_balance b u hu w n,add_assoc,add_left_comm (inputPrefix w.inlet n),add_neg_cancel,add_zero]
    nonnegativeRest := fun n => c109_add_nonneg (norm_nonneg _) (zero_le_sub (hI n))
    keepL := fun n => grow b u w plus plus_nonneg n
    keepR := fun n => grow b u w minus minus_nonneg n

def omegaLedger (p : N) (c : SixArm.Site) (b : TreeN) (u : C) (hu : r173RotationUnit u)
        (x : V p) (I : F) (hI : ∀ n, inputPrefix (SixArm.inlet p c x) n ≤ I) :
        RealProtectedDecision.Ledger (D (SixArm.bank p c x)+I) :=
    ledger b u hu (SixArm.read p c x) I hI

theorem omega_ledger_reads (p : N) (c : SixArm.Site) (b : TreeN) (u : C) (hu : r173RotationUnit u)
        (x : V p) (I : F) (hI : ∀ n, inputPrefix (SixArm.inlet p c x) n ≤ I) (n : TreeN) :
        let l := omegaLedger p c b u hu x I hI
        l.left n = SixArm.score p c b u plus x n ∧
        l.right n = SixArm.score p c b u minus x n ∧
        l.rest n = D (SixArm.bank p c (SixArm.path p c b u x n)) +
            (I + -inputPrefix (SixArm.inlet p c x) n) := by
    intro l
    refine ⟨(SixArm.score_eq p c b u hu plus x n).symm,
        (SixArm.score_eq p c b u hu minus x n).symm,?_⟩
    change D (run b u (SixArm.read p c x) n).x + _ = D (SixArm.read p c (SixArm.path p c b u x n)).x + _
    rw [SixArm.read_path p c b u hu]
    rfl

theorem prefix_concat (a : Stream) (n k : TreeN) :
        inputPrefix a (n+k) = inputPrefix (fun j => a (n+j)) k + inputPrefix a n := by
    induction k with
    | nil =>
        change inputPrefix a (n+o) = 𝟘 + inputPrefix a n
        rw [TreeN.add_zero,zero_add]
    | cons d k ih =>
        cases d
        change inputPrefix a (n+s k) = (D (a (n+k)) + inputPrefix (fun j => a (n+j)) k) + inputPrefix a n
        rw [TreeN.add_succ]
        change D (a (n+k)) + inputPrefix a (n+k) = _
        rw [ih,add_assoc]

theorem prefix_mono (a : Stream) {n m : TreeN} (h : n ≤ₚ m) :
        inputPrefix a n ≤ inputPrefix a m := by
    obtain ⟨k,hk⟩ := TreeN.exists_of_le h
    rw [hk,prefix_concat,add_comm]
    exact le_add_nonneg _ (input_nonneg _ _)

theorem shifted_budget (p : N) (c : SixArm.Site) (x : V p) (n m : TreeN) :
        inputPrefix (fun j => SixArm.inlet p c x (n+j)) m ≤ B p x x := by
    have h := incoming_budget p c x (n+m)
    rw [prefix_concat] at h
    exact TreeR.le_trans (le_add_nonneg _ (input_nonneg _ _)) h

section Tail
local notation "P" => omegaHaarCompletion_reminimize
local notation "A" => omegaHaarCompletion_add
local notation "Z" => omegaHaarCompletion_zero
local notation "W" => (fun p v b c j => ffBufferMode p v b (ffBufferWord b c j))

private theorem fixed_front (p v : N) (b : TreeN) (c d : Child (r248Arity b))
        (hc : c.idx ≠ d.idx) (l j : TreeN) (hj : l ≤ₚ j) :
        ffWindowTail p v b c d l (W p v b c j) = W p v b c j ∧
        ffWindowTail p v b c d l (W p v b d j) = W p v b d j := by
    let a := ffTailArm v b c l
    let e := ffTailArm v b d l
    have ha := ff_window_front_contains p v b c l j hj
    have he := ff_window_front_contains p v b d l j hj
    have h₁ := omegaHaarCompletion_reminimize_disjoint_zero p e a (W p v b c j)
        (ff_tail_arms_disjoint v b b d c (Ne.symm hc) l l)
    have h₂ := omegaHaarCompletion_reminimize_disjoint_zero p a e (W p v b d j)
        (ff_tail_arms_disjoint v b b c d hc l l)
    change P p e (P p a (W p v b c j)) = Z p at h₁
    change P p a (P p e (W p v b d j)) = Z p at h₂
    rw [ha] at h₁
    rw [he] at h₂
    constructor
    · change A p (P p a (W p v b c j)) (A p (P p e (W p v b c j)) (Z p)) = _
      rw [omegaHaarCompletion_add_zero,ha,h₁,omegaHaarCompletion_add_zero]
    · change A p (P p a (W p v b d j)) (A p (P p e (W p v b d j)) (Z p)) = _
      rw [omegaHaarCompletion_add_zero,he,h₂]
      exact (omegaHaarCompletion_add_comm p _ _).trans (omegaHaarCompletion_add_zero p _)

def tailProjection (p : N) (c : SixArm.Site) (x : V p) (l : TreeN) : V p :=
    ffWindowTail p c.g.first.node c.g.first.arity c.g.first.inlet c.g.secondIn l x

theorem tail_keeps_incoming (p : N) (c : SixArm.Site) (x : V p) (l : TreeN) :
        (fun j => SixArm.inlet p c (tailProjection p c x l) (s l+j)) =
        (fun j => SixArm.inlet p c x (s l+j)) := by
    funext j
    rw [TreeN.succ_add]
    let g := c.g.first
    let A₁ := ffTailArm g.node g.arity g.inlet l
    let A₂ := ffTailArm g.node g.arity c.g.secondIn l
    have h := fixed_front p g.node g.arity g.inlet c.g.secondIn c.g.inIn l (l+j) (TreeN.le_add l j)
    change (B p (ffLateralIn p g (l+j)) (p3dsLayerSum p [A₁,A₂] x),
        B p (ffLateralIn p c.g.second (l+j)) (p3dsLayerSum p [A₁,A₂] x)) = _
    rw [← p3ds_layer_selfAdjoint,← p3ds_layer_selfAdjoint]
    change (B p (ffWindowTail p g.node g.arity g.inlet c.g.secondIn l (W p g.node g.arity g.inlet (l+j))) x,
        B p (ffWindowTail p g.node g.arity g.inlet c.g.secondIn l (W p g.node g.arity c.g.secondIn (l+j))) x) = _
    rw [h.1,h.2]
    rfl

def inletMod (p : N) (X : NK p) (k : TreeN) := s (ffTailNamedModulus p X k)

theorem named_inlet_tail (p : N) (c : SixArm.Site) (X : NK p) (k m : TreeN) :
        inputPrefix (fun j => SixArm.inlet p c (J p X) (inletMod p X k+j)) m ≤ E k := by
    let n := ffTailNamedModulus p X k
    let g := c.g.first
    let x := tailProjection p c (J p X) n
    have h := shifted_budget p c x (s n) m
    unfold x at h
    rw [tail_keeps_incoming,omegaHaarCompletion_pair_self] at h
    exact TreeR.le_trans h (ff_tail_named_two_arms p X k g.z g.height g.side g.address
        g.arity g.arity g.inlet c.g.secondIn c.g.inIn n n (TreeN.le_refl _) (TreeN.le_refl _))

theorem prefix_after_mod (p : N) (c : SixArm.Site) (X : NK p) (k m : TreeN)
        (hm : inletMod p X k ≤ₚ m) :
        inputPrefix (SixArm.inlet p c (J p X)) m ≤ inputPrefix (SixArm.inlet p c (J p X)) (inletMod p X k) + E k := by
    obtain ⟨j,hj⟩ := TreeN.exists_of_le hm
    rw [hj,prefix_concat,add_comm]
    exact TreeR.add_le_add_left _ (named_inlet_tail p c X k j)

theorem inlet_cauchy (p : N) (c : SixArm.Site) (X : NK p) :
        RCauchyMod (inputPrefix (SixArm.inlet p c (J p X))) (inletMod p X) := by
    intro k i j hi hj
    exact TreeR.le_trans (prefix_after_mod p c X k i hi) (TreeR.add_le_add_right _ (prefix_mono _ hj))
end Tail

abbrev Seq := CSeq QStar
abbrev PairName := Seq × Seq

def val (z : PairName) : C := (mkR z.1,mkR z.2)
def normName (z : PairName) : Seq :=
    addSeq (mulSeq z.1 z.1) (mulSeq z.2 z.2)

theorem norm_name_eq (z : PairName) : mkR (normName z) = D (val z) := rfl

theorem pair_name_exists (z : C) : ∃ v, val v = z := by
    obtain ⟨v,hv⟩ := TreeR.exists_rep z.1
    obtain ⟨w,hw⟩ := TreeR.exists_rep z.2
    exact ⟨(v,w), Prod.ext hv hw⟩

def modeName (p : N) (g : FFLateralSite) (X : NK p) (e : Child (r248Arity g.arity)) (j : TreeN) : Seq :=
    ffNamedPairScalar p (ffNamedBlock p g.node g.arity (ffBufferWord g.arity e j)) X

def inputName (p : N) (c : SixArm.Site) (X : NK p) : TreeN → PairName
    | [] => (modeName p c.g.first X c.g.first.out o,modeName p c.g.second X c.g.second.out o)
    | _::j => (modeName p c.g.first X c.g.first.inlet j,modeName p c.g.second X c.g.second.inlet j)

theorem input_name_eq (p : N) (c : SixArm.Site) (X : NK p) (j : TreeN) :
        val (inputName p c X j) = SixArm.inlet p c (J p X) j := by
    cases j <;> rfl

def prefixName (a : TreeN → PairName) : TreeN → Seq
    | [] => constSeq 𝟘
    | _::j => addSeq (normName (a j)) (prefixName a j)

theorem prefix_name_eq (p : N) (c : SixArm.Site) (X : NK p) (j : TreeN) :
        mkR (prefixName (inputName p c X) j) = inputPrefix (SixArm.inlet p c (J p X)) j := by
    induction j with
    | nil => rfl
    | cons d j ih =>
        cases d
        change mkR (normName (inputName p c X j)) + mkR (prefixName (inputName p c X) j) =
            D (SixArm.inlet p c (J p X) j) + inputPrefix (SixArm.inlet p c (J p X)) j
        rw [norm_name_eq,input_name_eq,ih]

theorem limit_of_named_mod (f : TreeN → F) (z : TreeN → Seq) (h : ∀ i, mkR (z i) = f i)
        (m : TreeN → TreeN) (hc : RCauchyMod f m) : ∃ L, ConvergesTo f L := by
    have e : (fun i => mkR (z i)) = f := funext h
    rw [← e] at hc ⊢
    exact tower_limit ⟨z,m,hc⟩

theorem inlet_total_exists (p : N) (c : SixArm.Site) (x : V p) :
        ∃ I, ConvergesTo (inputPrefix (SixArm.inlet p c x)) I ∧
            ∀ n, inputPrefix (SixArm.inlet p c x) n ≤ I := by
    induction x using Quotient.ind with
    | _ X =>
        obtain ⟨I,hI⟩ := limit_of_named_mod _ _ (prefix_name_eq p c X) _ (inlet_cauchy p c X)
        have h := TreeR.lub_of_monotone_converges (f:=inputPrefix (SixArm.inlet p c (J p X)))
            (fun _ _ h => prefix_mono _ h) hI
        exact ⟨I,hI,fun n => h.1 _ ⟨n,rfl⟩⟩

theorem inlet_total_modulus (p : N) (c : SixArm.Site) (X : NK p) (I : F)
        (hI : ConvergesTo (inputPrefix (SixArm.inlet p c (J p X))) I)
        (k : TreeN) : I ≤ inputPrefix (SixArm.inlet p c (J p X)) (inletMod p X k) + E k := by
    let a := SixArm.inlet p c (J p X)
    have h := TreeR.lub_of_monotone_converges (f:=inputPrefix a) (fun _ _ h => prefix_mono _ h) hI
    apply h.2
    rintro y ⟨j,rfl⟩
    exact TreeR.le_trans (prefix_mono a (TreeN.le_maxN_right (inletMod p X k) j))
        (prefix_after_mod p c X k _ (TreeN.le_maxN_left _ _))

def mulName (v w : PairName) : PairName :=
    (addSeq (mulSeq v.1 w.1) (negSeq (mulSeq v.2 w.2)),addSeq (mulSeq v.2 w.1) (mulSeq v.1 w.2))

def collisionName (r u x y : PairName) : PairName × PairName :=
    let a := mulName r (x.1,y.1)
    let d := mulName r (x.2,y.2)
    (mulName u (a.1,d.1),(a.2,d.2))

theorem collision_name_eq (b : TreeN) (r u x y : PairName) (hr : val r = rotor b) :
        (val (collisionName r u x y).1,val (collisionName r u x y).2) =
        collision b (val u) (val x,val y) := by
    unfold collision
    rw [← hr]
    rfl

def activeName (r u x : PairName) (a : TreeN → PairName) : TreeN → PairName
    | [] => x
    | _::n => (collisionName r u (activeName r u x a n) (a n)).1

def pulseName (r u x : PairName) (a : TreeN → PairName) (n : TreeN) : PairName :=
    (collisionName r u (activeName r u x a n) (a n)).2

def bankName (p : N) (c : SixArm.Site) (X : NK p) : PairName :=
    (modeName p c.g.first X c.k o,modeName p c.g.second X c.l o)

theorem bank_name_eq (p : N) (c : SixArm.Site) (X : NK p) :
        val (bankName p c X) = SixArm.bank p c (J p X) := rfl

theorem active_name_eq (p : N) (c : SixArm.Site) (X : NK p) (b : TreeN)
        (r v : PairName) (hr : val r = rotor b) (n : TreeN) :
        val (activeName r v (bankName p c X) (inputName p c X) n) =
            (run b (val v) (SixArm.read p c (J p X)) n).x := by
    let w := SixArm.read p c (J p X)
    induction n with
    | nil => exact bank_name_eq p c X
    | cons d n ih =>
        cases d
        have h := congrArg Prod.fst (collision_name_eq b r v
            (activeName r v (bankName p c X) (inputName p c X) n) (inputName p c X n) hr)
        dsimp only at h
        rw [ih,input_name_eq] at h
        change _ = (collision b (val v) ((run b (val v) w n).x,(run b (val v) w n).inlet o)).1
        rw [inlet_clock,TreeN.add_zero]
        exact h

theorem pulse_name_eq (p : N) (c : SixArm.Site) (X : NK p) (b : TreeN)
        (r v : PairName) (hr : val r = rotor b) (n : TreeN) :
        val (pulseName r v (bankName p c X) (inputName p c X) n) =
            pulse b (val v) (SixArm.read p c (J p X)) n := by
    let w := SixArm.read p c (J p X)
    have h := congrArg Prod.snd (collision_name_eq b r v
        (activeName r v (bankName p c X) (inputName p c X) n) (inputName p c X n) hr)
    dsimp only at h
    rw [active_name_eq p c X b r v hr,input_name_eq] at h
    change _ = (collision b (val v) ((run b (val v) w n).x,(run b (val v) w n).inlet o)).2
    rw [inlet_clock,TreeN.add_zero]
    exact h

def plusName (z : PairName) : Seq :=
    let a := addSeq z.1 z.2
    mulSeq (mulSeq a a) (constSeq (inv (𝟙 + 𝟙 : QStar)))

def minusName (z : PairName) : Seq :=
    let a := addSeq z.1 (negSeq z.2)
    mulSeq (mulSeq a a) (constSeq (inv (𝟙 + 𝟙 : QStar)))

theorem plus_name_eq (z : PairName) : mkR (plusName z) = plus (val z) := rfl
theorem minus_name_eq (z : PairName) : mkR (minusName z) = minus (val z) := rfl

def bookName (f : PairName → Seq) (r v x : PairName) (a : TreeN → PairName) : TreeN → Seq
    | [] => constSeq 𝟘
    | _::n => addSeq (f (pulseName r v x a n)) (bookName f r v x a n)

theorem book_name_eq (p : N) (c : SixArm.Site) (X : NK p) (b : TreeN)
        (r v : PairName) (hr : val r = rotor b)
        (f : C → F) (g : PairName → Seq) (hg : ∀ z, mkR (g z) = f (val z)) (n : TreeN) :
        mkR (bookName g r v (bankName p c X) (inputName p c X) n) =
            book f b (val v) (SixArm.read p c (J p X)) n := by
    induction n with
    | nil => rfl
    | cons d n ih =>
        cases d
        change mkR (g (pulseName r v (bankName p c X) (inputName p c X) n)) +
            mkR (bookName g r v (bankName p c X) (inputName p c X) n) =
            book f b (val v) (SixArm.read p c (J p X)) (s n)
        rw [book_succ,ih,hg,pulse_name_eq p c X b r v hr]

theorem split_collision (b : TreeN) (u x y z : C) :
        (collision b u (cadd x y,z)).1 =
        cadd (collision b u (x,czero)).1 (collision b u (y,z)).1 := by
    have e (a d q : F) : M (rotor b) (a+d,q) =
            cadd (M (rotor b) (a,𝟘)) (M (rotor b) (d,q)) := by
        have h : (a+d,q) = cadd (a,𝟘) (d,q) := by
            change (a+d,q) = (a+d,𝟘+q)
            rw [zero_add]
        rw [h,cmul_add]
    change M u ((M (rotor b) (x.1+y.1,z.1)).1,(M (rotor b) (x.2+y.2,z.2)).1) = _
    rw [e,e]
    exact cmul_add u (mix (rotor b) (x,czero)).1 (mix (rotor b) (y,z)).1

def driven (w : State) : State := ⟨czero,w.inlet,w.stored⟩

theorem split_active (b : TreeN) (u : C) (w : State) (n : TreeN) :
        (run b u w n).x =
        cadd (run b u (prepare w.x) n).x (run b u (driven w) n).x := by
    induction n with
    | nil =>
        change w.x = (w.x.1+𝟘,w.x.2+𝟘)
        rw [add_zero,add_zero]
    | cons d n ih =>
        cases d
        change (collision b u ((run b u w n).x,(run b u w n).inlet o)).1 =
            cadd (collision b u ((run b u (prepare w.x) n).x,(run b u (prepare w.x) n).inlet o)).1
              (collision b u ((run b u (driven w) n).x,(run b u (driven w) n).inlet o)).1
        rw [ih,split_collision,quiet_run b u _ (quiet_prepare w.x) n o,inlet_clock,inlet_clock]
        rfl

theorem active_budget (b : TreeN) (u : C) (hu : r173RotationUnit u) (w : State) (n : TreeN) :
        D (run b u w n).x ≤ D w.x + inputPrefix w.inlet n := by
    rw [← prefix_balance b u hu w n]
    exact le_add_nonneg _ (c109_add_nonneg (book_nonneg plus plus_nonneg b u w n)
        (book_nonneg minus minus_nonneg b u w n))

theorem quiet_power (b : TreeN) (u : C) (hu : r173RotationUnit u) (x : C) (n : TreeN) :
        D (run b u (prepare x) n).x = cl104Pow (R b) n * D x := by
    induction n with
    | nil => exact (one_mul _).symm
    | cons d n ih =>
        cases d
        have hn : D (creal (cl104A b)) = R b := by
            change cl104A b * cl104A b + 𝟘*𝟘 = _
            rw [zero_mul,add_zero]
            rfl
        change D (step b u (run b u (prepare x) n)).x = cl104Pow (R b) (s n) * D x
        rw [(clean_step b u _ (quiet_run b u _ (quiet_prepare x) n)).1,r173Rotation_norm_mul,
            r173Rotation_norm_mul,hn,hu,mul_one,ih,cl104_pow_succ,mul_assoc]

theorem active_bound_after (b : TreeN) (u : C) (hu : r173RotationUnit u) (w : State) (j n : TreeN) :
        D (run b u w (j+n)).x ≤ (𝟙+𝟙) * (cl104Pow (R b) n * D (run b u w j).x +
            inputPrefix (fun k => w.inlet (j+k)) n) := by
    let y := run b u w j
    let a := (run b u (prepare y.x) n).x
    let d := (run b u (driven y) n).x
    have hd := active_budget b u hu (driven y) n
    have hz : D (driven y).x = 𝟘 := by
        change 𝟘*𝟘+(𝟘 : F)*𝟘 = 𝟘
        rw [zero_mul,zero_add]
    have hi : (driven y).inlet = (fun k => w.inlet (j+k)) := funext (inlet_clock b u w j)
    rw [hz,zero_add,hi] at hd
    have h := le_add_nonneg (D (cadd a d)) (norm_nonneg (c106Diff a d))
    rw [c106_parallelogram] at h
    have ht : 𝟘 ≤ (𝟙+𝟙 : F) := c109_add_nonneg (TreeR.le_of_lt TreeR.zero_lt_one) (TreeR.le_of_lt TreeR.zero_lt_one)
    rw [run_concat,split_active b u (run b u w j)]
    exact TreeR.le_trans h (TreeR.mul_le_mul_of_nonneg_left ht (TreeR.add_le_add
        (show D a ≤ cl104Pow (R b) n * D y.x by unfold a; rw [quiet_power b u hu]; exact TreeR.le_refl _) hd))

def delay (b t k : TreeN) : TreeN :=
    archBound (natCast (twoPow (k+t)) * inv (cl104BetaSqQ b))

theorem delay_spec (b t k n : TreeN) (h : delay b t k ≤ₚ n) :
        𝟘 ≤ cl104Pow (R b) n ∧ cl104Pow (R b) n ≤ E (k+t) := by
    apply tail_dyadic
    have ht := cl104_beta_sq_pos b
    have hv := TOField.mul_le_mul_of_nonneg_right (TOField.le_of_lt ht)
        (TOField.le_trans (le_archBound (natCast (twoPow (k+t)) * inv (cl104BetaSqQ b))) (TOField.natCast_le h))
    rw [mul_assoc,inv_mul_cancel' (LocalStar.ne_zero_of_pos ht),mul_one] at hv
    exact hv

theorem delayed_mass (b t k n : TreeN) (h : delay b t k ≤ₚ n) (a : F) (ha : a ≤ natR t) :
        cl104Pow (R b) n * a ≤ E k := by
    obtain ⟨hp,hq⟩ := delay_spec b t k n h
    have hm := ofQ_le_ofQ (TOField.natCast_le (K:=QStar) (TreeN.le_of_lt (lt_twoPow t)))
    have hh := TreeR.mul_le_mul_of_nonneg_left hp (TreeR.le_trans ha hm)
    have h0 := ofQ_le_ofQ (TOField.natCast_nonneg (K:=QStar) (twoPow t))
    rw [ofQ_zero] at h0
    rw [mul_comm (cl104Pow (R b) n) (ofQ (natCast (twoPow t)))] at hh
    have hc := TreeR.le_trans hh (TreeR.mul_le_mul_of_nonneg_left h0 hq)
    change _ ≤ ofQ (natCast (twoPow t)) * ofQ (eps (k+t)) at hc
    rw [← ofQ_mul,natCast_twoPow_mul_eps_add] at hc
    exact hc

def reserveMod (p : N) (X : NK p) (b t k : TreeN) : TreeN :=
    inletMod p X (s (s (s k))) + delay b t (s (s (s k)))

private theorem split_eps (k : TreeN) : E (s k) + E (s k) = E k := by
    change ofQ (eps (s k)) + (ofQ (eps (s k)) : F) = ofQ (eps k)
    rw [← ofQ_add,eps_succ_add]

private theorem positive_eps (k : TreeN) : 𝟘 ≤ E k := by
    have hh := ofQ_le_ofQ (eps_nonneg (K:=QStar) k)
    rw [ofQ_zero] at hh
    exact hh

theorem named_reserve_bound (p : N) (c : SixArm.Site) (b : TreeN) (u : C) (hu : r173RotationUnit u)
        (X : NK p) (I : F) (hI : ∀ n, inputPrefix (SixArm.inlet p c (J p X)) n ≤ I)
        (hIC : ConvergesTo (inputPrefix (SixArm.inlet p c (J p X))) I)
        (t : TreeN) (ht : D (SixArm.bank p c (J p X)) + I ≤ natR t) (k : TreeN) :
        (omegaLedger p c b u hu (J p X) I hI).rest (reserveMod p X b t k) ≤ E k := by
    let j := inletMod p X (s (s (s k)))
    let n := delay b t (s (s (s k)))
    let w := SixArm.read p c (J p X)
    have h₀ : D (run b u w j).x ≤ natR t :=
        TreeR.le_trans (active_budget b u hu w j) (TreeR.le_trans (TreeR.add_le_add_left _ (hI j)) ht)
    have h₁ := delayed_mass b t (s (s (s k))) n (TreeN.le_refl _) _ h₀
    have h₂ := named_inlet_tail p c X (s (s (s k))) n
    have h₃ := TreeR.add_le_add h₁ h₂
    rw [split_eps] at h₃
    have h₄ := active_bound_after b u hu w j n
    rw [right_distrib,one_mul] at h₄
    have h₅ := TreeR.le_trans h₄ (TreeR.add_le_add h₃ h₃)
    rw [split_eps] at h₅
    have hi := inlet_total_modulus p c X I hIC (s (s (s k)))
    have hd : I ≤ inputPrefix w.inlet (j+n) + E (s k) := by
        have hle : s k ≤ₚ s (s (s k)) :=
            TreeN.le_trans (TreeN.le_succ _) (TreeN.le_succ _)
        exact TreeR.le_trans hi (TreeR.add_le_add (prefix_mono _ (TreeN.le_add j n))
            (ofQ_le_ofQ (eps_le_eps hle)))
    have hf := TreeR.add_le_add_right (-inputPrefix w.inlet (j+n)) hd
    rw [add_right_comm (inputPrefix w.inlet (j+n)),add_neg_cancel,zero_add] at hf
    have h := TreeR.add_le_add h₅ hf
    rw [split_eps] at h
    exact h

theorem ledger_drain {a : F} (l : RealProtectedDecision.Ledger a) (m : TreeN → TreeN)
        (h : ∀ k, l.rest (m k) ≤ E k) : ConvergesTo l.rest 𝟘 := by
    intro k
    refine ⟨m k,fun n hn => ?_⟩
    rw [zero_add]
    exact ⟨TreeR.le_trans (l.rest_monotone hn) (h k),c109_add_nonneg (l.nonnegativeRest n) (positive_eps k)⟩

theorem omega_reserve_drain (p : N) (c : SixArm.Site) (b : TreeN) (u : C) (hu : r173RotationUnit u)
        (x : V p) (I : F) (hI : ∀ n, inputPrefix (SixArm.inlet p c x) n ≤ I)
        (hIC : ConvergesTo (inputPrefix (SixArm.inlet p c x)) I) :
        ConvergesTo (omegaLedger p c b u hu x I hI).rest 𝟘 := by
    induction x using Quotient.ind with
    | _ X =>
        obtain ⟨t,ht⟩ := TreeR.archimedean (D (SixArm.bank p c (J p X)) + I)
        exact ledger_drain _ _ (named_reserve_bound p c b u hu X I hI hIC t (TreeR.le_of_lt ht))

theorem omega_active_drain (p : N) (c : SixArm.Site) (b : TreeN) (u : C) (hu : r173RotationUnit u)
        (x : V p) : ConvergesTo (fun n => D (SixArm.bank p c (SixArm.path p c b u x n))) 𝟘 := by
    obtain ⟨I,hIC,hI⟩ := inlet_total_exists p c x
    have hd := omega_reserve_drain p c b u hu x I hI hIC
    intro k
    obtain ⟨m,hm⟩ := hd k
    refine ⟨m,fun n hn => ?_⟩
    have h := (hm n hn).1
    rw [(omega_ledger_reads p c b u hu x I hI n).2.2] at h
    exact ⟨TreeR.le_trans (le_add_nonneg _ (zero_le_sub (hI n))) h,c109_add_nonneg (norm_nonneg _) (positive_eps k)⟩

theorem ledger_cauchy {a : F} (l : RealProtectedDecision.Ledger a) (m : TreeN → TreeN)
        (h : ∀ k, l.rest (m k) ≤ E k) : RCauchyMod l.left m ∧ RCauchyMod l.right m := by
    have left (i j : TreeN) (hij : j ≤ₚ i) : l.left i ≤ l.left j + l.rest j := by
        apply cancel_le_right (k:=l.right j)
        have h' := TreeR.le_trans (TreeR.add_le_add_left (l.left i) (l.accounts_monotone hij).2)
            (le_add_nonneg _ (l.nonnegativeRest i))
        rw [(l.balance i).trans (l.balance j).symm,add_right_comm (l.left j)] at h'
        exact h'
    have right (i j : TreeN) (hij : j ≤ₚ i) : l.right i ≤ l.right j + l.rest j := by
        apply cancel_le_right (k:=l.left j)
        have h' := TreeR.le_trans (TreeR.add_le_add_right (l.right i) (l.accounts_monotone hij).1)
            (le_add_nonneg _ (l.nonnegativeRest i))
        rw [(l.balance i).trans (l.balance j).symm,add_comm (l.left j) (l.right i),add_comm (l.left j) (l.right j),
            add_right_comm (l.right j)] at h'
        exact h'
    constructor
    · intro k i j hi hj
      exact TreeR.le_trans (left i (m k) hi) (TreeR.add_le_add (l.accounts_monotone hj).1 (h k))
    · intro k i j hi hj
      exact TreeR.le_trans (right i (m k) hi) (TreeR.add_le_add (l.accounts_monotone hj).2 (h k))

theorem terminal_of_limits {a : F} (l : RealProtectedDecision.Ledger a) (L S : F)
        (hL : ConvergesTo l.left L) (hS : ConvergesTo l.right S)
        (hD : ConvergesTo l.rest 𝟘) : l.Terminal L S := by
    have h := TreeR.converges_add (TreeR.converges_add hL hS) hD
    have he : (fun n => l.left n + l.right n + l.rest n) = (fun _ => a) := funext l.balance
    rw [add_zero,he] at h
    have h₁ := TreeR.lub_of_monotone_converges (f:=l.left) (fun _ _ h => (l.accounts_monotone h).1) hL
    have h₂ := TreeR.lub_of_monotone_converges (f:=l.right) (fun _ _ h => (l.accounts_monotone h).2) hS
    exact ⟨TreeR.limit_unique h (omegaRealConverges_constant a),fun n => ⟨h₁.1 _ ⟨n,rfl⟩,h₂.1 _ ⟨n,rfl⟩⟩⟩

theorem omega_terminal_exists (p : N) (c : SixArm.Site) (b : TreeN) (u : C) (hu : r173RotationUnit u)
        (x : V p) (I : F) (hI : ∀ n, inputPrefix (SixArm.inlet p c x) n ≤ I)
        (hIC : ConvergesTo (inputPrefix (SixArm.inlet p c x)) I) :
        ∃ L S : F, let l := omegaLedger p c b u hu x I hI
            ConvergesTo l.left L ∧ ConvergesTo l.right S ∧ l.Terminal L S := by
    obtain ⟨v,hv⟩ := pair_name_exists u
    subst u
    induction x using Quotient.ind with
    | _ X =>
        let y := J p X
        let l := omegaLedger p c b (val v) hu y I hI
        obtain ⟨t,ht⟩ := TreeR.archimedean (D (SixArm.bank p c y) + I)
        have hbound := named_reserve_bound p c b (val v) hu X I hI hIC t (TreeR.le_of_lt ht)
        obtain ⟨hcL,hcS⟩ := ledger_cauchy l (reserveMod p X b t) hbound
        obtain ⟨r,hr⟩ := pair_name_exists (rotor b)
        have hL : ∀ n, mkR (bookName plusName r v (bankName p c X) (inputName p c X) n)=l.left n :=
            book_name_eq p c X b r v hr plus plusName plus_name_eq
        have hS : ∀ n, mkR (bookName minusName r v (bankName p c X) (inputName p c X) n)=l.right n :=
            book_name_eq p c X b r v hr minus minusName minus_name_eq
        obtain ⟨L,hLC⟩ := limit_of_named_mod l.left _ hL _ hcL
        obtain ⟨S,hSC⟩ := limit_of_named_mod l.right _ hS _ hcS
        exact ⟨L,S,hLC,hSC,terminal_of_limits l L S hLC hSC (ledger_drain l _ hbound)⟩

theorem omega_complete_decision (p : N) (c : SixArm.Site) (b : TreeN) (u : C) (hu : r173RotationUnit u)
        (x : V p) :
        ∃ I : F, ∃ hI : ∀ n, inputPrefix (SixArm.inlet p c x) n ≤ I,
          ∃ L S : F, let l := omegaLedger p c b u hu x I hI
            ConvergesTo (fun n => inputPrefix (SixArm.inlet p c x) n) I ∧
            ConvergesTo (SixArm.score p c b u plus x) L ∧
            ConvergesTo (SixArm.score p c b u minus x) S ∧
            ConvergesTo l.rest 𝟘 ∧
            l.Terminal L S ∧
            (l.Fires ↔ S<L ∨ L<S) := by
    obtain ⟨I,hIC,hI⟩ := inlet_total_exists p c x
    obtain ⟨L,S,hL,hS,ht⟩ := omega_terminal_exists p c b u hu x I hI hIC
    let l := omegaLedger p c b u hu x I hI
    have hd := omega_reserve_drain p c b u hu x I hI hIC
    have hl : l.left = SixArm.score p c b u plus x := funext (fun n => (omega_ledger_reads p c b u hu x I hI n).1)
    have hs : l.right = SixArm.score p c b u minus x := funext (fun n => (omega_ledger_reads p c b u hu x I hI n).2.1)
    change ConvergesTo l.left L at hL
    change ConvergesTo l.right S at hS
    rw [hl] at hL
    rw [hs] at hS
    exact ⟨I,hI,L,S,hIC,hL,hS,hd,ht,(l.fire_iff_terminal_apart ht hd)⟩

end CNNA.SixArmDecision
