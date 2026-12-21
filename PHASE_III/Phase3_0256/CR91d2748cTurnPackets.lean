import Phase3_0254.CR53d36368HelicityTest
import Phase3_0256.CR91d2748cFiniteTurns
import Phase3_0254.CR53d36368ScalarMirror

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent (Ports)
open CNNA.PairedRadiation CNNA.LoopCharacters CNNA.PhasePackets
open CNNA.OrbitShift
open CNNA.PortHolonomy (orient)

namespace CNNA.TurnPackets

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "K" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "C" => r173RotationCoord
local notation "P" => r173RotationMul
local notation "R" => r173RotationNorm
local notation "O" => ((𝟘,𝟘) : C)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable (p : N) (c : Ports) (b : TreeN) (t : K) (weak : Bool)
local notation "r" => (cl104A b * cl104A b)
local notation "T" => FiniteTurns.turn p c b t weak
local notation "F" => step p c b t weak
local notation "E" => packet p c
local notation "Q" => put p c

def twinTurn (q : C) (n : TreeN) (x : Space p) : Space p :=
    (T q n x.1,T q n x.2)
local notation "J" => twinTurn p c b t weak

theorem turn_packet (ht : (𝟙+r)*t=𝟙) (q : C) (hq : r173RotationUnit q) (z : C)
    (d : Bool) (j n m : TreeN) (h : TreeN.PathLE (n+j) (s m)) :
    let x := E z (circular d) j n
    J q m x = mulC p (orient d q) x := by
    induction n generalizing j with
    | nil =>
        have h₀ : T q m (Z p) = Z p :=
            FiniteTurns.fixed_normal p c b t weak q m _ (fun _ _ _ => omegaHaarCompletion_pair_zero_left p _)
        simp only [packet,twinTurn,h₀,mulC,omegaHaarCompletion_scale_zeroVector,
            omegaHaarCompletion_add_zero]
    | cons h₁ n ih =>
        cases h₁
        change TreeN.PathLE (s n + j) (s m) at h
        rw [TreeN.succ_add] at h
        have hn := TreeN.le_of_lt_succ (TreeN.lt_of_succ_le h)
        have hj := TreeN.le_trans (TreeN.le_add j n) (by rw [TreeN.add_comm j n]; exact hn)
        have hu : TreeN.PathLE (n+s j) (s m) := by rw [TreeN.add_succ]; exact h
        have hw := ih (s j) hu
        have eh := handed_phase d z _ (circular_handed d) n
        have he : rotate q (phase z (circular d) n) =
            times (orient d q) (phase z (circular d) n) := by
            cases d
            · exact plus_eigen _ _ eh
            · exact minus_eigen _ _ eh
        have hm (w : C) : T q m (write p c j w) = write p c j (P q w) :=
            FiniteTurns.orbit p c b t weak ht q j o m hj (TreeN.zero_le m) w
        dsimp only [packet]
        rw [mulC_plus,mulC_put,← he,← hw]
        simp only [twinTurn,plus,put,rotate,FiniteTurns.add p c b t weak ht q hq,hm]

theorem commute (ht : (𝟙+r)*t=𝟙) (q : C) (hq : r173RotationUnit q)
    (z : C) (d : Bool) (n : TreeN) :
    let x := E z (circular d) o (s n)
    J q (s n) x = mulC p (orient d q) x ∧
    J q (s n) (F x) = F (J q (s n) x) := by
    have hu := turn_packet p c b t weak ht q hq z d o (s n) (s n)
      (by rw [TreeN.add_zero]; exact TreeN.le_succ _)
    refine ⟨hu,?_⟩
    rw [hu,step_packet,turn_packet p c b t weak ht q hq z d (s o) (s n) (s n)
        (by rw [TreeN.add_succ,TreeN.add_zero]; exact TreeN.le_refl _),← step_packet p c b t weak z (circular d)]
    simp only [PhasePackets.step,mulC,MemoryLaw.linear_add,MemoryLaw.linear_scale]

def delta (z w : C) : C := (z.1 + -w.1,z.2 + -w.2)

theorem tensor_size (z : C) (v : Plane) :
    size (times z v) = R z * size v := by
    have h := congr (congrArg (fun x y : K => x+y)
        (r173Rotation_norm_mul z (v.1.1,v.2.1))) (r173Rotation_norm_mul z (v.1.2,v.2.2))
    dsimp only [r173RotationNorm,r173RotationMul] at h
    dsimp only [size,times,r173RotationNorm]
    rw [add_add_add_comm,h,← left_distrib,add_add_add_comm (v.1.1*v.1.1)]

theorem sub_scalar (z w : C) (x : Space p) :
    sub p (mulC p z x) (mulC p w x) = mulC p (delta z w) x := by
    apply Prod.ext <;> apply omegaHaarCompletion_pair_ext p <;> intro u <;>
      simp only [sub,mulC,delta,omegaHaarCompletion_pair_difference_right,
          omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
          neg_add,neg_neg,right_distrib,neg_mul] <;> rw [add_add_add_comm]

theorem split (x y u v : Space p) :
    sub p (plus p x y) (plus p u v) = plus p (sub p x u) (sub p y v) := by
    apply Prod.ext <;> apply omegaHaarCompletion_pair_ext p <;> intro w <;>
      simp only [sub,plus,omegaHaarCompletion_pair_difference_right,
          omegaHaarCompletion_pair_add_right,neg_add] <;> rw [add_add_add_comm]

theorem before_mul (z w : C) (v u : Plane) (i j n : TreeN) (h : TreeN.PathLT i j) :
    B p (Q i u).1 (mulC p w (E z v j n)).1 = 𝟘 ∧
    B p (Q i u).2 (mulC p w (E z v j n)).2 = 𝟘 := by
    induction n generalizing j with
    | nil =>
        simp only [packet,mulC,omegaHaarCompletion_scale_zeroVector,
          omegaHaarCompletion_add_zero,omegaHaarCompletion_pair_zero_right,and_self]
    | cons hd n ih =>
        obtain ⟨hl,hr⟩ := ih (s j) (TreeN.lt_trans h (TreeN.lt_succ_self _))
        rw [packet,mulC_plus,mulC_put,plus]
        dsimp only
        rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,hl,hr,
            add_zero,add_zero]
        exact ⟨cross_time p c (TreeN.ne_of_lt h) _ _,cross_time p c (TreeN.ne_of_lt h) _ _⟩

theorem before_sub (z w : C) (v u : Plane) (j m n : TreeN) :
    let x := sub p (E z v (s j) m) (mulC p w (E z v (s j) n))
    B p (Q j u).1 x.1 = 𝟘 ∧ B p (Q j u).2 x.2 = 𝟘 := by
    have hu := before p c z v u j (s j) m (TreeN.lt_succ_self _)
    have hv := before_mul p c z w v u j (s j) n (TreeN.lt_succ_self _)
    simp only [sub,omegaHaarCompletion_pair_difference_right,hu.1,hu.2,hv.1,hv.2,
        neg_zero,add_zero,and_self]

theorem stagger (z : C) (hz : r173RotationUnit z) (w : C) (v : Plane) (j n : TreeN) :
    mass p (sub p (E z v j (s n)) (mulC p w (E z v j n))) =
        size v + natR n * (R (delta z w) * size v) := by
    induction n using TreeN.induction generalizing j with
    | h0 =>
        have h₀ : (natR o : K) = 𝟘 := ofQ_zero
        change mass p (sub p (plus p (Q j v) (Z p,Z p)) (mulC p w (Z p,Z p))) = _
        have hz₀ (x : V p) : omegaHaarCompletion_difference p x (Z p) = x := by
            apply omegaHaarCompletion_pair_ext p
            intro y
            rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,neg_zero,add_zero]
        simp only [mulC,sub,omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_add_zero,
            hz₀,plus,h₀,zero_mul,add_zero]
        exact mass_put p c j v
    | hs n ih =>
        have h : (natR (s n) : K) = 𝟙 + natR n := by
            rw [show s n = TreeN.one + n from by rw [show TreeN.one = s o from rfl,TreeN.succ_add,TreeN.zero_add],
                natR_add,natR_one]
        rw [packet_succ p c z v j (s n),packet_succ p c z v j n,mulC_plus,split,
            phase_succ,← mulC_put,sub_scalar,mulC_put,mass_plus p _ _
            (before_sub p c z w v _ j (s n) n),mass_put,tensor_size,size_phase z hz,ih,
            h,right_distrib,one_mul,add_left_comm]

theorem zero_addC (x y : Space p) : plus p (mulC p O x) y = y := by
    simp only [plus,mulC,neg_zero,omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero,
        omegaHaarCompletion_zero_add]

theorem error (z : C) (hz : r173RotationUnit z) (w : C)
    (v : Plane) (j n : TreeN) :
    let x := E z v j (s n)
    mass p (sub p (F x) (mulC p w x)) =
        R w * size v + (size v + natR n * (R (delta z w) * size v)) := by
    dsimp only
    rw [step_packet,packet_succ p c z v j n,mulC_plus,
        ← zero_addC p (Q j (phase z v n)) (E z v (s j) (s n)),
        split,sub_scalar,mulC_put,mass_plus p _ _
        (before_sub p c z w v _ j (s n) n),mass_put,tensor_size,size_phase z hz,stagger p c z hz]
    simp only [delta,r173RotationNorm,zero_add,neg_mul_neg]

theorem unit_error (z : C) (hz : r173RotationUnit z) (w : C) (hw : r173RotationUnit w)
    (v : Plane) (j n : TreeN) :
    let x := E z v j (s n)
    mass p (sub p (F x) (mulC p w x)) =
        (size v + size v) + natR n * (R (delta z w) * size v) := by
    dsimp only
    rw [error p c b t weak z hz,hw,one_mul,add_assoc]

def reciprocal (n : TreeN) : K := ofQ (inv (natCast (s n)))

theorem invert (n : TreeN) : reciprocal n * natR (s n) = 𝟙 := by
    rw [reciprocal,natR,← TreeR.ofQ_mul,LocalStar.inv_mul_self
        (LocalStar.ne_zero_of_pos (TOField.natCast_pos (TreeN.zero_lt_succ n))),ofQ_one]

theorem truncated (n : TreeN) : reciprocal n * natR n = 𝟙 + -reciprocal n := by
    have hh := invert n
    have h : (natR (s n) : K) = 𝟙 + natR n := by
        rw [show s n = TreeN.one + n from by rw [show TreeN.one = s o from rfl,TreeN.succ_add,TreeN.zero_add],
            natR_add,natR_one]
    rw [h,left_distrib,mul_one] at hh
    rw [← hh,add_comm (reciprocal n),add_assoc,add_neg_cancel,add_zero]

theorem decay : ConvergesTo reciprocal 𝟘 := by
    intro k
    refine ⟨twoPow k,fun n hn => ?_⟩
    have hp : (𝟘 : QStar) < natCast (twoPow k) :=
        TOField.natCast_pos (TreeN.lt_of_le_of_lt (TreeN.zero_le k) (lt_twoPow k))
    have hn' := TreeN.le_trans hn (TreeN.le_succ n)
    have hm : (𝟘 : K) ≤ reciprocal n := by
        rw [← ofQ_zero]
        exact ofQ_le_ofQ (TOField.le_of_lt (TOField.inv_pos
          (TOField.natCast_pos (TreeN.zero_lt_succ n))))
    have he := TreeR.add_le_add hm (ofQ_le_ofQ (eps_nonneg k))
    rw [ofQ_zero,zero_add] at he
    rw [zero_add]
    exact ⟨ofQ_le_ofQ (TOField.inv_le_inv hp (TOField.natCast_le hn')),he⟩

local notation "half" => (TreeR.ofQ omegaHalfQ)
local notation "X" => fun z d j n => packet p c z (circular d) j (s n)

def relative (z w : C) (d : Bool) (j n : TreeN) :=
    let x := (X) z d j n
    reciprocal n * (half * mass p (sub p (F x) (mulC p w x)))

theorem normalize (z : C) (hz : r173RotationUnit z) (d : Bool) (j n : TreeN) :
    reciprocal n * (half * mass p ((X) z d j n)) = 𝟙 := by
    dsimp only
    rw [mass_packet p c z hz,circular_size,left_distrib,mul_one,half_double,invert]

theorem ratio (z : C) (hz : r173RotationUnit z) (w : C)
    (d : Bool) (j n : TreeN) :
    relative p c b t weak z w d j n =
    reciprocal n * (R w + 𝟙) + (𝟙 + -reciprocal n)*R (delta z w) := by
    unfold relative
    dsimp only
    have h (a : K) : half * (a*(𝟙+𝟙)) = a := by rw [left_distrib,mul_one,half_double]
    rw [error p c b t weak z hz,circular_size,← mul_assoc (natR n),
        left_distrib half, left_distrib half (𝟙 + 𝟙),h,h,half_double,← add_assoc,
        left_distrib (reciprocal n),← mul_assoc (reciprocal n) (natR n),truncated]

theorem convergence (z : C) (hz : r173RotationUnit z) (w : C) (d : Bool) (j : TreeN) :
    ConvergesTo (relative p c b t weak z w d j) (R (delta z w)) := by
    rw [funext (ratio p c b t weak z hz w d j)]
    have hh := converges_add
        (converges_mul decay (omegaRealConverges_constant (R w + 𝟙)))
        (converges_mul (converges_add (omegaRealConverges_constant 𝟙) (converges_neg decay))
            (omegaRealConverges_constant (R (delta z w))))
    rw [zero_mul,zero_add,neg_zero,add_zero,one_mul] at hh
    exact hh

theorem unique_phase (z : C) (hz : r173RotationUnit z) (w : C) (d : Bool) (j : TreeN) :
    ConvergesTo (relative p c b t weak z w d j) 𝟘 ↔ z = w := by
    have hh := convergence p c b t weak z hz w d j
    constructor
    · intro he
      obtain ⟨h₁,h₂⟩ := r174SquareSum_zero _ _ (TreeR.limit_unique hh he)
      exact Prod.ext (CRing.eq_of_add_neg_eq_zero h₁) (CRing.eq_of_add_neg_eq_zero h₂)
    · rintro rfl
      simp only [delta,r173RotationNorm,add_neg_cancel,zero_mul,zero_add] at hh
      exact hh

theorem unique_best (z : C) (hz : r173RotationUnit z) (w : C) (hw : r173RotationUnit w)
    (v : Plane) (hv : 𝟘 < size v) (j n : TreeN) :
    let x := E z v j (s (s n))
    mass p (sub p (F x) (mulC p w x)) ≤ mass p (sub p (F x) (mulC p z x)) ↔ z = w := by
    dsimp only
    constructor
    · intro he
      rw [unit_error p c b t weak z hz w hw,unit_error p c b t weak z hz z hz] at he
      have h₀ : R (delta z z) = 𝟘 := by
          simp only [delta,r173RotationNorm,add_neg_cancel,zero_mul,zero_add]
      rw [h₀,zero_mul,mul_zero,add_zero] at he
      have hu : 𝟘 ≤ R (delta z w) := by
          have h := TreeR.add_le_add (omegaReal_square_nonneg (delta z w).1)
              (omegaReal_square_nonneg (delta z w).2)
          rw [zero_add] at h
          exact h
      have h₁ := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hv) hu
      rw [mul_zero,mul_comm (size v)] at h₁
      have h₂ := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt (positive_length n)) h₁
      rw [mul_zero] at h₂
      have h₃ := TreeR.add_le_add_left (size v + size v) h₂
      have h₄ := h₃
      rw [add_zero] at h₄
      have h₅ := TreeR.le_antisymm he h₄
      have h₆ := add_left_cancel (h₅.trans (add_zero _).symm)
      have h₇ := TreeR.eq_zero_of_mul_eq_zero_of_apart (Or.inr (positive_length n)) h₆
      rw [mul_comm] at h₇
      have h₈ := TreeR.eq_zero_of_mul_eq_zero_of_apart (Or.inr hv) h₇
      obtain ⟨h₉,h₁₀⟩ := r174SquareSum_zero _ _ h₈
      exact Prod.ext (CRing.eq_of_add_neg_eq_zero h₉) (CRing.eq_of_add_neg_eq_zero h₁₀)
    · rintro rfl
      exact TreeR.le_refl _

theorem directed (ht : (𝟙+r)*t=𝟙) (z : C) (hz : r173RotationUnit z) (hne : z.2 ≠ 𝟘) :
    (∀ axis, ∃ u, 𝟘 < u ∧ TimeDensity.Density p c b t weak axis z u ∧
        TimeDensity.Density p c b t weak axis (r173RotationInv z) u) ∧
    ∀ d j, ConvergesTo (relative p c b t weak z z d j) 𝟘 ∧
        ¬ ConvergesTo (relative p c b t weak z (r173RotationInv z) d j) 𝟘 := by
    constructor
    · intro axis
      obtain ⟨u,hu,_,hp,_⟩ := TimeDensity.exists_positive p c b t ht weak axis z hz
      exact ⟨u,hp,hu,(TimeDensity.same_time_sign p c b t ht weak axis z hz u).mpr hu⟩
    · intro d j
      refine ⟨(unique_phase p c b t weak z hz z d j).mpr rfl,?_⟩
      intro he
      have h := (unique_phase p c b t weak z hz _ d j).mp he
      exact hne (TimeDensity.double_zero z.2 (congrArg Prod.snd h))

theorem twins (ht : (𝟙+r)*t=𝟙) (z : C) (hz : r173RotationUnit z) (n : TreeN) (d : Bool) :
    let x := (X) z d o n
    ScalarMirror.coupled p c b t weak x ((X) z (!d) o n) ∧
    𝟘 < mass p x ∧
    relative p c b t weak z z d o n = reciprocal n * (𝟙+𝟙) ∧
    (∀ q, r173RotationUnit q →
       J q (s n) x = mulC p (orient d q) x ∧ J q (s n) (F x) = F (J q (s n) x)) := by
    refine ⟨ScalarMirror.twins p c b t weak z d o (s n),?_,?_,
        fun q hq => commute p c b t weak ht q hq z d n⟩
    · rw [mass_packet p c z hz]
      exact TreeR.mul_pos (positive_length n) (circular_pos d)
    · rw [ratio p c b t weak z hz,hz]
      simp only [delta,r173RotationNorm,add_neg_cancel,mul_zero,add_zero]

def hermitian (x y : Space p) : C :=
    (B p x.1 y.1 + B p x.2 y.2, B p x.1 y.2 + -(B p x.2 y.1))

theorem orthogonal (z w : C) (i j m n : TreeN) :
    hermitian p (E z (circular false) i m) (E w (circular true) j n) = O := by
    obtain ⟨u,ht⟩ := MemoryLaw.normalizer o
    let x := E z (circular false) i m
    let y := E w (circular true) j n
    let k := TreeN.maxN (m+i) (n+j)
    let q : C := (𝟘,𝟙)
    have hq : r173RotationUnit q := by
        change (𝟘 : K)*𝟘 + 𝟙*𝟙 = 𝟙
        rw [zero_mul,one_mul,zero_add]
    have hx : CNNA.TurnPackets.twinTurn p c o u false q k x = (S p (-𝟙) x.2,x.1) := by
        have hm : TreeN.PathLE (m+i) (s k) :=
            TreeN.le_trans (TreeN.le_maxN_left _ _) (TreeN.le_succ k)
        rw [turn_packet p c o u false ht q hq z false i m k hm]
        simp only [x,mulC,orient,q,Bool.false_eq_true,ite_false,omegaHaarCompletion_scale_zero,
            omegaHaarCompletion_scale_one,omegaHaarCompletion_zero_add,omegaHaarCompletion_add_zero]
    have hy : CNNA.TurnPackets.twinTurn p c o u false q k y = (y.2,S p (-𝟙) y.1) := by
        have hn : TreeN.PathLE (n+j) (s k) :=
            TreeN.le_trans (TreeN.le_maxN_right _ _) (TreeN.le_succ k)
        rw [turn_packet p c o u false ht q hq w true j n k hn]
        simp only [y,mulC,orient,q,ite_true,r173RotationInv,neg_neg,omegaHaarCompletion_scale_zero,
            omegaHaarCompletion_scale_one,omegaHaarCompletion_zero_add,omegaHaarCompletion_add_zero]
    have h₁ := FiniteTurns.pair p c o u false ht q hq k x.1 y.1
    have h₂ := FiniteTurns.pair p c o u false ht q hq k x.1 y.2
    change B p (CNNA.TurnPackets.twinTurn p c o u false q k x).1 (CNNA.TurnPackets.twinTurn p c o u false q k y).1 = _ at h₁
    change B p (CNNA.TurnPackets.twinTurn p c o u false q k x).1 (CNNA.TurnPackets.twinTurn p c o u false q k y).2 = _ at h₂
    simp only [hx,hy,omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
        neg_mul,one_mul,neg_neg] at h₁ h₂
    change (B p x.1 y.1 + B p x.2 y.2,B p x.1 y.2 + -(B p x.2 y.1)) = O
    rw [← h₁,← h₂,add_comm (-(B p x.2 y.2)),add_neg_cancel,add_neg_cancel]

end CNNA.TurnPackets
