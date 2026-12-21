import Phase3_0254.CR53d36368PortHolonomy
import Phase3_0254.CR53d36368MovingSupport
import Phase3_0254.CR53d36368SingleOrbit

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless ListOps
open CNNA.PaperFO6Concurrent (Ports)
open CNNA.PairedRadiation

namespace CNNA.NormBarrier

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "K" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "E" => OmegaOrientedEdge o
local notation "U" => r163EdgeUnit
local notation "Q" => r73HaarSqDist
local notation "C" => r173RotationCoord
local notation "I" => r173RotationOne
local notation "Sum" => SComplex.sumRL
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable (p : N) (c : Ports)

def cut {ι : Type} (l : List ι) (u : ι → V p) (x : V p) :=
    p3bFiniteLinearSum p l u (fun i => B p x (u i))

theorem cut_read {ι : Type} [DecidableEq ι] (l : List ι) (hl : NodupL l) (u : ι → V p)
    (hu : ∀ i j, i ≠ j → B p (u i) (u j) = 𝟘) (x : V p) (i : ι) (hi : InL i l) :
    B p (cut p l u x) (u i) = B p x (u i) * B p (u i) (u i) := by
    rw [omegaHaarCompletion_pair_comm,cut,p3b_orthogonal_coefficient p l hl u _
        (fun a b _ _ h => hu a b h) i hi]

theorem cut_pair {ι : Type} (l : List ι) (u : ι → V p) (x y : V p) :
    B p y (cut p l u x) = Sum l (fun i => B p x (u i) * B p y (u i)) :=
    p3b_finite_linear_sum_pair p l u _ _

theorem cut_self {ι : Type} [DecidableEq ι] (l : List ι) (hl : NodupL l) (u : ι → V p)
    (hu : ∀ i j, i ≠ j → B p (u i) (u j) = 𝟘) (d : K)
    (hd : ∀ i, B p (u i) (u i) = d) (x : V p) :
    B p (cut p l u x) (cut p l u x) = d * B p x (cut p l u x) := by
    rw [cut_pair,cut_pair,← SComplex.sumRL_mul_left]
    apply SComplex.sumRL_congr
    intro i hi
    rw [cut_read p l hl u hu x i hi,hd,← mul_assoc,mul_comm _ d]

theorem bessel (u : TreeN → V p) (hu : ∀ i j, i ≠ j → B p (u i) (u j) = 𝟘)
    (d : K) (hp : 𝟘 < d) (hd : ∀ i, B p (u i) (u i) = d) (x : V p) (n : TreeN) :
    Sum (p3gPrefix n) (fun i => B p x (u i) * B p x (u i)) ≤ d * B p x x := by
    let y := cut p (p3gPrefix n) u x
    have hy : B p y y = d * B p x y :=
        cut_self p _ (p3g_prefix_nodup n) u hu d hd x
    have h := omegaHaarCompletion_pair_nonneg p (D p (S p d x) y)
    rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_left,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_left,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_comm p y x,hy,
        add_neg_cancel,neg_zero,add_zero] at h
    have hg := TreeR.add_le_add_right (d * B p x y) h
    rw [zero_add,add_assoc,neg_add_cancel,add_zero] at hg
    rw [← cut_pair]
    apply TreeR.le_of_not_lt
    intro hlt
    exact TreeR.not_lt_of_le hg (TreeR.mul_lt_mul_of_pos_left hp hlt)

theorem edge_cases (e : E) (l : List E) : InL e l ∨ ¬ InL e l := by
    induction l with
    | nil => exact Or.inr (fun h => h)
    | cons i l ih =>
        rcases Decidable.em (e = i) with h|h
        · exact Or.inl (Or.inl h)
        · rcases ih with g|g
          · exact Or.inl (Or.inr g)
          · exact Or.inr (fun f => Or.elim f h g)

theorem edges_exact (l : List E) (hl : NodupL l) (x : V p) (hx : r178FiniteSupported p l x) :
    cut p l (U p) x = x := by
    apply r164EdgeCoord_ext
    intro e
    rcases edge_cases e l with h|h
    · rw [r164EdgeCoord,r164EdgeCoord,cut_read p l hl (U p)
          (fun a b h => r163EdgeUnit_pair_distinct p a b (Ne.symm h)) x e h,
          r163EdgeUnit_pair_self,mul_one]
    · rw [hx e h,r164EdgeCoord,omegaHaarCompletion_pair_comm,cut_pair]
      apply SComplex.sumRL_eq_zero
      intro i hi
      have hn : i ≠ e := fun he => h (he ▸ hi)
      rw [r163EdgeUnit_pair_distinct p e i hn,mul_zero]

theorem metric (x y : V p) :
    Q p x y = B p x x + -B p x y + (-B p x y + B p y y) := by
    rw [r73HaarSqDist,← omegaHaarCompletion_pair_self,
        omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_comm p y x,
        neg_add,neg_neg]

theorem metric_nonneg (x y : V p) : 𝟘 ≤ Q p x y := by
    rw [r73HaarSqDist,← omegaHaarCompletion_pair_self]
    exact omegaHaarCompletion_pair_nonneg _ _

theorem shift_metric (x y z : V p) : Q p (D p x z) (D p y z) = Q p x y := by
    have hh : D p (D p x z) (D p y z) = D p x y := by
        apply omegaHaarCompletion_pair_ext
        intro a
        simp only [omegaHaarCompletion_pair_difference_right,neg_add,neg_neg]
        rw [add_assoc,add_left_comm (-B p a z),neg_add_cancel,add_zero]
    rw [r73HaarSqDist,hh]
    rfl

theorem support_bound (l : List E) (hl : NodupL l) (x y : V p) (hx : r178FiniteSupported p l x) :
    B p y y ≤ Q p x y + Sum l (fun e => B p y (U p e) * B p y (U p e)) := by
    let a := cut p l (U p) y
    have he (i j : E) (h : i ≠ j) := r163EdgeUnit_pair_distinct p i j (Ne.symm h)
    have ha : B p a a = B p y a := by
        rw [cut_self p l hl (U p) he 𝟙 (r163EdgeUnit_pair_self p) y,one_mul]
    have hb : B p x a = B p x y := by
        rw [omegaHaarCompletion_pair_comm p x a,omegaHaarCompletion_pair_comm p x y]
        conv => lhs; arg 3; rw [← edges_exact p l hl x hx]
        conv => rhs; arg 3; rw [← edges_exact p l hl x hx]
        rw [cut_pair,cut_pair]
        apply SComplex.sumRL_congr
        intro i hi
        rw [cut_read p l hl (U p) he y i hi,r163EdgeUnit_pair_self,mul_one]
    have h := TreeR.add_le_add_right (B p y y) (metric_nonneg p x a)
    rw [zero_add,metric,hb,ha] at h
    rw [metric,← cut_pair]
    rw [add_assoc _ _ (B p y y),add_assoc _ (B p y a),add_comm (B p y a) (B p y y),
        ← add_assoc (-B p x y) (B p y y),← add_assoc] at h
    exact h

theorem ones (n : TreeN) :
    Sum (p3gPrefix n) (fun _ => (𝟙 : K)) = TreeR.natR n := by
    induction n with
    | nil => rfl
    | cons u n ih =>
        cases u
        change 𝟙 + Sum (p3gPrefix n) (fun _ => (𝟙 : K)) = TreeR.natR (s n)
        rw [ih,← TreeR.natR_one,← TreeR.natR_add]
        rfl

theorem uniform (l : List E) (x y : TreeN → V p) (hx : ∀ i, r178FiniteSupported p l (x i))
    (ho : ∀ i j, i ≠ j → B p (y i) (y j) = 𝟘) (d : K)
    (hd : ∀ i, B p (y i) (y i) = d) (ε : K) (h : ∀ i, Q p (x i) (y i) ≤ ε) : d ≤ ε := by
    apply TreeR.le_of_not_lt
    intro ht
    have hp := TreeR.lt_of_le_of_lt (TreeR.le_trans (metric_nonneg p (x o) (y o)) (h o)) ht
    have hg := TreeR.add_lt_add_right (-ε) ht
    rw [add_neg_cancel] at hg
    obtain ⟨m,hm⟩ := omegaEdgeExhaustion_finite_cover l
    let f := omegaEdgeExhaustion m
    let g := fun i e => B p (U p e) (y i) * B p (U p e) (y i)
    have bound (i : TreeN) : d + -ε ≤ Sum f (g i) := by
        have hh := support_bound p f (omegaEdgeExhaustion_nodup m) (x i) (y i)
            (fun e he => hx i e (fun hi => he (hm e hi)))
        rw [hd] at hh
        have hb := TreeR.add_le_add_right (-ε) (TreeR.le_trans hh (TreeR.add_le_add_right _ (h i)))
        rw [add_right_comm ε,add_neg_cancel,zero_add] at hb
        simp only [g,omegaHaarCompletion_pair_comm p (U p _) (y i)]
        exact hb
    obtain ⟨u,hu⟩ := TreeR.exists_inv_of_apart (Or.inr hg : RApart (d + -ε) 𝟘)
    obtain ⟨n,hn⟩ := TreeR.archimedean (u * Sum f (fun _ => d))
    have hm' := TreeR.mul_lt_mul_of_pos_left hg hn
    rw [← mul_assoc,hu,one_mul] at hm'
    apply TreeR.not_lt_of_le _ hm'
    rw [← ones,← SComplex.sumRL_mul_left]
    simp only [mul_one]
    have hs := SComplex.sumRL_le (p3gPrefix n) (fun i _ => bound i)
    rw [SComplex.sumRL_swap g] at hs
    apply TreeR.le_trans hs
    apply SComplex.sumRL_le
    intro e _
    have hb := bessel p y ho d hp hd (U p e) n
    rw [r163EdgeUnit_pair_self,mul_one] at hb
    exact hb

def Common (L : V p → V p) : Prop := ∃ l : List E, ∀ x, r178FiniteSupported p l (D p (L x) x)

theorem identity : Common p (fun x => x) := by
    refine ⟨[],fun x i _ => ?_⟩
    rw [r164EdgeCoord,omegaHaarCompletion_pair_difference_left,add_neg_cancel]

theorem ambient (v : N) (k : TreeN) (m : r173Marking k) (x y : V p)
    (hx : r173MarkingMember p v k m x) (hy : r173MarkingMember p v k m y) (q : C) :
    Common p (r174AmbientRotation p x y q) :=
    ⟨_,fun z => p3bb_ambient_rotation_difference_support p _ x y z
        (p3bb_marking_member_support p v k m x hx) (p3bb_marking_member_support p v k m y hy) q⟩

theorem product {L T : V p → V p} (hl : Common p L) (ht : Common p T) :
    Common p (fun x => T (L x)) := by
    obtain ⟨l,h⟩ := hl
    obtain ⟨f,g⟩ := ht
    refine ⟨appL l f,fun x i hi => ?_⟩
    have hh := h x i (fun he => hi (inL_appL_left _ he))
    have hg := g (L x) i (fun he => hi (inL_appL_right _ he))
    rw [r164EdgeCoord,omegaHaarCompletion_pair_difference_left] at hh hg ⊢
    rw [eq_of_add_neg_eq_zero hg,eq_of_add_neg_eq_zero hh,add_neg_cancel]

local notation "W" => write p c

def gap (q : C) := (q.1 + -𝟙) * (q.1 + -𝟙) + q.2 * q.2

theorem mirror (a b c : K) : a + b + (b + c) = c + b + (b + a) := by
    rw [add_comm _ (b+c),add_comm b c,add_comm a b]

theorem pulse_gap (q : C) (i : TreeN) : Q p (W i I) (W i q) = gap q := by
    rw [metric,gram,gram,gram,gap,r173RotationOne]
    dsimp only
    rw [one_mul,one_mul,zero_mul,zero_mul,add_zero,add_zero,right_distrib,
        left_distrib,left_distrib,neg_mul,neg_mul_neg,mul_neg,one_mul,one_mul,mul_one]
    rw [← add_assoc (-q.1),← add_assoc,mirror]

include p c in
theorem gap_zero (q : C) (h : gap q ≤ 𝟘) : q = I := by
    rw [← pulse_gap p c q o] at h
    have he := TreeR.le_antisymm h (metric_nonneg p _ _)
    rw [r73HaarSqDist,← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_definite,
        omegaHaarCompletion_difference_zero_iff] at he
    have hh := congrArg (fun z => atOut p c z o) he
    rw [read_write,read_write] at hh
    exact hh.symm

theorem pulse_unit (i : TreeN) : B p (W i I) (W i I) = 𝟙 := by
    rw [gram,r173RotationOne]
    dsimp only
    rw [one_mul,zero_mul,add_zero]

theorem barrier (L : V p → V p) (hL : Common p L) (q : C) (ε : K)
    (h : ∀ i, Q p (L (W i I)) (W i q) ≤ ε) : gap q ≤ ε := by
    obtain ⟨l,hl⟩ := hL
    apply uniform p l (fun i => D p (L (W i I)) (W i I)) (fun i => D p (W i q) (W i I))
        (fun i => hl _) _ _ _ ε
    · intro i
      rw [shift_metric]
      exact h i
    · intro i j hij
      simp only [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
          cross_time p c hij,neg_zero,add_zero]
    · intro i
      rw [← pulse_gap p c q i,metric]
      simp only [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_comm p (W i q) (W i I),neg_add,neg_neg]
      exact mirror _ _ _

variable (b : TreeN) (t : K) (weak : Bool)
local notation "F" => MemoryLaw.drive p c b t weak
local notation "R" => PortHolonomy.Acts p c b t weak

theorem acts_barrier (L : V p → V p) (hL : Common p L) (q : C) (ε : K)
    (h : ∀ x y, R q x y → B p x x = 𝟙 → Q p (L x) y ≤ ε) : gap q ≤ ε := by
    apply barrier p c L hL q ε
    intro i
    have hm := PortHolonomy.Acts.mode (p := p) (c := c) (b := b) (t := t) (weak := weak)
        (q := q) i o I
    rw [r173Rotation_mul_one] at hm
    exact h _ _ hm (pulse_unit p c i)

theorem covariant_barrier (ht : (𝟙+cl104A b * cl104A b)*t=𝟙)
    (L : V p → V p) (hL : Common p L) (hc : ∀ x, L (F x) = F (L x)) (q : C) :
    gap q ≤ Q p (L (W o I)) (W o q) := by
    apply barrier p c L hL q
    intro i
    induction i with
    | nil => exact TreeR.le_refl _
    | cons hd i ih =>
        cases hd
        change Q p (L (W (s i) I)) (W (s i) q) ≤ _
        rw [← MemoryLaw.fly p c b t weak i I,← MemoryLaw.fly p c b t weak i q,hc,
            StrongProduct.distance p F (MemoryLaw.pair p c b t ht weak)]
        exact ih

theorem covariant_rotation (ht : (𝟙+cl104A b * cl104A b)*t=𝟙)
    (L : V p → V p) (hL : Common p L) (hc : ∀ x, L (F x) = F (L x)) (q : C)
    (hq : L (W o I) = W o q) : q = I := by
    have hh := covariant_barrier p c b t weak ht L hL hc q
    rw [hq,metric,add_neg_cancel,neg_add_cancel,zero_add] at hh
    exact gap_zero p c q hh

local notation "G" => MemoryLaw.inverse p c b t weak
local notation "J" => MovingSupport.Joint p c b t weak

theorem stationary_unit (ht : (𝟙+cl104A b * cl104A b)*t=𝟙) (z : V p) (hz : F z = z)
    (w : C) (hw : r173RotationUnit w) : B p z (W o w) = 𝟘 := by
    let a := B p z (W o w)
    have h (i : TreeN) : B p z (W i w) = a := by
        induction i with
        | nil => rfl
        | cons hd i ih =>
            cases hd
            have he := MemoryLaw.pair p c b t ht weak z (W i w)
            rw [hz,MemoryLaw.fly] at he
            exact he.trans ih
    apply (omegaReal_square_eq_zero_iff a).mp
    apply TreeR.le_antisymm _ (omegaReal_square_nonneg a)
    apply TreeR.le_of_not_lt
    intro hp
    obtain ⟨u,hu⟩ := TreeR.exists_inv_of_apart (Or.inr hp : RApart (a*a) 𝟘)
    obtain ⟨n,hn⟩ := TreeR.archimedean (u * B p z z)
    have hb := bessel p (fun i => W i w) (fun _ _ h' => cross_time p c h' w w)
        𝟙 TreeR.zero_lt_one (fun i => (gram p c i w w).trans hw) z n
    simp only [h,one_mul] at hb
    have he := TreeR.mul_lt_mul_of_pos_left hp hn
    rw [← mul_assoc,hu,one_mul,← ones,← SComplex.sumRL_mul_left] at he
    simp only [mul_one] at he
    exact TreeR.not_lt_of_le hb he

theorem stationary_pulse (ht : (𝟙+cl104A b * cl104A b)*t=𝟙) (z : V p) (hz : F z = z)
    (w : C) : B p z (W o w) = 𝟘 := by
    have h₁ := stationary_unit p c b t weak ht z hz I r173Rotation_one_unit
    have h₂ := stationary_unit p c b t weak ht z hz (𝟘,𝟙) (by
        unfold r173RotationUnit r173RotationNorm
        dsimp only
        rw [zero_mul,one_mul,zero_add])
    rw [omegaHaarCompletion_pair_comm,read_pair] at h₁ h₂ ⊢
    simp only [r173RotationOne,one_mul,zero_mul,add_zero,zero_add] at h₁ h₂
    rw [h₁,h₂,mul_zero,mul_zero,add_zero]

theorem stationary_joint (ht : (𝟙+cl104A b * cl104A b)*t=𝟙) (z : V p) (hz : F z = z)
    (x : V p) (hx : J x) : B p z x = 𝟘 := by
    have h := (SingleOrbit.joint_pulses p c b t weak ht x).mp hx
    apply h (fun y => B p z y = 𝟘)
    · refine ⟨omegaHaarCompletion_pair_zero_right _ _,?_,?_,?_,?_,?_⟩
      · intro u v hu hv
        rw [omegaHaarCompletion_pair_add_right,hu,hv,add_zero]
      · intro r u hu
        rw [omegaHaarCompletion_pair_scale_right,hu,mul_zero]
      · intro u hu
        have hf := MemoryLaw.pair p c b t ht weak z u
        rw [hz,hu] at hf
        exact hf
      · intro u hu
        have hf := MemoryLaw.pair p c b t ht weak z (G u)
        rw [hz,(MemoryLaw.reversible p c b t ht weak u).2,hu] at hf
        exact hf.symm
      · intro y u hy hu
        exact p3f_pair_zero_of_strong_limit p _ _ _ hu hy
    · rintro _ ⟨w,rfl⟩
      exact stationary_pulse p c b t weak ht z hz w

theorem covariant_difference (ht : (𝟙+cl104A b * cl104A b)*t=𝟙) (x y : V p)
    (h : MovingSupport.FiniteChange p x y) (k : MovingSupport.FiniteChange p (F x) (F y)) :
    F (D p y x) = D p y x := by
    obtain ⟨l,hl⟩ := h
    obtain ⟨m,hm⟩ := k
    have he : F (D p y x) = D p (F y) (F x) := by
        apply omegaHaarCompletion_pair_ext
        intro z
        have hz := (MemoryLaw.reversible p c b t ht weak z).2
        conv => lhs; arg 2; rw [← hz]
        conv => rhs; arg 2; rw [← hz]
        rw [omegaHaarCompletion_pair_difference_right,MemoryLaw.pair p c b t ht weak,
            MemoryLaw.pair p c b t ht weak,MemoryLaw.pair p c b t ht weak,
            omegaHaarCompletion_pair_difference_right]
    apply MovingSupport.drive_finite_rigid p c b t ht weak _ (appL m l)
    rw [he]
    exact MovingSupport.finite_difference p _ _ _ _ hm hl

theorem covariant_joint (ht : (𝟙+cl104A b * cl104A b)*t=𝟙) (x y : V p) (hx : J x)
    (h : MovingSupport.FiniteChange p x y) (k : MovingSupport.FiniteChange p (F x) (F y))
    (hy : B p y y ≤ B p x x) : y = x := by
    have hs := stationary_joint p c b t weak ht _ (covariant_difference p c b t weak ht x y h k) x hx
    rw [omegaHaarCompletion_pair_difference_left] at hs
    have he := eq_of_add_neg_eq_zero hs
    apply (omegaHaarCompletion_difference_zero_iff _ _ _).mp
    apply (omegaHaarCompletion_pair_definite _ _).mp
    apply TreeR.le_antisymm _ (omegaHaarCompletion_pair_nonneg _ _)
    rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_comm p x y,he,
        add_neg_cancel,neg_zero,add_zero]
    have hg := TreeR.add_le_add_right (- B p x x) hy
    rw [add_neg_cancel] at hg
    exact hg

theorem moves_trivial (ht : (𝟙+cl104A b * cl104A b)*t=𝟙) (L : V p → V p)
    (hL : ∀ x, MovingSupport.Moves p x (L x)) (hc : ∀ x, L (F x) = F (L x))
    (hE : ∀ x, B p (L x) (L x) ≤ B p x x) (x : V p) (hx : J x) : L x = x := by
    apply covariant_joint p c b t weak ht x (L x) hx
        (MovingSupport.moves_finite p (hL x)) _ (hE x)
    rw [← hc]
    exact MovingSupport.moves_finite p (hL (F x))

theorem uniform_iff (ht : (𝟙+cl104A b * cl104A b)*t=𝟙) (q : C) :
    (∀ ε : K, 𝟘 < ε → ∃ L : V p → V p, Common p L ∧
        ∀ x y, R q x y → B p x x = 𝟙 → Q p (L x) y ≤ ε) ↔ q = I := by
    constructor
    · intro h
      apply gap_zero p c q
      apply TreeR.le_of_forall_le_add_eps
      intro k
      rw [zero_add]
      have hp := TreeR.ofQ_lt_ofQ (TOField.eps_pos («K» := QStar) k)
      rw [TreeR.ofQ_zero] at hp
      obtain ⟨L,hL,hb⟩ := h _ hp
      exact acts_barrier p c b t weak L hL q _ hb
    · rintro rfl ε hε
      refine ⟨_,identity p,fun x y h _ => ?_⟩
      have hh := PortHolonomy.single_valued p c b t weak ht I r173Rotation_one_unit h
          (PortHolonomy.endpoints p c b t weak I h).1
      rw [hh,metric,add_neg_cancel,neg_add_cancel,zero_add]
      exact TreeR.le_of_lt hε

theorem sharp (q : C) (ε : K) :
    (∃ L : V p → V p, Common p L ∧ ∀ i, Q p (L (W i I)) (W i q) ≤ ε) ↔ gap q ≤ ε := by
    constructor
    · rintro ⟨L,hL,h⟩
      exact barrier p c L hL q ε h
    · intro h
      refine ⟨_,identity p,fun i => ?_⟩
      rw [pulse_gap]
      exact h

end CNNA.NormBarrier
