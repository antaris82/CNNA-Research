import Phase3_0176.GenesisPersistentPhaseReadout

set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "C" => Child (r248Arity o)
local notation "side" => OmegaNode.side
local notation "V" => p3selTransport
local notation "E" => r181ResponseEval
local notation "u" => (fun p v c k => ffBufferMode p v o (ffBufferWord o c k))

private theorem transport_zero (p : N) (x : H p) : V TreeZ.zeroZ p x = x := by
  apply omegaHaarNamedEnergyCompletion_pinned_injective p
  apply omegaPinnedReal_ext
  intro v
  have hh (q : N) : omegaTranslate o TreeZ.zeroZ q = q := by
    cases q <;> simp only [omegaTranslate,show TreeZ.zeroZ = (𝟘 : TreeZ) from rfl,add_zero]
  rw [p3sel_transport_at,hh,hh,(omegaHaarNamedEnergyCompletion_pinned p x).gauge,neg_zero,add_zero]

private theorem front_side (z : TreeZ) (h : TreeN) (hn : h ≠ o) (a : Word TreeN)
    (c : C) (k : TreeN) :
    (ffRayFront (side z h hn a) c k).root =
      side z h hn (ArityEmbedding.wordOmega (ffBufferWord o c k).tail ++ a) := by
  change omegaDescend o (side z h hn a) (ArityEmbedding.wordOmega (ffBufferWord o c k).tail) = _
  rw [p3sel_side_descend_base]

theorem ff_phase_access_nonzero_translate_dark (p : N) (z t : TreeZ) (h : TreeN) (hn : h ≠ o)
    (a : Word TreeN) (c : C) (i j : TreeN) (ht : t ≠ TreeZ.zeroZ) :
    B p (u p (side z h hn a) c i) (V t p (u p (side z h hn a) c j)) = 𝟘 := by
  let v : N := side z h hn a
  let x := u p v c j
  let y := u p v c i
  let r := ffRayFront v c i
  let q := ffRayFront v c j
  let q' := r237TranslateAnchor (-t) q
  have hr : r.root = side z h hn _ := front_side z h hn a c i
  have hq : q.root = side z h hn _ := front_side z h hn a c j
  have hq' : q'.root = side (z+ -t) h hn (ArityEmbedding.wordOmega (ffBufferWord o c j).tail ++ a) := by
    change omegaTranslate o (-t) q.root = _
    rw [hq]
    rfl
  have hz : z ≠ z+ -t := by
    intro he
    have hh : TreeZ.zeroZ = -t :=
      CRing.add_left_cancel ((show z+TreeZ.zeroZ = z from add_zero z).trans he)
    apply ht
    have hh' := congrArg Neg.neg hh
    rw [neg_neg] at hh'
    change -(𝟘 : TreeZ) = t at hh'
    rw [neg_zero] at hh'
    exact hh'.symm
  have hd := p3dtHost_side_base_disjoint r q' z (z+ -t) h h hn hn _ _ hr hq' hz
  have hy : P p r y = y := ff_ray_front_contains_later p v c _ _ (TreeN.le_refl _)
  have hx : P p q' (V t p x) = V t p x := by
    rw [← p3sel_transport_covariant,ff_ray_front_contains_later p v c _ _ (TreeN.le_refl _)]
  exact cnna111_disjoint_fixed_pair p r q' hd y (V t p x) hy hx

theorem ff_phase_access_tail_scalar (p : N) (z : TreeZ) (h : TreeN) (hn : h ≠ o)
    (a : Word TreeN) (c : C) (L : List FFRayTerm) (k : TreeN) (hk : TreeN.PathLE (ffRaySumBound L) k) :
    ∃ r : TreeR QStar, ∀ i j, TreeN.PathLE k i → TreeN.PathLE k j →
      B p (u p (side z h hn a) c i) (ffRayFiniteSum p L (u p (side z h hn a) c j)) =
        r * B p (u p (side z h hn a) c i) (u p (side z h hn a) c j) := by
  let v := side z h hn a
  induction L with
  | nil =>
    refine ⟨𝟘,fun i j _ _ => ?_⟩
    change B p (u p v c i) (Z p) = _
    rw [omegaHaarCompletion_pair_zero_right,zero_mul]
  | cons x L ih =>
    obtain ⟨t,T⟩ := x
    have hT : TreeN.PathLE (ffRayBound T) k := TreeN.le_trans (TreeN.le_maxN_left _ _) hk
    have hL : TreeN.PathLE (ffRaySumBound L) k := TreeN.le_trans (TreeN.le_maxN_right _ _) hk
    obtain ⟨b,hb⟩ := ff_ray_expr_eventual_scalar p z h hn a c T k hT
    obtain ⟨r,hr⟩ := ih hL
    by_cases hz : t = TreeZ.zeroZ
    · refine ⟨b+r,fun i j hi hj => ?_⟩
      change B p (u p v c i) (A p (V t p (E p T (u p v c j))) (ffRayFiniteSum p L (u p v c j))) = _
      rw [omegaHaarCompletion_pair_add_right,hb j hj,hz,transport_zero,
        omegaHaarCompletion_pair_scale_right,hr i j hi hj,right_distrib]
    · refine ⟨r,fun i j hi hj => ?_⟩
      change B p (u p v c i) (A p (V t p (E p T (u p v c j))) (ffRayFiniteSum p L (u p v c j))) = _
      rw [omegaHaarCompletion_pair_add_right,hb j hj,p3sel_transport_scale,
        omegaHaarCompletion_pair_scale_right,ff_phase_access_nonzero_translate_dark p z t h hn a c i j hz,
        mul_zero,zero_add,hr i j hi hj]

private theorem sum_add (p : N) (L : List FFRayTerm) (x y : H p) :
    ffRayFiniteSum p L (A p x y) = A p (ffRayFiniteSum p L x) (ffRayFiniteSum p L y) := by
  induction L with
  | nil =>
    change Z p = A p (Z p) (Z p)
    rw [omegaHaarCompletion_zero_add]
  | cons q L ih =>
    obtain ⟨t,T⟩ := q
    change A p (V t p (E p T (A p x y))) (ffRayFiniteSum p L (A p x y)) =
      A p (A p (V t p (E p T x)) (ffRayFiniteSum p L x)) (A p (V t p (E p T y)) (ffRayFiniteSum p L y))
    rw [r181ResponseEval_add,p3sel_transport_add,ih]
    apply omegaHaarCompletion_pair_ext p
    intro z
    simp only [omegaHaarCompletion_pair_add_right]
    exact add_add_add_comm _ _ _ _

private theorem sum_scale (p : N) (L : List FFRayTerm) (b : TreeR QStar) (x : H p) :
    ffRayFiniteSum p L (S p b x) = S p b (ffRayFiniteSum p L x) := by
  induction L with
  | nil =>
    apply omegaHaarCompletion_pair_ext p
    intro z
    change B p z (Z p) = B p z (S p b (Z p))
    rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_zero_right,mul_zero]
  | cons q L ih =>
    obtain ⟨t,T⟩ := q
    change A p (V t p (E p T (S p b x))) (ffRayFiniteSum p L (S p b x)) =
      S p b (A p (V t p (E p T x)) (ffRayFiniteSum p L x))
    rw [r181ResponseEval_scale,p3sel_transport_scale,ih,omegaHaarCompletion_scale_add]

def ffPhaseBinarySite (z : TreeZ) (h : TreeN) (hn : h ≠ o) (a : Word TreeN) (c d : C)
    (hc : c.idx ≠ d.idx) : FFLateralSite := ⟨z,h,hn,a,o,c,d,hc⟩

theorem ff_phase_access_packet_scalar (p : N) (z : TreeZ) (h : TreeN) (hn : h ≠ o)
    (a : Word TreeN) (c d : C) (hc : c.idx ≠ d.idx) (L : List FFRayTerm) :
    ∃ r : TreeR QStar, ∀ n, TreeN.PathLE (ffRaySumBound L) n → ∀ t : TreeR QStar,
      let g := ffPhaseBinarySite z h hn a c d hc
      let x := ffPersistentPhasePacket p g n t
      B p x (ffRayFiniteSum p L x) = r + t * (t * r) := by
  obtain ⟨r,hr⟩ := ff_phase_access_tail_scalar p z h hn a c L (ffRaySumBound L) (TreeN.le_refl _)
  refine ⟨r,fun n hn' t => ?_⟩
  let v := side z h hn a
  let x := u p v c n
  let y := u p v c (s n)
  have hs : TreeN.PathLE (ffRaySumBound L) (s n) := TreeN.le_trans hn' (TreeN.le_of_lt (TreeN.lt_succ_self n))
  have gxx := (ff_buffer_arm_gram p v o c).1 n
  have gyy := (ff_buffer_arm_gram p v o c).1 (s n)
  have gxy := (ff_buffer_arm_gram p v o c).2 n (s n) (TreeN.ne_of_lt (TreeN.lt_succ_self n))
  have gyx := (ff_buffer_arm_gram p v o c).2 (s n) n (Ne.symm (TreeN.ne_of_lt (TreeN.lt_succ_self n)))
  have hxx : B p x (ffRayFiniteSum p L x) = r := by
    have hh := hr n n hn' hn'
    change B p x (ffRayFiniteSum p L x) = r * B p x x at hh
    rw [show B p x x = 𝟙 from gxx,mul_one] at hh
    exact hh
  have hyy : B p y (ffRayFiniteSum p L y) = r := by
    have hh := hr (s n) (s n) hs hs
    change B p y (ffRayFiniteSum p L y) = r * B p y y at hh
    rw [show B p y y = 𝟙 from gyy,mul_one] at hh
    exact hh
  have hxy : B p x (ffRayFiniteSum p L y) = 𝟘 := by
    have hh := hr n (s n) hn' hs
    change B p x (ffRayFiniteSum p L y) = r * B p x y at hh
    rw [show B p x y = 𝟘 from gxy,mul_zero] at hh
    exact hh
  have hyx : B p y (ffRayFiniteSum p L x) = 𝟘 := by
    have hh := hr (s n) n hs hn'
    change B p y (ffRayFiniteSum p L x) = r * B p y x at hh
    rw [show B p y x = 𝟘 from gyx,mul_zero] at hh
    exact hh
  change B p (A p x (S p t y)) (ffRayFiniteSum p L (A p x (S p t y))) = _
  rw [sum_add,sum_scale,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_left,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,hxx,hyy,hxy,hyx,mul_zero,add_zero,zero_add]

theorem ff_phase_access_finite_blind (p : N) (z : TreeZ) (h : TreeN) (hn : h ≠ o)
    (a : Word TreeN) (c d : C) (hc : c.idx ≠ d.idx) (L : List FFRayTerm) (n : TreeN)
    (hL : TreeN.PathLE (ffRaySumBound L) n) :
    let g := ffPhaseBinarySite z h hn a c d hc
    let x := cnnaMemory_iter p (ffLateralLimit p g false) (s (s n)) (ffPersistentPhaseInput p g 𝟙)
    let y := cnnaMemory_iter p (ffLateralLimit p g false) (s (s n)) (ffPersistentPhaseInput p g (-𝟙))
    B p x (ffRayFiniteSum p L x) = B p y (ffRayFiniteSum p L y) := by
  obtain ⟨r,hr⟩ := ff_phase_access_packet_scalar p z h hn a c d hc L
  let g := ffPhaseBinarySite z h hn a c d hc
  dsimp only
  rw [ff_phase_capture_packet,ff_phase_capture_packet]
  change B p (ffPersistentPhasePacket p g n 𝟙) (ffRayFiniteSum p L (ffPersistentPhasePacket p g n 𝟙)) =
    B p (ffPersistentPhasePacket p g n (-𝟙)) (ffRayFiniteSum p L (ffPersistentPhasePacket p g n (-𝟙)))
  have hp := hr n hL 𝟙
  have hm := hr n hL (-𝟙)
  dsimp only at hp hm
  rw [hp,hm,one_mul,one_mul,neg_mul,one_mul,neg_mul,one_mul,neg_neg]

def ffPhaseWindowEffect (p : N) (g : FFLateralSite) (l : TreeN) (x : H p) : TreeR QStar :=
  let v := P p (ffPhaseOutput g) x
  omegaHaarCompletion_energy p (S p (ofQ (eps (K := QStar) TreeN.one))
    (A p v (E p (ffWindowDirection p g false l) v)))

theorem ff_phase_access_window_packet_exact (p : N) (g : FFLateralSite) (l n : TreeN)
    (hl : TreeN.PathLT (s n) l) (t : TreeR QStar) :
    let x := cnnaMemory_iter p (ffLateralLimit p g false) (s (s n)) (ffPersistentPhaseInput p g t)
    ffPhaseWindowEffect p g l x = ffPersistentPhaseEffect p g false x := by
  dsimp only
  unfold ffPhaseWindowEffect ffPersistentPhaseEffect
  dsimp only
  rw [ff_phase_capture_packet]
  have h (k : TreeN) (hk : TreeN.PathLT k l) :
      E p (ffWindowDirection p g false l) (ffLateralOut p g k) = ffLateralOut p g (s k) :=
    ff_buffer_outgoing p g.node g.arity g.out g.inlet
      (fun he => g.separate (congrArg Child.idx he)) l k hk
  have h' (k : TreeN) : P p (ffPhaseOutput g) (ffLateralOut p g k) = ffLateralOut p g k :=
    ff_buffer_read_same p g.node g.arity g.out k
  unfold ffPersistentPhasePacket
  rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,h',h',
    r181ResponseEval_add,r181ResponseEval_scale,h n (TreeN.lt_of_lt_of_le (TreeN.lt_succ_self n) (TreeN.le_of_lt hl)),
    h (s n) hl,ff_lateral_limit_add,ff_lateral_limit_scale,
    (ff_lateral_limit_arrows p g n).2.1,(ff_lateral_limit_arrows p g (s n)).2.1]
  rfl

def ffPhaseWindowAmpExpr (p : N) (g : FFLateralSite) (l : TreeN) : R181ResponseExpr :=
  .scale (ofQ (eps (K := QStar) TreeN.one))
    (.product (.sum .unit (ffWindowDirection p g false l)) (.sector (ffPhaseOutput g)))

def ffPhaseWindowExpr (p : N) (g : FFLateralSite) (l : TreeN) : R181ResponseExpr :=
  let T := ffPhaseWindowAmpExpr p g l
  .product (r181ResponseStar T) T

theorem ff_phase_access_window_is_finite_effect (p : N) (g : FFLateralSite) (l : TreeN) (x : H p) :
    B p x (E p (ffPhaseWindowExpr p g l) x) = ffPhaseWindowEffect p g l x := by
  let T := ffPhaseWindowAmpExpr p g l
  change B p x (E p (r181ResponseStar T) (E p T x)) = omegaHaarCompletion_energy p (E p T x)
  rw [← r181ResponseStar_pair,omegaHaarCompletion_pair_self]

theorem ff_phase_access_window_exact_until (p : N) (g : FFLateralSite) (m n : TreeN)
    (hn : TreeN.PathLE n m) (t : TreeR QStar) :
    let l := s (s m)
    let x := cnnaMemory_iter p (ffLateralLimit p g false) (s (s n)) (ffPersistentPhaseInput p g t)
    B p x (E p (ffPhaseWindowExpr p g l) x) = ffPersistentPhaseEffect p g false x := by
  dsimp only
  rw [ff_phase_access_window_is_finite_effect]
  have hl : TreeN.PathLT (s n) (s (s m)) := TreeN.lt_succ_of_le (TreeN.succ_le_of_lt (TreeN.lt_succ_of_le hn))
  exact ff_phase_access_window_packet_exact p g _ n hl t

theorem ff_phase_access_no_fixed_finite_realization (p : N) (z : TreeZ) (h : TreeN) (hn : h ≠ o)
    (a : Word TreeN) (c d : C) (hc : c.idx ≠ d.idx) (L : List FFRayTerm) (n : TreeN)
    (hL : TreeN.PathLE (ffRaySumBound L) n) :
    let g := ffPhaseBinarySite z h hn a c d hc
    let x := cnnaMemory_iter p (ffLateralLimit p g false) (s (s n)) (ffPersistentPhaseInput p g 𝟙)
    let y := cnnaMemory_iter p (ffLateralLimit p g false) (s (s n)) (ffPersistentPhaseInput p g (-𝟙))
    ¬ (B p x (ffRayFiniteSum p L x) = ffPersistentPhaseEffect p g false x ∧
       B p y (ffRayFiniteSum p L y) = ffPersistentPhaseEffect p g false y) := by
  dsimp only
  intro ⟨hx,hy⟩
  let g := ffPhaseBinarySite z h hn a c d hc
  have hb := ff_phase_access_finite_blind p z h hn a c d hc L n hL
  dsimp only at hb
  rw [hx,hy] at hb
  obtain ⟨hplus,hminus⟩ := ff_phase_effect_exact_contrast p g n
  have hq := ofQ_injective (hplus.symm.trans (hb.trans hminus))
  have hne : ¬ ((𝟙+𝟙+𝟙 : QStar) * eps TreeN.one = eps TreeN.one) := by
    intro he
    have hh := decide_eq_true (inst := decEqK _ _) he
    cases hh
  exact hne hq

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_phase_access_nonzero_translate_dark
#print axioms LocalStar.Rootless.ff_phase_access_tail_scalar
#print axioms LocalStar.Rootless.ff_phase_access_packet_scalar
#print axioms LocalStar.Rootless.ff_phase_access_finite_blind

#print axioms LocalStar.Rootless.ff_phase_access_window_packet_exact

#print axioms LocalStar.Rootless.ff_phase_access_window_is_finite_effect
#print axioms LocalStar.Rootless.ff_phase_access_window_exact_until

#print axioms LocalStar.Rootless.ff_phase_access_no_fixed_finite_realization
