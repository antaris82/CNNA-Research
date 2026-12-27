import Phase3_0267.ConcreteRun
import Phase3_0172.GenesisLateralTailModulus

open CSR CRing TField TOField TreeR ListOps LocalStar LocalStar.Rootless PolyId
namespace CNNA.PaperEHidden
open Energy

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "P" => omegaHaarCompletion_reminimize
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "W" => ffDRPProtectedRounds
local notation "C" => ffDRPRegisterCut
local notation "four" => s (s TreeN.two)

private theorem gram_poly (a b t : F) :
    (a*(a*b) + -(t*(a*t))) + -(a*(t*t) + -(t*(t*a))) =
    a*(a*b) + -(a*(t*t)) := by
  let X := PE.var o
  let Y := PE.var (s o)
  let T := PE.var (s (s o))
  exact polyCheck_sound (lookup [a,b,t]) (show polyCheck
    ((X*(X*Y) + -(T*(X*T))) + -(X*(T*T) + -(T*(T*X))))
    (X*(X*Y) + -(X*(T*T))) = true from by decide +kernel)

theorem gram_bound (p : N) (x y : V p) : B p x y * B p x y ≤ E p x * E p y := by
  let a := E p x
  let b := E p y
  let t := B p x y
  have hn := omegaHaarCompletion_energy_nonneg p (D p (S p a y) (S p t x))
  rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_difference_left,
    omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right] at hn
  simp only [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_comm p y x] at hn
  rw [omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self] at hn
  change 𝟘 ≤ (a*(a*b) + -(t*(a*t))) + -(a*(t*t) + -(t*(t*a))) at hn
  rw [gram_poly] at hn
  have hp : a*(t*t) ≤ a*(a*b) := by
    rw [TreeR.le_def]
    exact (TreeR.nonneg_iff _).1 hn
  apply TreeR.le_of_not_lt
  intro h
  have hz : a = 𝟘 := by
    refine TreeR.le_antisymm (TreeR.le_of_not_lt ?_) (omegaHaarCompletion_energy_nonneg p x)
    exact fun h0 => TreeR.not_lt_of_le hp (TreeR.mul_lt_mul_of_pos_left h0 h)
  have he : x = Z p := (omegaHaarCompletion_pair_definite p x).mp
    (by rw [omegaHaarCompletion_pair_self]; exact hz)
  have ht : B p x y = 𝟘 := by rw [he,omegaHaarCompletion_pair_zero_left]
  change a*b < B p x y * B p x y at h
  rw [hz,ht,zero_mul,zero_mul] at h
  exact TreeR.lt_irrefl _ h

variable (p : N) (g : FFLateralSite) (f : TreeN)

def lane (x : V p) (n : TreeN) (d : Bool) := P p (C g d) (W p g f x n)
def read (x : V p) (n : TreeN) (d : Bool) := E p (lane p g f x n d)
def balance (x : V p) (n : TreeN) := read p g f x n false + -read p g f x n true
def signed (x : V p) (n : TreeN) := D p (lane p g f x n false) (lane p g f x n true)
def mixed (x y : V p) (n : TreeN) :=
  balance p g f (A p x y) n + -(balance p g f x n + balance p g f y n)

theorem orthogonal (x y : V p) (n : TreeN) :
    B p (lane p g f x n false) (lane p g f y n true) = 𝟘 := by
  have hd : R251EdgeDisjoint (C g false) (C g true) := by
    apply r188SeparatedCones_disjoint
    apply omega_distinct_child_cones o g.node
    change (s (s o)) ≠ (s (s (s (s o))))
    decide
  unfold lane
  rw [omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarCompletion_reminimize_disjoint_zero p _ _ _ hd,
    omegaHaarCompletion_pair_zero_right]

theorem lane_pair (x y : V p) (n : TreeN) (d : Bool) :
    B p (lane p g f x n d) (lane p g f y n d) =
      B p (lane p g f x n d) (W p g f y n) := by
  unfold lane
  rw [← omegaHaarCompletion_reminimize_selfAdjoint p (C g d) (P p (C g d) _),
    omegaHaarCompletion_reminimize_idem]

theorem signed_energy (x : V p) (n : TreeN) :
    E p (signed p g f x n) = read p g f x n false + read p g f x n true := by
  let a := lane p g f x n false
  let b := lane p g f x n true
  have h : B p a b = 𝟘 := orthogonal p g f x x n
  change E p (D p a b) = E p a + E p b
  rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_difference_left,
    omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_comm p b a,h,neg_zero,add_zero,zero_add,neg_neg,
    omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self]

theorem budget (h : g.arity = o) (x : V p) (n : TreeN) :
    E p (signed p g f x n) ≤ E p x := by
  let a := lane p g f x n false
  let b := lane p g f x n true
  let w := W p g f x n
  let v := A p a b
  have he : E p v = read p g f x n false + read p g f x n true := by
    have hh : B p a b = 𝟘 := orthogonal p g f x x n
    change E p (A p a b) = E p a + E p b
    rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_add_left,
      omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
      omegaHaarCompletion_pair_comm p b a,hh,add_zero,zero_add,
      omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self]
  have hw : B p v w = E p v := by
    change B p (A p a b) (W p g f x n) = E p v
    rw [he,omegaHaarCompletion_pair_add_left]
    unfold a b
    rw [← lane_pair,← lane_pair,omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self]
    rfl
  have hn := omegaHaarCompletion_energy_nonneg p (D p w v)
  rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_difference_left,
    omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_comm p w v,hw,omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self,
    add_neg_cancel (E p v),neg_zero,add_zero] at hn
  rw [signed_energy,← he,← ff_drp_protected_rounds_energy p g h f x n,TreeR.le_def]
  exact (TreeR.nonneg_iff _).1 hn

theorem read_add (x y : V p) (n : TreeN) (d : Bool) :
    let t := B p (lane p g f x n d) (W p g f y n)
    read p g f (A p x y) n d = read p g f x n d + read p g f y n d + (t+t) := by
  let a := lane p g f x n d
  let b := lane p g f y n d
  have hl : lane p g f (A p x y) n d = A p a b := by
    unfold lane
    rw [ff_drp_protected_rounds_add,omegaHaarCompletion_reminimize_add]
    rfl
  unfold read
  dsimp only
  rw [hl,← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_add_left,
    omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_comm p b a,omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self,
    add_comm (B p a b) (E p b),add_add_add_comm]
  unfold a b
  rw [lane_pair]

theorem cross_formula (x y : V p) (n : TreeN) :
    mixed p g f x y n =
      B p (signed p g f x n) (W p g f y n) + B p (signed p g f x n) (W p g f y n) := by
  unfold mixed balance signed
  rw [read_add,read_add,omegaHaarCompletion_pair_difference_left]
  let X := PE.var o
  let Y := PE.var (s o)
  let L := PE.var (s (s o))
  let R := PE.var (s (s (s o)))
  let I := PE.var (s (s (s (s o))))
  let J := PE.var (s (s (s (s (s o)))))
  exact polyCheck_sound (lookup [read p g f x n false,read p g f y n false,
    read p g f x n true,read p g f y n true,
    B p (lane p g f x n false) (W p g f y n),B p (lane p g f x n true) (W p g f y n)])
    (show polyCheck (((X+Y+(I+I)) + -(L+R+(J+J))) + -((X + -L)+(Y + -R)))
      ((I + -J)+(I + -J)) = true from by decide +kernel)

def quadruple (v : F) := (v+v)+(v+v)

theorem cross_bound (h : g.arity = o) (x y : V p) (n : TreeN) :
    mixed p g f x y n * mixed p g f x y n ≤ quadruple (E p x * E p y) := by
  have hg := gram_bound p (signed p g f x n) (W p g f y n)
  rw [ff_drp_protected_rounds_energy p g h] at hg
  have hm := TreeR.mul_le_mul_of_nonneg_left (omegaHaarCompletion_energy_nonneg p y) (budget p g f h x n)
  rw [mul_comm (E p y),mul_comm (E p y)] at hm
  have h' := TreeR.le_trans hg hm
  rw [cross_formula,right_distrib,left_distrib]
  exact TreeR.add_le_add (TreeR.add_le_add h' h') (TreeR.add_le_add h' h')

theorem named_tail (h : g.arity = o) (x : V p) (a : OmegaHaarNamedEnergyCauchy p)
    (k : TreeN) (z : TreeZ) (hgt : TreeN) (hn : hgt ≠ o) (word : Word TreeN)
    (b e : TreeN) (c : Child (r248Arity b)) (d : Child (r248Arity e)) (hc : c.idx ≠ d.idx)
    (j l : TreeN) (hj : TreeN.PathLE (ffTailNamedModulus p a k) j)
    (hl : TreeN.PathLE (ffTailNamedModulus p a k) l) (n : TreeN) :
    let v := OmegaNode.side z hgt hn word
    let r := p3dsLayerSum p [ffTailArm v b c j,ffTailArm v e d l] (omegaHaarNamedEnergy_class p a)
    E p (signed p g f r n) ≤ ofQ (eps k) ∧
    mixed p g f x r n * mixed p g f x r n ≤ quadruple (E p x * ofQ (eps k)) := by
  have ht := ff_tail_named_two_arms p a k z hgt hn word b e c d hc j l hj hl
  have hm := TreeR.mul_le_mul_of_nonneg_left (omegaHaarCompletion_energy_nonneg p x) ht
  exact ⟨TreeR.le_trans (budget p g f h _ n) ht,
    TreeR.le_trans (cross_bound p g f h _ _ n)
      (TreeR.add_le_add (TreeR.add_le_add hm hm) (TreeR.add_le_add hm hm))⟩

theorem register_budget (h : g.arity = o) (x : V p) (n : TreeN) :
    𝟘 ≤ read p g f x n false ∧ 𝟘 ≤ read p g f x n true ∧
    read p g f x n false + read p g f x n true ≤ E p x := by
  have ht := budget p g f h x n
  rw [signed_energy] at ht
  exact ⟨omegaHaarCompletion_energy_nonneg p _,omegaHaarCompletion_energy_nonneg p _,ht⟩

private theorem abs_upper {a b d : F} (hb : 𝟘 ≤ b) (hs : a+b ≤ d) :
    a + -b ≤ d := by
  have hh := TreeR.neg_le_neg hb
  rw [neg_zero] at hh
  exact TreeR.le_trans (TreeR.add_le_add_left _ (TreeR.le_trans hh hb)) hs

theorem residual_enclosure (h : g.arity = o) (x y : V p) (n : TreeN)
    (e : F) (hy : E p y ≤ e) :
    let d := balance p g f (A p x y) n + -balance p g f x n
    let m := mixed p g f x y n
    d + -m ≤ e ∧ m + -d ≤ e ∧ m*m ≤ quadruple (E p x*e) := by
  have he : balance p g f (A p x y) n + -balance p g f x n =
      balance p g f y n + mixed p g f x y n := by
    unfold mixed
    rw [neg_add,← add_assoc,add_comm (balance p g f y n),add_assoc,
      add_comm (-balance p g f x n),← add_assoc (balance p g f y n),add_neg_cancel,zero_add]
  obtain ⟨ha,hb,hs⟩ := register_budget p g f h y n
  have hp := abs_upper hb (TreeR.le_trans hs hy)
  have hu := TreeR.le_trans hs hy
  rw [add_comm] at hu
  have hn := abs_upper ha hu
  dsimp only
  rw [he,add_assoc,add_neg_cancel,add_zero,neg_add,add_comm (-balance p g f y n),
      ← add_assoc,add_neg_cancel,zero_add]
  have hm := TreeR.mul_le_mul_of_nonneg_left (omegaHaarCompletion_energy_nonneg p x) hy
  refine ⟨hp,?_,TreeR.le_trans (cross_bound p g f h x y n)
    (TreeR.add_le_add (TreeR.add_le_add hm hm) (TreeR.add_le_add hm hm))⟩
  unfold balance
  rw [neg_add,neg_neg,add_comm]
  exact hn

open PortBridge
local notation "site" => apparatus
local notation "u" => TreeN.one
local notation "G" => ffDRPRecordGain site u
local notation "src" => ffDRPSourceOnly p site u
local notation "full" => balance p site u
local notation "signal" => read p site u

def base := src 𝟙 𝟙
def hidden (t : F) := src t (-t)
def joined (t : F) := A p (base p) (hidden p t)

theorem joined_source (t : F) : joined p t = src (𝟙+t) (𝟙 + -t) := by
  unfold joined base hidden
  rw [ff_drp_source_span p site rfl u (TreeN.zero_le u) 𝟙 𝟙,
    ff_drp_source_span p site rfl u (TreeN.zero_le u) t (-t),
    ff_drp_source_span p site rfl u (TreeN.zero_le u) (𝟙+t) (𝟙 + -t)]
  apply omegaHaarCompletion_pair_ext
  intro q
  simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,right_distrib]
  exact add_add_add_comm _ _ _ _

private theorem src_pair (a b c d : F) :
    B p (src a b) (src c d) = a*(c*G)+b*(d*G) := by
  let l := src 𝟙 𝟘
  let r := src 𝟘 𝟙
  have ho : B p l r = 𝟘 := ff_drp_source_basis_orthogonal p site rfl u (TreeN.zero_le u)
  have hl : B p l l = G := by
    unfold l
    rw [omegaHaarCompletion_pair_self,ff_drp_calibrated_source_energy p site rfl u (TreeN.zero_le u),
      mul_one,mul_one,mul_zero,mul_zero,add_zero]
  have hr : B p r r = G := by
    unfold r
    rw [omegaHaarCompletion_pair_self,ff_drp_calibrated_source_energy p site rfl u (TreeN.zero_le u),
      mul_one,mul_one,mul_zero,mul_zero,zero_add]
  rw [ff_drp_source_span p site rfl u (TreeN.zero_le u) a b,
    ff_drp_source_span p site rfl u (TreeN.zero_le u) c d]
  change B p (A p (S p a l) (S p b r)) (A p (S p c l) (S p d r)) = _
  simp only [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_comm p r l,hl,hr,ho,mul_zero,zero_add,add_zero]
  rw [mul_left_comm c a G,mul_left_comm d b G]

theorem same_linear_read (t : F) :
    B p (base p) (hidden p t) = 𝟘 ∧
    B p (base p) (joined p t) = E p (base p) ∧
    E p (base p) = G+G ∧ E p (hidden p t) = G*(t*t) + G*(t*t) := by
  have ho : B p (base p) (hidden p t) = 𝟘 := by
    unfold base hidden
    rw [src_pair,one_mul,one_mul,neg_mul,add_neg_cancel]
  refine ⟨ho,?_,?_,?_⟩
  · unfold joined
    rw [omegaHaarCompletion_pair_add_right,ho,add_zero,omegaHaarCompletion_pair_self]
  · unfold base
    rw [ff_drp_calibrated_source_energy p site rfl u (TreeN.zero_le u),mul_one,mul_one]
  · unfold hidden
    rw [ff_drp_calibrated_source_energy p site rfl u (TreeN.zero_le u),neg_mul,mul_neg t t,neg_neg]

theorem same_empty (t : F) (d : Bool) :
    P p (C site d) (base p) = Z p ∧ P p (C site d) (hidden p t) = Z p ∧
    P p (C site d) (joined p t) = Z p := by
  rw [joined_source]
  exact ⟨ff_drp_source_initial_register_dark p site rfl u _ _ _,
    ff_drp_source_initial_register_dark p site rfl u _ _ _,
    ff_drp_source_initial_register_dark p site rfl u _ _ _⟩

theorem outputs (t : F) (n : TreeN) :
    signal (joined p t) (four+n) false = G*((𝟙+t)*(𝟙+t)) ∧
    signal (joined p t) (four+n) true = G*((𝟙 + -t)*(𝟙 + -t)) := by
  rw [joined_source]
  exact ff_drp_source_calibrated_register_energy p site rfl u (TreeN.zero_le u) _ _ _

theorem pure_balances (t : F) (n : TreeN) :
    full (base p) (four+n) = 𝟘 ∧ full (hidden p t) (four+n) = 𝟘 := by
  have ha := ff_drp_source_calibrated_register_energy p site rfl u (TreeN.zero_le u) 𝟙 𝟙 n
  have ht := ff_drp_source_calibrated_register_energy p site rfl u (TreeN.zero_le u) t (-t) n
  unfold balance
  change signal (base p) (four+n) false = G*(𝟙*𝟙) ∧ signal (base p) (four+n) true = G*(𝟙*𝟙) at ha
  change signal (hidden p t) (four+n) false = G*(t*t) ∧ signal (hidden p t) (four+n) true = G*(-t*(-t)) at ht
  rw [ha.1,ha.2,ht.1,ht.2,neg_mul,mul_neg t t,neg_neg,add_neg_cancel,add_neg_cancel]
  exact ⟨rfl,rfl⟩

theorem later_balance (t : F) (n : TreeN) :
    full (joined p t) (four+n) = quadruple (G*t) := by
  unfold balance quadruple
  rw [(outputs p t n).1,(outputs p t n).2]
  let X := PE.var o
  let Y := PE.var (s o)
  let a := PE.one + Y
  let b := PE.one + -Y
  let d := X*Y + X*Y
  exact polyCheck_sound (lookup [G,t]) (show polyCheck
    (X*(a*a) + -(X*(b*b))) (d+d) = true from by decide +kernel)

theorem sharp (t : F) (n : TreeN) :
    let m := mixed p site u (base p) (hidden p t) (four+n)
    m*m = quadruple (E p (base p)*E p (hidden p t)) := by
  dsimp only
  unfold mixed
  rw [(pure_balances p t n).1,(pure_balances p t n).2,add_zero,neg_zero,add_zero,
    (same_linear_read p t).2.2.1,(same_linear_read p t).2.2.2]
  change full (joined p t) (four+n) * full (joined p t) (four+n) = _
  rw [later_balance]
  unfold quadruple
  let X := PE.var o
  let Y := PE.var (s o)
  let d := X*Y+X*Y
  let e := (X+X)*(X*(Y*Y)+X*(Y*Y))
  exact polyCheck_sound (lookup [G,t]) (show polyCheck
    ((d+d)*(d+d)) ((e+e)+(e+e)) = true from by decide +kernel)

theorem opposite_read (n : TreeN) :
    let a := joined p 𝟙
    let b := joined p (-𝟙)
    B p (base p) a = B p (base p) b ∧ E p a = E p b ∧
    signal a (four+n) true = 𝟘 ∧ signal b (four+n) false = 𝟘 ∧
    signal a (four+n) false = E p a ∧ signal b (four+n) true = E p b ∧
    𝟘 < E p a := by
  have ha : E p (joined p 𝟙) = G*((𝟙+𝟙)*(𝟙+𝟙)) := by
    rw [joined_source,ff_drp_calibrated_source_energy p site rfl u (TreeN.zero_le u),
      add_neg_cancel,mul_zero,mul_zero,add_zero]
  have hb : E p (joined p (-𝟙)) = G*((𝟙+𝟙)*(𝟙+𝟙)) := by
    rw [joined_source,ff_drp_calibrated_source_energy p site rfl u (TreeN.zero_le u),
      neg_neg,add_neg_cancel,mul_zero,mul_zero,zero_add]
  dsimp only
  rw [(same_linear_read p 𝟙).2.1,(same_linear_read p (-𝟙)).2.1,ha,hb,
    (outputs p 𝟙 n).2,(outputs p (-𝟙) n).1,(outputs p 𝟙 n).1,(outputs p (-𝟙) n).2,
    neg_neg,add_neg_cancel,mul_zero,mul_zero]
  have h2 := TreeR.add_lt_add_right (𝟙 : F) TreeR.zero_lt_one
  rw [zero_add] at h2
  have hp := TreeR.lt_trans TreeR.zero_lt_one h2
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,TreeR.mul_pos site_gain.2 (TreeR.mul_pos hp hp)⟩

theorem arm_bound (h : g.arity = o) (x y : V p) (n : TreeN) (d : Bool) :
    let a := read p g f x n d
    let b := read p g f y n d
    let t := B p (lane p g f x n d) (W p g f y n)
    read p g f (A p x y) n d = a+b+(t+t) ∧
    𝟘 ≤ b ∧ b ≤ E p y ∧ t*t ≤ a*b ∧ t*t ≤ E p x*E p y := by
  have bound (z : V p) : read p g f z n d ≤ E p z := by
    have hh := omegaHaarCompletion_reminimize_energy_le p (C g d) (W p g f z n)
    rw [ff_drp_protected_rounds_energy p g h] at hh
    exact hh
  have hl := gram_bound p (lane p g f x n d) (lane p g f y n d)
  rw [lane_pair] at hl
  have hu := gram_bound p (lane p g f x n d) (W p g f y n)
  rw [ff_drp_protected_rounds_energy p g h] at hu
  have hm := TreeR.mul_le_mul_of_nonneg_left (omegaHaarCompletion_energy_nonneg p y) (bound x)
  rw [mul_comm (E p y),mul_comm (E p y)] at hm
  exact ⟨read_add p g f x y n d,omegaHaarCompletion_energy_nonneg p _,bound y,hl,TreeR.le_trans hu hm⟩

private theorem from_square {t e : F} (he : 𝟘 < e) (h : t*t ≤ e*e) : t ≤ e := by
  apply TreeR.le_of_not_lt
  intro ht
  have ha := TreeR.mul_lt_mul_of_pos_left he ht
  have hb := TreeR.mul_lt_mul_of_pos_left (TreeR.lt_trans he ht) ht
  rw [mul_comm e t] at ha
  exact TreeR.not_lt_of_le h (TreeR.lt_trans ha hb)

private theorem square_limit (t b : TreeN → F) (hb : ConvergesTo b 𝟘)
    (ht : ∀ j, t j*t j ≤ b j) : ConvergesTo t 𝟘 := by
  intro k
  have hp := TreeR.zero_lt_ofQ_eps (K := QStar) k
  obtain ⟨q,hq,hq'⟩ := TreeR.exists_rat_between (TreeR.mul_pos hp hp)
  rw [← ofQ_zero] at hq
  obtain ⟨m,hm⟩ := TOField.exists_eps_lt (TreeR.lt_of_ofQ_lt hq)
  obtain ⟨i,hi⟩ := hb m
  refine ⟨i,?_⟩
  intro j hj
  have hu := (hi j hj).1
  rw [zero_add] at hu
  have hv := TreeR.le_trans (ht j) (TreeR.le_trans hu
    (TreeR.le_of_lt (TreeR.lt_trans (ofQ_lt_ofQ hm) hq')))
  have hn : (-t j)*(-t j) ≤ ofQ (eps k)*ofQ (eps k) := by
    rw [neg_mul,mul_neg,neg_neg]
    exact hv
  refine ⟨by rw [zero_add]; exact from_square hp hv,?_⟩
  have hh := TreeR.add_le_add_left (t j) (from_square hp hn)
  rwa [add_neg_cancel] at hh

theorem arm_limit (sites : TreeN → FFLateralSite) (hs : ∀ j, (sites j).arity = o)
    (ports horizons : TreeN → TreeN) (sides : TreeN → Bool)
    (x y : TreeN → V p) (K c : F) (hx : ∀ j, E p (x j) ≤ K)
    (hy : ConvergesTo (fun j => E p (y j)) 𝟘) :
    ConvergesTo (fun j => c * (read p (sites j) (ports j) (A p (x j) (y j)) (horizons j) (sides j)
        + -read p (sites j) (ports j) (x j) (horizons j) (sides j))) 𝟘 := by
  let b := fun j => read p (sites j) (ports j) (y j) (horizons j) (sides j)
  let t := fun j => B p (lane p (sites j) (ports j) (x j) (horizons j) (sides j))
    (W p (sites j) (ports j) (y j) (horizons j))
  have hd := fun j => arm_bound p (sites j) (ports j) (hs j) (x j) (y j) (horizons j) (sides j)
  have hb : ConvergesTo b 𝟘 := by
    intro k
    obtain ⟨i,hi⟩ := hy k
    refine ⟨i,?_⟩
    intro j hj
    have ha := TreeR.add_le_add (hd j).2.1 (TreeR.le_of_lt (TreeR.zero_lt_ofQ_eps k))
    rw [add_zero] at ha
    exact ⟨TreeR.le_trans (hd j).2.2.1 (hi j hj).1,ha⟩
  have hk := TreeR.converges_mul (omegaRealConverges_constant K) hy
  rw [mul_zero] at hk
  have ht : ConvergesTo t 𝟘 := by
    apply square_limit t _ hk
    intro j
    have hh := TreeR.mul_le_mul_of_nonneg_left (omegaHaarCompletion_energy_nonneg p (y j)) (hx j)
    rw [mul_comm (E p (y j)),mul_comm (E p (y j))] at hh
    exact TreeR.le_trans (hd j).2.2.2.2 hh
  have hl := TreeR.converges_mul (omegaRealConverges_constant c)
    (TreeR.converges_add hb (TreeR.converges_add ht ht))
  rw [add_zero,add_zero,mul_zero] at hl
  intro k
  obtain ⟨i,hi⟩ := hl k
  refine ⟨i,?_⟩
  intro j hj
  dsimp only
  have clean (a b z : F) : a+b+(z+z)+ -a = b+(z+z) := by
    rw [add_assoc a b,add_comm (a+_) (-a),← add_assoc,neg_add_cancel,zero_add]
  rw [(hd j).1,clean]
  exact hi j hj

theorem deep_layer_limit (sites : TreeN → FFLateralSite) (hs : ∀ j, (sites j).arity = o)
    (ports horizons : TreeN → TreeN) (sides : TreeN → Bool)
    (x : TreeN → V p) (z : V p) (K c : F) (hx : ∀ j, E p (x j) ≤ K)
    (R : TreeN → List OmegaHaarAnchorIndex) (hd : ∀ j, p3dsLayerDisjoint (R j))
    (hr : ∀ m, ∃ i, ∀ j, TreeN.PathLE i j → ∀ a, InL a (R j) → TreeN.PathLT m (ffSideDepth a.root)) :
    let y := fun j => p3dsLayerSum p (R j) z
    ConvergesTo (fun j => c * (read p (sites j) (ports j) (A p (x j) (y j)) (horizons j) (sides j)
        + -read p (sites j) (ports j) (x j) (horizons j) (sides j))) 𝟘 := by
  apply arm_limit p sites hs ports horizons sides x _ K c hx
  intro k
  obtain ⟨m,hm⟩ := ff_tail_uniform_layer p z k
  obtain ⟨i,hi⟩ := hr m
  refine ⟨i,?_⟩
  intro j hj
  have ha := TreeR.add_le_add (omegaHaarCompletion_energy_nonneg p (p3dsLayerSum p (R j) z))
    (TreeR.le_of_lt (TreeR.zero_lt_ofQ_eps k))
  rw [add_zero] at ha
  exact ⟨by rw [zero_add]; exact hm (R j) (hd j) (hi j hj),ha⟩

theorem pair_error (x y : V p) (n : TreeN) (d : Bool) :
    let t := B p (lane p g f x n d) (W p g f (A p x y) n)
    read p g f y n d + -read p g f x n d = read p g f (A p x y) n d + -(t+t) := by
  dsimp only
  rw [read_add,ff_drp_protected_rounds_add,omegaHaarCompletion_pair_add_right,
    ← lane_pair p g f x x n d,omegaHaarCompletion_pair_self]
  let X := PE.var o
  let Y := PE.var (s o)
  let T := PE.var (s (s o))
  exact polyCheck_sound (lookup [read p g f x n d,read p g f y n d,
    B p (lane p g f x n d) (W p g f y n)])
    (show polyCheck (Y + -X) ((X+Y+(T+T)) + -((X+T)+(X+T))) = true from by decide +kernel)

theorem cancelled_pair (sites : TreeN → FFLateralSite) (hs : ∀ j, (sites j).arity = o)
    (ports horizons : TreeN → TreeN) (sides : TreeN → Bool)
    (x y : TreeN → V p) (q c : F) (hx : ConvergesTo (fun j => E p (x j)) q)
    (hy : ConvergesTo (fun j => E p (A p (x j) (y j))) 𝟘) :
    ConvergesTo (fun j => c * (read p (sites j) (ports j) (y j) (horizons j) (sides j)
        + -read p (sites j) (ports j) (x j) (horizons j) (sides j))) 𝟘 := by
  let z := fun j => A p (x j) (y j)
  let b := fun j => read p (sites j) (ports j) (z j) (horizons j) (sides j)
  let t := fun j => B p (lane p (sites j) (ports j) (x j) (horizons j) (sides j))
    (W p (sites j) (ports j) (z j) (horizons j))
  have hd := fun j => arm_bound p (sites j) (ports j) (hs j) (x j) (z j) (horizons j) (sides j)
  have hb : ConvergesTo b 𝟘 := by
    intro k
    obtain ⟨i,hi⟩ := hy k
    refine ⟨i,?_⟩
    intro j hj
    have ha := TreeR.add_le_add (hd j).2.1 (TreeR.le_of_lt (TreeR.zero_lt_ofQ_eps k))
    rw [add_zero] at ha
    exact ⟨TreeR.le_trans (hd j).2.2.1 (hi j hj).1,ha⟩
  have hk := TreeR.converges_mul hx hy
  rw [mul_zero] at hk
  have ht := square_limit t _ hk (fun j => (hd j).2.2.2.2)
  have hl := TreeR.converges_mul (omegaRealConverges_constant c)
    (TreeR.converges_add hb (TreeR.converges_neg (TreeR.converges_add ht ht)))
  rw [add_zero,neg_zero,add_zero,mul_zero] at hl
  intro k
  obtain ⟨i,hi⟩ := hl k
  refine ⟨i,?_⟩
  intro j hj
  dsimp only
  rw [pair_error]
  exact hi j hj

theorem reference_law (x y z : V p) (n : TreeN) :
    mixed p g f x y n + mixed p g f x z n = mixed p g f x (A p y z) n := by
  rw [cross_formula,cross_formula,cross_formula,ff_drp_protected_rounds_add,
    omegaHaarCompletion_pair_add_right]
  exact add_add_add_comm _ _ _ _

theorem cancelled_contrast (sites : TreeN → FFLateralSite) (hs : ∀ j, (sites j).arity = o)
    (ports horizons : TreeN → TreeN) (x y z : TreeN → V p) (K : F)
    (hx : ∀ j, E p (x j) ≤ K) (hy : ConvergesTo (fun j => E p (A p (y j) (z j))) 𝟘) :
    ConvergesTo (fun j => mixed p (sites j) (ports j) (x j) (y j) (horizons j) +
      mixed p (sites j) (ports j) (x j) (z j) (horizons j)) 𝟘 := by
  have hk := TreeR.converges_mul (omegaRealConverges_constant K) hy
  rw [mul_zero] at hk
  have hd := TreeR.converges_add hk hk
  have hu := TreeR.converges_add hd hd
  rw [add_zero,add_zero] at hu
  apply square_limit _ _ hu
  intro j
  rw [reference_law]
  have hh := TreeR.mul_le_mul_of_nonneg_left (omegaHaarCompletion_energy_nonneg p (A p (y j) (z j))) (hx j)
  rw [mul_comm (E p (A p (y j) (z j))),mul_comm (E p (A p (y j) (z j)))] at hh
  exact TreeR.le_trans (cross_bound p (sites j) (ports j) (hs j) _ _ _)
    (TreeR.add_le_add (TreeR.add_le_add hh hh) (TreeR.add_le_add hh hh))

end CNNA.PaperEHidden
