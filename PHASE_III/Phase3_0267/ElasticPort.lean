import Phase3_0267.Elastic
import Phase3_0267.TwoScales

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open LocalStar.Rootless.PortBridge
namespace CNNA.PaperETemporal.ElasticPort

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "K" => Child (r248Arity o)
local notation "M" => r173RotationMul
local notation "I" => r173RotationInv
local notation "U" => r173RotationOne
local notation "rot" => ffFoilAdjacentCoord
local notation "Ch" => ffFoilAdjacentChart
local notation "A" => r249Base
local notation "D" => r249Deep
local notation "E" => omegaHaarCompletion_energy
local notation "P" => omegaHaarCompletion_reminimize
local notation "J" => omegaHaarCompletion_reflection

abbrev Pair := C × C

def hit (x y : Pair) : Prop :=
  Elastic.future (Elastic.directions x.1 x.2) ∧
  ∃ q, Elastic.normalizes x.1 x.2 q ∧
    y = (Elastic.mix q x.1, Elastic.mix q x.2)

theorem hit_exists (x : Pair) (h : Elastic.future (Elastic.directions x.1 x.2)) :
    ∃ y, hit x y := by
  obtain ⟨q,_,hn⟩ := Elastic.scatter_exists h
  exact ⟨_,h,q,hn,rfl⟩

theorem hit_twice {x y w : Pair} (h : hit x y) (k : hit y w) : w = x := by
  obtain ⟨hx,q,hq,rfl⟩ := h
  obtain ⟨hy,p,hp,rfl⟩ := k
  have he : p = q := Elastic.scatter_unique hy hp (Elastic.scatter_stable hx hq)
  have hu := Elastic.scatter_unit hx hq
  dsimp only
  rw [he,Elastic.mix_involution _ hu,Elastic.mix_involution _ hu]

theorem unbalanced (n : TreeN) : eval (weight (s n)) ≠ eval (weight o) := by
  intro h
  rw [initial_weights.1,eval_const,halfR_agree,weight_eval] at h
  have hxy : (z (s n)).1 * (z (s n)).2 = 𝟘 :=
    add_left_cancel (h.trans (add_zero _).symm)
  apply observable_lag n
  rw [orbit_add]
  let a := z (s n)
  change (a.2*a.1+a.1*a.2)+(a.2*a.1+a.1*a.2) = 𝟘
  change a.1*a.2 = 𝟘 at hxy
  rw [mul_comm a.2,hxy,add_zero,add_zero]

theorem no_isolated_orbit (x : TreeN → Pair) (h : ∀ n, hit (x n) (x (s n)))
    (observe : Pair → F) : ¬ (∀ n, observe (x n) = eval (weight n)) := by
  intro hobs
  have he := hit_twice (h o) (h (s o))
  apply unbalanced (s o)
  rw [← hobs,← hobs,he]

theorem base_mirror (p : N) (b : TreeN) (c : Child (r248Arity b)) (x y : F) :
    J p (A p b) (Ch p b c x y) = Ch p b c x (-y) := by
  apply omegaHaarCompletion_pair_ext p
  intro v
  rw [omegaHaarCompletion_pair_reflection_right,ff_foil_base_cut_on_chart]
  unfold ffFoilAdjacentChart omegaHaarSpectralPlane
  simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
    zero_mul,add_zero,omegaRealTwo_mul_eq_add,neg_mul]
  rw [neg_add,add_assoc,← add_assoc (_ * _) (-(_ * _)),add_neg_cancel,zero_add]

theorem first_mix (p : N) (b : TreeN) (c : Child (r248Arity b)) (x y : F) :
    let a := Elastic.mix (I (rot b)) (x,y)
    J p (D p b (s b) [c]) (Ch p b c x y) = Ch p b c a.1 a.2 := by
  let t := J p (D p b (s b) [c]) (Ch p b c x y)
  let a := M (rot b) (x,y)
  have hs : J p (A p b) t = Ch p b c a.1 a.2 := by
    have hh := ff_foil_adjacent_actual_iterate p b c TreeN.one x y
    dsimp only at hh
    change J p (A p b) t = Ch p b c (M (M (rot b) U) (x,y)).1
      (M (M (rot b) U) (x,y)).2 at hh
    rwa [r173Rotation_mul_one] at hh
  have h := congrArg (J p (A p b)) hs
  rw [omegaHaarCompletion_reflection_involution,base_mirror] at h
  have hq : Elastic.mix (I (rot b)) (x,y) = I a := by
    unfold Elastic.mix a r173RotationInv r173RotationMul
    dsimp only
    rw [neg_mul,mul_neg,neg_neg,neg_mul,mul_neg,neg_add]
  dsimp only
  rw [hq]
  exact h

theorem second_mix (p : N) (b : TreeN) (c : Child (r248Arity b)) (x y : F) :
    let a := Elastic.mix U (x,y)
    J p (A p b) (Ch p b c x y) = Ch p b c a.1 a.2 := by
  dsimp only
  rw [base_mirror,Elastic.mix,r173Rotation_mul_comm U,r173Rotation_mul_one]
  rfl

theorem two_mirrors (b : TreeN) (r : C) :
    Elastic.mix U (Elastic.mix (I (rot b)) r) = M (rot b) r := by
  unfold Elastic.mix
  rw [r173Rotation_mul_comm U,r173Rotation_mul_one]
  unfold r173RotationInv r173RotationMul
  dsimp only
  rw [neg_mul,mul_neg,neg_neg,neg_mul,mul_neg,← neg_add,neg_neg]

def orbit (p : N) (c : K) (n : TreeN) : H p :=
    omegaHaarCompletion_responseIterate p (A p o) (D p o (s o) [c]) n
      (Ch p o c 𝟙 𝟘)

def baseRead (p : N) (c : K) (n : TreeN) :=
    E p (P p (A p o) (orbit p c n))

theorem state (p : N) (c : K) (n : TreeN) :
    orbit p c n = Ch p o c (z n).1 (z n).2 := by
  unfold orbit
  rw [ff_foil_adjacent_actual_iterate]
  change Ch p o c (M (r240Powers (rot o) n) U).1 (M (r240Powers (rot o) n) U).2 = _
  rw [r173Rotation_mul_one,← phase_power c]
  rfl

theorem untouched (p : N) (c : K) (n : TreeN) : E p (orbit p c n) = 𝟙 := by
  rw [state,← omegaHaarCompletion_pair_self,ff_foil_adjacent_chart_pair]
  exact phase_unit c n

theorem read (p : N) (c : K) (n : TreeN) :
    baseRead p c n = (z n).1*(z n).1 := by
  unfold baseRead
  rw [state,ff_foil_base_cut_on_chart,← omegaHaarCompletion_pair_self,
      ff_foil_adjacent_chart_pair,zero_mul,add_zero]

private theorem coordinate (a b x y : F) :
    (a*x + -(b*y))*(a*x + -(b*y)) =
      (a*a + -(b*b)) * (x*x) + b*b*(x*x+y*y) + -((b*a+a*b)*(x*y)) := by
  let a' := PE.var o
  let b' := PE.var (s o)
  let x' := PE.var (s (s o))
  let y' := PE.var (s (s (s o)))
  exact polyCheck_sound (lookup [a,b,x,y]) (show polyCheck
    ((a'*x' + -(b'*y'))*(a'*x' + -(b'*y')))
    ((a'*a' + -(b'*b')) * (x'*x') + b'*b'*(x'*x'+y'*y') + -((b'*a'+a'*b')*(x'*y'))) = true
    from by decide +kernel)

def traceLaw (X Y w : F) : Prop :=
  Y = cl104A o*X + cl104S o*cl104S o + -(cl104Beta o*(w + -c109Half))

theorem orbit_weight (p : N) (c : K) (n : TreeN) :
    traceLaw (baseRead p c n) (baseRead p c (s n)) (eval (weight n)) := by
  have hu : (z n).1*(z n).1+(z n).2*(z n).2 = 𝟙 := phase_unit c n
  unfold traceLaw
  rw [read,read,advance c,weight_eval,add_right_comm c109Half,add_neg_cancel,zero_add]
  have h := coordinate (cl104C o) (cl104S o) (z n).1 (z n).2
  rw [hu,mul_one] at h
  exact h

theorem weight_iff (p : N) (c : K) (n : TreeN) (w : F) :
    traceLaw (baseRead p c n) (baseRead p c (s n)) w ↔ w = eval (weight n) := by
  constructor
  · intro h
    have u := orbit_weight p c n
    unfold traceLaw at h u
    have h₁ := add_left_cancel (h.symm.trans u)
    have h₂ := congrArg Neg.neg h₁
    rw [neg_neg,neg_neg] at h₂
    exact add_right_cancel (TreeR.mul_left_cancel_of_ne (cl104_beta_ne_zero o) h₂)
  · intro h
    rw [h]
    exact orbit_weight p c n

theorem matched (q r : C) (hq : r173RotationUnit q) (hr : r173RotationUnit r) :
    hit (r,Elastic.mix q r) (Elastic.mix q r,r) := by
  have hr' : r173RotationNorm r = 𝟙 := hr
  have hl : r173RotationNorm (Elastic.mix q r) = 𝟙 := (Elastic.mix_norm q hq r).trans hr'
  have h1 : r84C_sqrtR (𝟙 : F) = 𝟙 :=
    r83C_nonneg_square_root_unique _ _ (r84C_sqrtR_nonneg _) (TreeR.le_of_lt TreeR.zero_lt_one)
      (by rw [r84C_sqrtR_square _ (TreeR.le_of_lt TreeR.zero_lt_one),mul_one])
  refine ⟨?_,q,?_,?_⟩
  · change 𝟘 < r173RotationNorm r ∧ 𝟘 < r173RotationNorm (Elastic.mix q r)
    rw [hr',hl]
    exact ⟨TreeR.zero_lt_one,TreeR.zero_lt_one⟩
  · change r179ComplexScale (r84C_sqrtR (r173RotationNorm r*r173RotationNorm (Elastic.mix q r))) q =
      M r (Elastic.mix q r)
    rw [hr',hl,mul_one,h1,Elastic.mix,← r173Rotation_mul_assoc,r173Rotation_mul_comm r q,
      r173Rotation_mul_assoc,r173Rotation_mul_inv r hr,r173Rotation_mul_one]
    change (𝟙*q.1,𝟙*q.2)=q
    rw [one_mul,one_mul]
  · dsimp only
    rw [Elastic.mix_involution q hq]

local notation "mouth" => (ffBufferRead apparatus.node apparatus.arity apparatus.out)
local notation "other" => (ffRecordForeign apparatus TreeN.one)
def center : N := (mouth).root

def portRead (p : N) (n : TreeN) :=
  E p (P p mouth (omegaHaarCompletion_responseIterate p mouth other n (port p 𝟙 𝟘)))

theorem port_trace (p : N) (n : TreeN) :
    portRead p n = baseRead center apparatus.out n := by
  unfold portRead
  rw [actual_port,← omegaHaarCompletion_reminimize_rebase,omegaHaarCompletion_energy_rebase]
  unfold baseRead
  rw [state center apparatus.out n]
  rfl

theorem port_decodes (p : N) (n : TreeN) (w : F) :
    traceLaw (portRead p n) (portRead p (s n)) w ↔ w = eval (weight n) := by
  rw [port_trace,port_trace]
  exact weight_iff center apparatus.out n w

theorem recovered_registers (p t : N) (k n : TreeN) (w : F)
    (h : traceLaw (portRead p k) (portRead p (s k)) w) :
    let en := E t (ffDRPSourceOnly t apparatus TreeN.one (lobe k) (otherLobe k))
    𝟘 < en ∧ ffDRPRecordE t apparatus TreeN.one (lobe k) (otherLobe k) n false = en*w ∧
      ffDRPRecordE t apparatus TreeN.one (lobe k) (otherLobe k) n true = en*(𝟙 + -w) := by
  have hs := RegisterTransfer.calibrated_phase_weight t apparatus rfl TreeN.one
    (TreeN.zero_le TreeN.one) apparatus.out k n
  have ht : eval (weight k)+eval (counterWeight k) = 𝟙 := rotor_input k
  have hh : 𝟙 + -eval (weight k) = eval (counterWeight k) := by
    rw [← ht,add_right_comm,add_neg_cancel,zero_add]
  rw [(port_decodes p k w).mp h,hh]
  exact ⟨(input_binding t k).1,hs.2.1,hs.2.2⟩

local notation "a" => (cl104A o)
local notation "b" => (-(cl104Beta o))

theorem slope_pos : 𝟘 < a ∧ 𝟘 < b := by
  let h := halfPower (s (s TreeN.one))
  have hh : 𝟘 < h := eps_pos _
  have aux {x y : QStar} (hx : 𝟘 < x) (hy : 𝟘 < y) : 𝟘 < x+y := by
    have hs := TOField.add_lt_add_right y hx
    rw [zero_add] at hs
    exact TOField.lt_trans hy hs
  have hp {x : QStar} (hx : 𝟘 < x) : 𝟘 < ofQ x := by
    have hs := TreeR.ofQ_lt_ofQ hx
    rwa [ofQ_zero] at hs
  rw [binary_channels.1,binary_channels.2,ofQ_neg,neg_mul,neg_neg]
  exact ⟨hp hh,TreeR.mul_pos (hp (aux (aux hh hh) hh)) r162SqrtSevenReal_pos⟩

theorem solve (X Y : F) : ∃ w, traceLaw X Y w ∧ ∀ v, traceLaw X Y v → v = w := by
  obtain ⟨d,hd⟩ := TreeR.exists_inv_of_apart (x := b) (Or.inr slope_pos.2)
  let t := a*X+cl104S o*cl104S o
  let w := d*(Y + -t) + c109Half
  have hh : traceLaw X Y w := by
    change Y = t + -(cl104Beta o * (d*(Y + -t) + c109Half + -c109Half))
    rw [add_assoc (d * _),add_neg_cancel,add_zero,← neg_mul,← mul_assoc b d,hd,one_mul,
      add_comm Y,← add_assoc,add_neg_cancel,zero_add]
  refine ⟨w,hh,?_⟩
  intro v hv
  unfold traceLaw at hh hv
  have h := congrArg Neg.neg (add_left_cancel (hv.symm.trans hh))
  rw [neg_neg,neg_neg] at h
  exact add_right_cancel (TreeR.mul_left_cancel_of_ne (cl104_beta_ne_zero o) h)

theorem discrepancy {X Y w X' Y' w' : F} (h : traceLaw X Y w) (g : traceLaw X' Y' w') :
    b*(w+ -w') = a*(X'+ -X)+(Y+ -Y') := by
  unfold traceLaw at h g
  rw [h,g]
  let r := PE.var o
  let q := PE.var (s o)
  let t := PE.var (s (s o))
  let m := PE.var (s (s (s o)))
  let x := PE.var (s (s (s (s o))))
  let y := PE.var (s (s (s (s (s o)))))
  let v := PE.var (s (s (s (s (s (s o))))))
  let u := PE.var (s (s (s (s (s (s (s o)))))))
  exact polyCheck_sound (lookup [a,cl104Beta o,cl104S o*cl104S o,c109Half,X,X',w,w'])
    (show polyCheck ((-q)*(v+ -u))
      (r*(y+ -x)+((r*x+t+ -(q*(v+ -m)))+ -(r*y+t+ -(q*(u+ -m))))) = true
    from by decide +kernel)

def band (x y e : F) : Prop := x+ -y ≤ e ∧ y+ -x ≤ e

theorem stability {X Y w X' Y' w' e f : F} (h : traceLaw X Y w) (g : traceLaw X' Y' w')
    (hx : band X X' e) (hy : band Y Y' f) : band (b*w) (b*w') (a*e+f) := by
  have ha := TreeR.le_of_lt slope_pos.1
  constructor
  · rw [← mul_neg,← left_distrib,discrepancy h g]
    exact TreeR.add_le_add (TreeR.mul_le_mul_of_nonneg_left ha hx.2) hy.1
  · rw [← mul_neg,← left_distrib,discrepancy g h]
    exact TreeR.add_le_add (TreeR.mul_le_mul_of_nonneg_left ha hx.1) hy.2

local notation "c0" => (cl104C o)
local notation "S" => r162SqrtSevenReal
local notation "cnt" => (natCast : TreeN → QStar)

private theorem pairs (x y r q : F) :
    (x*r+y*q)*(x*r + -(y*q)) =
      x*x*(r*r+q*q)+r*r*(x*x+y*y) + -((x*x+y*y)*(r*r+q*q)) := by
  let X := PE.var o
  let Y := PE.var (s o)
  let R := PE.var (s (s o))
  let Q := PE.var (s (s (s o)))
  exact polyCheck_sound (lookup [x,y,r,q])
    (show polyCheck ((X*R+Y*Q)*(X*R + -(Y*Q)))
      (X*X*(R*R+Q*Q)+R*R*(X*X+Y*Y) + -((X*X+Y*Y)*(R*R+Q*Q))) = true
    from by decide +kernel)

theorem product (p : N) (k : TreeN) :
    c0*v k = portRead p k + portRead p (s k) + -𝟙 := by
  have hd : M (z k) (I (z (s k))) = I (rot o) := by
    rw [retreat apparatus.out k,r173Rotation_mul_assoc,r173Rotation_mul_inv (z (s k)) (phase_unit apparatus.out (s k)),
      r173Rotation_mul_one]
  have hc : (z k).1*(z (s k)).1+(z k).2*(z (s k)).2 = c0 := by
    have hh := congrArg Prod.fst hd
    change (z k).1*(z (s k)).1 + -((z k).2* -(z (s k)).2) = c0 at hh
    rwa [mul_neg,neg_neg] at hh
  have hu (j : TreeN) : (z j).1*(z j).1 + (z j).2*(z j).2 = 𝟙 := phase_unit apparatus.out j
  rw [port_trace,port_trace,read center apparatus.out,read center apparatus.out,← hc]
  change _ * ((z k).1*(z (s k)).1 + -((z k).2*(z (s k)).2)) = _
  rw [pairs,hu,hu,mul_one,mul_one,mul_one]

def shift (k : TreeN) :=
  eval (weightPrefix weight (s k)) + -(ofQ (cnt (s k))*c109Half)

theorem summed (k : TreeN) : S*shift k = c0 + -v k := by
  induction k with
  | nil =>
    have hz : z o = U := phase_power apparatus.out o
    have hv : v o = c0 := by
      unfold v
      rw [advance apparatus.out,hz,r173Rotation_mul_one,r173Rotation_mul_comm,r173Rotation_mul_one]
      rfl
    change S*(eval (qadd (qconst 𝟘) (weight o)) + -(ofQ (cnt TreeN.one)*c109Half)) = c0 + -v o
    rw [eval_add,eval_const,ofQ_zero,zero_add,initial_weights.1,eval_const,halfR_agree,natCast_one,
      ofQ_one,one_mul,add_neg_cancel,mul_zero,hv,add_neg_cancel]
  | cons d k ih =>
    cases d
    have hh : shift (s k) = shift k + (z (s k)).1*(z (s k)).2 := by
      change eval (qadd (weightPrefix weight (s k)) (weight (s k))) +
        -(ofQ (cnt (s (s k)))*c109Half) = _
      rw [eval_add,weight_eval,← TreeN.add_one (s k),natCast_add,natCast_one,ofQ_add,ofQ_one,
        right_distrib,one_mul,neg_add,add_add_add_comm,add_comm c109Half,add_assoc (_ * _),
        add_neg_cancel,add_zero]
      rfl
    change S * shift (s k) = c0 + -v (s k)
    rw [hh,left_distrib,ih,← harmonic_drop apparatus.out,← add_assoc,add_assoc c0,
      neg_add_cancel,add_zero]

theorem endpoint (p : N) (k : TreeN) :
    (c0*S)*shift k = (c0*c0 + 𝟙) + -(portRead p k + portRead p (s k)) := by
  rw [mul_assoc,summed,left_distrib,mul_neg,product,neg_add,neg_neg,add_comm (-(_ + _)),← add_assoc]

def gain : F := -(c0*S)
def midpoint (k : TreeN) : F := ofQ (cnt (s k))*c109Half
def endpointLaw (X Y d : F) : Prop := gain*d = (X+Y) + -(c0*c0+𝟙)

theorem gain_pos : 𝟘 < gain := by
  have hc : c0 = ofQ phaseC := binary_first
  have h : 𝟘 < threeQuarterQ :=
    TOField.lt_trans (show 𝟘 < quarterQ from eps_pos (s TreeN.one))
      (TOField.lt_add_of_pos_right (show 𝟘 < halfQ from eps_pos TreeN.one))
  have hp := TreeR.ofQ_lt_ofQ h
  rw [ofQ_zero] at hp
  unfold gain
  rw [hc,phaseC,ofQ_neg,neg_mul,neg_neg]
  exact TreeR.mul_pos hp r162SqrtSevenReal_pos

theorem endpoint_iff (p : N) (k : TreeN) (d : F) :
    endpointLaw (portRead p k) (portRead p (s k)) d ↔ d = shift k := by
  have ht : endpointLaw (portRead p k) (portRead p (s k)) (shift k) := by
    unfold endpointLaw gain
    rw [neg_mul,endpoint,neg_add,neg_neg,add_comm]
  constructor
  · intro h
    have hn : gain ≠ 𝟘 := by
      intro he
      apply TreeR.not_lt_of_le (TreeR.le_refl (𝟘 : F))
      exact he ▸ gain_pos
    exact TreeR.mul_left_cancel_of_ne hn (h.trans ht.symm)
  · intro h
    rw [h]
    exact ht

theorem endpoint_discrepancy {X Y d X' Y' d' : F}
    (h : endpointLaw X Y d) (g : endpointLaw X' Y' d') :
    gain*d + -(gain*d') = (X+ -X')+(Y+ -Y') := by
  rw [h,g,add_sub_add_right,neg_add,add_add_add_comm]

theorem endpoint_stability {X Y d X' Y' d' e f : F}
    (h : endpointLaw X Y d) (g : endpointLaw X' Y' d')
    (hx : band X X' e) (hy : band Y Y' f) : band (gain*d) (gain*d') (e+f) := by
  unfold band
  rw [endpoint_discrepancy h g,endpoint_discrepancy g h]
  exact ⟨TreeR.add_le_add hx.1 hy.1,TreeR.add_le_add hx.2 hy.2⟩

theorem both_ledgers (k : TreeN) :
    eval (weightPrefix weight (s k)) = midpoint k + shift k ∧
    eval (weightPrefix counterWeight (s k)) = midpoint k + -shift k := by
  have hh : midpoint k + midpoint k = ofQ (cnt (s k)) := by
    unfold midpoint
    rw [← left_distrib,← halfR_agree,← ofQ_add,half_double,ofQ_one,mul_one]
  have ha : eval (weightPrefix weight (s k)) = midpoint k + shift k := by
    unfold shift midpoint
    rw [add_left_comm,add_neg_cancel,add_zero]
  refine ⟨ha,?_⟩
  apply add_left_cancel («a» := eval (weightPrefix weight (s k)))
  rw [joint_prefix rotor_input,ha,add_add_add_comm,add_neg_cancel,add_zero,hh]

theorem run_totals (k : TreeN) :
    let l := run 𝟘 weight (s k)
    let r := run 𝟘 counterWeight (s k)
    ofQ (cnt l.1) + eval l.2 = midpoint k + shift k ∧
    ofQ (cnt r.1) + eval r.2 = midpoint k + -shift k := by
  dsimp only
  rw [run_ledger,run_ledger,ofQ_zero,zero_add,zero_add]
  exact both_ledgers k

end CNNA.PaperETemporal.ElasticPort
