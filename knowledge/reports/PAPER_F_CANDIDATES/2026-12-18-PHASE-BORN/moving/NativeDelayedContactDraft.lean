import NativeO6ConcurrentDraft

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent CNNA.PaperFNativeSampling
namespace CNNA.DelayedContact
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
set_option maxHeartbeats 1000000
variable (p : N) (c : Ports) (b : TreeN)
local notation "g" => c.g.first
local notation "h" => c.g.second
local notation "X" => ffLateralOut p g
local notation "Y" => ffLateralOut p h
local notation "U" => cl104U p g c.k
local notation "T" => ewBridgeOutletStep p g c.k b
local notation "L" => ffLateralLimit p g false
local notation "M" => ffLateralLimit p h false
local notation "aa" => cl104A b
local notation "q" => cl104Beta b

def refl (n : TreeN) (r t : F) (z : V p) : V p :=
    ffFoilCellReflect p c.g.first.node c.g.first.arity c.g.first.out c.g.second.out n o r t z

def cell (n : TreeN) (z : V p) : V p :=
    refl p c n (cl104S b) (-cl104C b) (refl p c n 𝟘 𝟙 z)

theorem cross (i j : TreeN) : B p (X i) (Y j) = 𝟘 :=
    ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.g.first.out c.g.second.out
        (fun e => c.g.outOut (congrArg Child.idx e)) i j

theorem cross_rev (i j : TreeN) : B p (Y j) (X i) = 𝟘 := by
    rw [omegaHaarCompletion_pair_comm,cross p c]

theorem reflect_pair_read (n : TreeN) (r t : F) (x z : V p) :
    B p z (refl p c n r t x) =
        B p z x + -((omegaRealTwo * (r*B p (X n) x + t*B p (Y o) x)) *
            (r*B p z (X n)+t*B p z (Y o))) := by
    unfold refl ffFoilCellReflect ffFoilCellMixNormal ffOutletRankReflection
    simp only [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
        omegaHaarCompletion_pair_add_right]
    rfl

theorem cell_pair (n : TreeN) (x z : V p) :
    B p (cell p c b n x) (cell p c b n z) = B p x z := by
    have hu : cl104S b*cl104S b + (-cl104C b)*(-cl104C b) = 𝟙 := by
        rw [neg_mul_neg,add_comm,cl104_unit]
    unfold cell refl
    rw [ff_foil_cell_reflect_pair p c.g.first.node c.g.first.arity c.g.first.out c.g.second.out
        (fun e => c.g.outOut (congrArg Child.idx e)) n o _ _ hu,
        ff_foil_cell_reflect_pair p c.g.first.node c.g.first.arity c.g.first.out c.g.second.out
        (fun e => c.g.outOut (congrArg Child.idx e)) n o _ _ cl104_zero_one_norm]

theorem cell_left (n : TreeN) :
    cell p c b n (X n) = A p (S p aa (X n)) (S p q (Y o)) := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    unfold cell
    simp only [reflect_pair_read,cl104_gVV,cross p c,cross_rev p c,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        mul_zero,zero_mul,mul_one,one_mul,add_zero,zero_add,neg_zero]
    unfold cl104A cl104Beta cl104C cl104S omegaRealTwo
    exact cl104_alg_rot_u _ _ _ _ (cl104_unit b)

theorem cell_right (n : TreeN) :
    cell p c b n (Y o) = A p (S p (-q) (X n)) (S p aa (Y o)) := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    unfold cell
    simp only [reflect_pair_read,cl104_gVV,cross p c,cross_rev p c,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        mul_zero,zero_mul,mul_one,one_mul,add_zero,zero_add,neg_zero]
    unfold cl104A cl104Beta cl104C cl104S omegaRealTwo
    exact cl104_alg_rot_v _ _ _ _ (cl104_unit b)

theorem cell_read (n : TreeN) (z : V p) :
    B p (X n) (cell p c b n z) = aa*B p (X n) z + -(q*B p (Y o) z) ∧
    B p (Y o) (cell p c b n z) = q*B p (X n) z + aa*B p (Y o) z := by
    have hu := cell_pair p c b n (X n) z
    have hv := cell_pair p c b n (Y o) z
    rw [cell_left,omegaHaarCompletion_pair_add_left,
        omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_left] at hu
    rw [cell_right,omegaHaarCompletion_pair_add_left,
        omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_left] at hv
    rw [← hu,← hv]
    generalize B p (X n) (cell p c b n z) = x
    generalize B p (Y o) (cell p c b n z) = y
    let i := PE.var o
    let j := PE.var (s o)
    let t := PE.var (s (s o))
    let w := PE.var (s (s (s o)))
    let m := i*t+j*w
    let l := (-j)*t+i*w
    constructor
    · symm
      have hh := polyCheck_sound (lookup [aa,q,x,y]) (show polyCheck
          (i*m+ -(j*l)) ((j*j+i*i)*t) = true from by decide +kernel)
      change aa*(aa*x+q*y)+ -(q*((-q)*x+aa*y)) = (q*q+aa*aa)*x at hh
      rw [cl104_beta_sq,one_mul] at hh
      exact hh
    · symm
      have hh := polyCheck_sound (lookup [aa,q,x,y]) (show polyCheck
          (j*m+i*l) ((j*j+i*i)*w) = true from by decide +kernel)
      change q*(aa*x+q*y)+aa*((-q)*x+aa*y) = (q*q+aa*aa)*y at hh
      rw [cl104_beta_sq,one_mul] at hh
      exact hh

theorem cell_spectator (n : TreeN) (z : V p) (hx : B p (X n) z = 𝟘)
    (hy : B p (Y o) z = 𝟘) : cell p c b n z = z := by
    unfold cell refl
    rw [ff_foil_cell_reflect_spectator p c.g.first.node c.g.first.arity c.g.first.out c.g.second.out n o 𝟘 𝟙 z hx hy,
        ff_foil_cell_reflect_spectator p c.g.first.node c.g.first.arity c.g.first.out c.g.second.out n o _ _ z hx hy]

theorem cell_spectator_read (n : TreeN) (x z : V p) (hx : B p (X n) x = 𝟘)
    (hy : B p (Y o) x = 𝟘) : B p x (cell p c b n z) = B p x z := by
    have hh := cell_pair p c b n x z
    rw [cell_spectator p c b n x hx hy] at hh
    exact hh

theorem shift_y (j : TreeN) : L (Y j) = Y j := by
    have hh := ff_lateral_other_cut_fixed p g false c.g.second.out (Ne.symm c.g.outOut)
        (Ne.symm c.g.inOut) (Y j)
    change ffLateralLimit p g false
        (omegaHaarCompletion_reminimize p (ffBufferRead c.g.first.node c.g.first.arity c.g.second.out) (Y j)) =
        omegaHaarCompletion_reminimize p (ffBufferRead c.g.first.node c.g.first.arity c.g.second.out) (Y j) at hh
    rw [show omegaHaarCompletion_reminimize p (ffBufferRead c.g.first.node c.g.first.arity c.g.second.out) (Y j) =
        Y j from ff_buffer_read_same p c.g.first.node c.g.first.arity c.g.second.out j] at hh
    exact hh

theorem shift_x (j : TreeN) : M (X j) = X j := by
    have hh := ff_lateral_other_cut_fixed p h false c.g.first.out c.g.outOut c.g.outIn (X j)
    rw [show omegaHaarCompletion_reminimize p (ffBufferRead c.g.second.node c.g.second.arity c.g.first.out) (X j) =
        X j from ff_buffer_read_same p c.g.first.node c.g.first.arity c.g.first.out j] at hh
    exact hh

theorem shift_reflect (n : TreeN) (r t : F) (x : V p) :
    L (refl p c n r t x) = refl p c (s n) r t (L x) := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    let z₀ := ffLateralLimit p g true z
    have hz : L z₀ = z := ff_lateral_limit_inverse p g true z
    have hx := ff_lateral_limit_pair p g false z₀ (refl p c n r t x)
    rw [hz,reflect_pair_read] at hx
    rw [hx,reflect_pair_read]
    have h₁ := ff_lateral_limit_pair p g false (X n) x
    have h₂ := ff_lateral_limit_pair p g false (Y o) x
    have h₃ := ff_lateral_limit_pair p g false z₀ (X n)
    have h₄ := ff_lateral_limit_pair p g false z₀ (Y o)
    have h₅ := ff_lateral_limit_pair p g false z₀ x
    rw [(ff_lateral_limit_arrows p g n).2.1] at h₁ h₃
    rw [shift_y p c] at h₂ h₄
    rw [hz] at h₃ h₄ h₅
    rw [h₁,h₂,h₃,h₄,h₅]

theorem shifted_contact (n : TreeN) (x : V p) :
    L (cell p c b n x) = cell p c b (s n) (L x) := by
    unfold cell
    rw [shift_reflect,shift_reflect]

def round (z : V p) : V p := M (cell p c b (s o) (T z))

theorem round_pair (x z : V p) :
    B p (round p c b x) (round p c b z) = B p x z := by
    unfold round
    rw [ff_lateral_limit_pair,cell_pair,cl104_step_pair p g c.k c.ko]

theorem round_reads (z : V p) :
    let f := q*B p U z + aa*B p (X o) z
    let y := B p (Y o) z
    B p (X (s o)) (round p c b z) = aa*f + -(q*y) ∧
    B p (Y (s o)) (round p c b z) = q*f + aa*y := by
    dsimp only
    have hx := ff_lateral_limit_pair p h false (X (s o)) (cell p c b (s o) (T z))
    have hy := ff_lateral_limit_pair p h false (Y o) (cell p c b (s o) (T z))
    rw [shift_x p c] at hx
    rw [(ff_lateral_limit_arrows p h o).2.1] at hy
    unfold round
    rw [hx,hy]
    have hf := (single p g c.k c.ko c.ki b z).2
    have ht := cross_read p g c.k c.ko b z c.g.second.out (Ne.symm c.g.outOut) (Ne.symm c.g.inOut) c.lo o
    change B p (Y o) (T z) = B p (Y o) z at ht
    have he := cell_read p c b (s o) (T z)
    rw [hf,ht] at he
    exact he

theorem bank_cross (j : TreeN) : B p U (Y j) = 𝟘 :=
    ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.k c.g.second.out (fun e => c.lo (congrArg Child.idx e)) o j

theorem round_bank (z : V p) :
    B p U (round p c b z) = aa*B p U z + -(q*B p (X o) z) := by
    have hu := ff_lateral_other_cut_fixed p h false c.k c.lo c.li U
    rw [show omegaHaarCompletion_reminimize p (ffBufferRead c.g.second.node c.g.second.arity c.k) U = U from
        ff_buffer_read_same p c.g.first.node c.g.first.arity c.k o] at hu
    have hh := ff_lateral_limit_pair p h false U (cell p c b (s o) (T z))
    rw [hu] at hh
    unfold round
    rw [hh,cell_spectator_read p c b (s o) U (T z) (cl104_gVU p g c.k c.ko _) (by
        rw [omegaHaarCompletion_pair_comm,bank_cross p c])]
    exact (single p g c.k c.ko c.ki b z).1

theorem round_empty (z : V p) :
    B p (X o) (round p c b z) = B p (ffLateralIn p g o) z ∧
    B p (Y o) (round p c b z) = B p (ffLateralIn p h o) z := by
    have h₁ := ff_lateral_limit_pair p h false (X o) (cell p c b (s o) (T z))
    rw [shift_x p c] at h₁
    have h₂ := ff_lateral_limit_pair p h false (ffLateralIn p h o) (cell p c b (s o) (T z))
    rw [(ff_lateral_limit_arrows p h o).1] at h₂
    unfold round
    rw [h₁,h₂]
    constructor
    · rw [cell_spectator_read p c b (s o) (X o) (T z)
          (cl104_gVVne p g (s o) o (TreeN.succ_ne_zero o)) (cross_rev p c o o)]
      have hh := cl104_step_pair p g c.k c.ko b (ffLateralIn p g o) z
      rw [cl104_step_w0 p g c.k c.ki] at hh
      exact hh
    · have hxy : B p (X (s o)) (ffLateralIn p h o) = 𝟘 :=
          ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.g.first.out c.g.second.inlet
              (fun e => c.g.outIn (congrArg Child.idx e)) _ _
      rw [cell_spectator_read p c b (s o) (ffLateralIn p h o) (T z) hxy (cl104_gVW p h o o)]
      exact cross_read p g c.k c.ko b z c.g.second.inlet (Ne.symm c.g.outIn) (Ne.symm c.g.inIn) c.li o

def prep (x y : F) : V p := A p (S p x U) (S p y (Y o))

theorem prep_reads (x y : F) :
    B p U (prep p c x y) = x ∧ B p (X o) (prep p c x y) = 𝟘 ∧
    B p (Y o) (prep p c x y) = y ∧
    B p (ffLateralIn p g o) (prep p c x y) = 𝟘 ∧
    B p (ffLateralIn p h o) (prep p c x y) = 𝟘 := by
    have hyu : B p (Y o) U = 𝟘 := by rw [omegaHaarCompletion_pair_comm,bank_cross p c]
    have hwy : B p (ffLateralIn p g o) (Y o) = 𝟘 :=
        ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.g.first.inlet c.g.second.out
            (fun e => c.g.inOut (congrArg Child.idx e)) o o
    have hwu : B p (ffLateralIn p h o) U = 𝟘 :=
        ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.g.second.inlet c.k
            (fun e => c.li (congrArg Child.idx e.symm)) o o
    unfold prep
    simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        cl104_gUU,cl104_gVU p g c.k c.ko,cl104_gVV,cl104_gWU p g c.k c.ki,
        bank_cross p c,hyu,cross p c,hwy,hwu,cl104_gWV,mul_one,mul_zero,add_zero,zero_add,and_self]

theorem prep_energy (x y : F) : B p (prep p c x y) (prep p c x y) = x*x+y*y := by
    have hh := prep_reads p c x y
    change B p (prep p c x y) (A p (S p x U) (S p y (Y o))) = _
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_comm p (prep p c x y) U,
        omegaHaarCompletion_pair_comm p (prep p c x y) (Y o),hh.1,hh.2.2.1]

theorem first_contact (x y : F) :
    B p (X (s o)) (round p c b (prep p c x y)) = aa*(q*x)+ -(q*y) ∧
    B p (Y (s o)) (round p c b (prep p c x y)) = q*(q*x)+aa*y ∧
    B p U (round p c b (prep p c x y)) = aa*x ∧
    B p (X o) (round p c b (prep p c x y)) = 𝟘 ∧
    B p (Y o) (round p c b (prep p c x y)) = 𝟘 := by
    obtain ⟨hu,hx,hy,hi,hj⟩ := prep_reads p c x y
    have hr := round_reads p c b (prep p c x y)
    dsimp only at hr
    rw [hu,hx,hy,mul_zero,add_zero] at hr
    have hb := round_bank p c b (prep p c x y)
    rw [hu,hx,mul_zero,neg_zero,add_zero] at hb
    have he := round_empty p c b (prep p c x y)
    rw [hi,hj] at he
    exact ⟨hr.1,hr.2,hb,he.1,he.2⟩

theorem first_silent :
    let z := prep p c aa (-(q*q))
    B p (X (s o)) (round p c b z) = q ∧
    B p (Y (s o)) (round p c b z) = 𝟘 := by
    dsimp only
    obtain ⟨hl,hr,_⟩ := first_contact p c b aa (-(q*q))
    rw [hl,hr,mul_neg,neg_neg]
    constructor
    · rw [← mul_assoc aa q aa,mul_comm aa q,mul_assoc q aa aa,← left_distrib, add_comm (aa*aa),cl104_beta_sq,mul_one]
    · rw [← mul_assoc,mul_comm (q*q) aa,mul_neg,add_neg_cancel]

theorem both_next :
    let z := round p c b (prep p c aa (-(q*q)))
    B p (Y (s o)) (round p c b z) = (q*q)*(aa*aa) ∧
    B p (X (s o)) (round p c b z) ≠ 𝟘 ∧
    B p (Y (s o)) (round p c b z) ≠ 𝟘 := by
    dsimp only
    obtain ⟨_,_,hu,hx,hy⟩ := first_contact p c b aa (-(q*q))
    have hr := round_reads p c b (round p c b (prep p c aa (-(q*q))))
    dsimp only at hr
    simp only [hu,hx,hy,mul_zero,add_zero,neg_zero] at hr
    have hq := cl104_beta_ne_zero b
    have ha : aa ≠ 𝟘 := fun e => TreeR.lt_irrefl 𝟘 (e ▸ native_outlet_amplitude_pos b)
    refine ⟨?_,?_,?_⟩
    · rw [hr.2,← mul_assoc]
    · rw [hr.1]
      exact TreeR.mul_ne_zero' ha (TreeR.mul_ne_zero' hq (TreeR.mul_ne_zero' ha ha))
    · rw [hr.2]
      exact TreeR.mul_ne_zero' hq (TreeR.mul_ne_zero' hq (TreeR.mul_ne_zero' ha ha))

theorem phase_flip :
    let x := prep p c aa (-(q*q))
    let y := prep p c (-aa) (-(q*q))
    B p x x = B p y y ∧
    B p (Y (s o)) (round p c b x) = 𝟘 ∧
    B p (Y (s o)) (round p c b y) ≠ 𝟘 := by
    dsimp only
    refine ⟨?_,(first_silent p c b).2,?_⟩
    · simp only [prep_energy,neg_mul_neg]
    · rw [(first_contact p c b (-aa) (-(q*q))).2.1,mul_neg,mul_neg,mul_neg,
          ← mul_assoc,mul_comm (q*q) aa,← neg_add]
      intro he
      have hh := TreeR.mul_pos (native_outlet_amplitude_pos b)
          (TreeR.mul_pos (by
              have hh := TreeR.ofQ_lt_ofQ (cl104_beta_sq_pos b)
              rw [ofQ_zero,← cl104_beta_sq_rational] at hh
              exact hh) (TreeR.zero_lt_one (K := QStar)))
      rw [mul_one] at hh
      have hz := TreeR.add_lt_add_right (aa*(q*q)) hh
      rw [zero_add] at hz
      have ht := TreeR.lt_trans hh hz
      rw [← neg_neg (aa*(q*q)+aa*(q*q)),he,neg_zero] at ht
      exact TreeR.lt_irrefl 𝟘 ht

theorem old_left (j : TreeN) :
    round p c b (X (s j)) = X (s (s j)) := by
    unfold round
    rw [cl104_step_vs p g c.k c.ko,cell_spectator p c b (s o) (X (s (s j)))
        (cl104_gVVne p g (s o) (s (s j))
            (cl104_succ_ne o (s j) (fun e => TreeN.succ_ne_zero j e.symm)))
        (cross_rev p c (s (s j)) o),shift_x p c]

theorem old_right (j : TreeN) :
    round p c b (Y (s j)) = Y (s (s j)) := by
    have hh : T (Y (s j)) = Y (s j) := by
        unfold ewBridgeOutletStep
        rw [cl104_rot_spectator p g c.k b _ (bank_cross p c _) (cross p c o _),shift_y p c]
    unfold round
    rw [hh,cell_spectator p c b (s o) (Y (s j)) (cross p c _ _)
        (cl104_gVVne p h o (s j) (fun e => TreeN.succ_ne_zero j e.symm)),
        (ff_lateral_limit_arrows p h (s j)).2.1]

theorem round_add (x z : V p) :
    round p c b (A p x z) = A p (round p c b x) (round p c b z) := by
    unfold round cell refl ffFoilCellReflect
    rw [cl104_step_add,ff_outlet_rank_add,ff_outlet_rank_add,ff_lateral_limit_add]

theorem round_scale (t : F) (z : V p) :
    round p c b (S p t z) = S p t (round p c b z) := by
    unfold round cell refl ffFoilCellReflect
    rw [cl104_step_scale,ff_outlet_rank_scale,ff_outlet_rank_scale,ff_lateral_limit_scale]

def oldMode (side : Bool) (j : TreeN) : V p := if side then Y (s j) else X (s j)

theorem old_advances (side : Bool) (j : TreeN) :
    round p c b (oldMode p c side j) = oldMode p c side (s j) := by
    cases side
    · exact old_left p c b j
    · exact old_right p c b j

theorem old_independent (side : Bool) (j n : TreeN) (t : F) (z : V p) :
    UnaryPath.iterate (round p c b) n (A p z (S p t (oldMode p c side j))) =
        A p (UnaryPath.iterate (round p c b) n z) (S p t (oldMode p c side (j+n))) := by
    induction n with
    | nil =>
        change A p z (S p t (oldMode p c side j)) = A p z (S p t (oldMode p c side (j+o)))
        rw [TreeN.add_zero]
    | cons d n ih =>
        cases d
        change round p c b (UnaryPath.iterate (round p c b) n (A p z (S p t (oldMode p c side j)))) =
            A p (round p c b (UnaryPath.iterate (round p c b) n z))
                (S p t (oldMode p c side (j+s n)))
        rw [ih,round_add,round_scale,old_advances,TreeN.add_succ]

theorem stored_no_feedback (side : Bool) (j n : TreeN) (t : F) (z : V p) :
    let w := UnaryPath.iterate (round p c b) (s n) (A p z (S p t (oldMode p c side j)))
    let v := UnaryPath.iterate (round p c b) (s n) z
    B p (X (s o)) w = B p (X (s o)) v ∧ B p (Y (s o)) w = B p (Y (s o)) v := by
    dsimp only
    rw [old_independent p c b side j (s n),TreeN.add_succ]
    have hn : s o ≠ s (s (j+n)) := cl104_succ_ne o _ (fun he => TreeN.succ_ne_zero _ he.symm)
    cases side
    · change B p (X (s o)) (A p _ (S p t (X (s (s (j+n)))))) = _ ∧
          B p (Y (s o)) (A p _ (S p t (X (s (s (j+n)))))) = _
      simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
          cl104_gVVne p g _ _ hn,cross_rev p c,mul_zero,add_zero,and_self]
    · change B p (X (s o)) (A p _ (S p t (Y (s (s (j+n)))))) = _ ∧
          B p (Y (s o)) (A p _ (S p t (Y (s (s (j+n)))))) = _
      simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
          cl104_gVVne p h _ _ hn,cross p c,mul_zero,add_zero,and_self]

def inletClean (z : V p) : Prop :=
    ∀ j, B p (ffLateralIn p g j) z = 𝟘 ∧ B p (ffLateralIn p h j) z = 𝟘

theorem inlet_advance (z : V p) (j : TreeN) :
    B p (ffLateralIn p g j) (round p c b z) = B p (ffLateralIn p g (s j)) z ∧
    B p (ffLateralIn p h j) (round p c b z) = B p (ffLateralIn p h (s j)) z := by
    let u := ffLateralIn p g j
    let v := ffLateralIn p h (s j)
    have hu := ff_lateral_other_cut_fixed p h false c.g.first.inlet c.g.inOut c.g.inIn u
    rw [show omegaHaarCompletion_reminimize p (ffBufferRead c.g.second.node c.g.second.arity c.g.first.inlet) u =
        u from ff_buffer_read_same p c.g.first.node c.g.first.arity c.g.first.inlet j] at hu
    have hh := ff_lateral_limit_pair p h false u (cell p c b (s o) (T z))
    rw [hu] at hh
    have hh' := ff_lateral_limit_pair p h false v (cell p c b (s o) (T z))
    change B p (M (ffLateralIn p h (s j))) _ = _ at hh'
    rw [(ff_lateral_limit_arrows p h j).2.2.1] at hh'
    unfold round
    constructor
    · rw [hh,cell_spectator_read p c b (s o) u (T z) (cl104_gVW p g _ _) (show B p (Y o) u = 𝟘 from
          ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.g.second.out c.g.first.inlet
              (fun e => c.g.inOut (congrArg Child.idx e.symm)) _ _)]
      have hx := cl104_step_pair p g c.k c.ko b (ffLateralIn p g (s j)) z
      rw [cl104_step_ws p g c.k c.ki] at hx
      exact hx
    · rw [hh',cell_spectator_read p c b (s o) v (T z) (show B p (X (s o)) v = 𝟘 from
          ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.g.first.out c.g.second.inlet
              (fun e => c.g.outIn (congrArg Child.idx e)) _ _) (cl104_gVW p h _ _)]
      exact cross_read p g c.k c.ko b z c.g.second.inlet (Ne.symm c.g.outIn)
          (Ne.symm c.g.inIn) c.li (s j)

theorem prep_clean (x y : F) : inletClean p c (prep p c x y) := by
    intro j
    have hwy : B p (ffLateralIn p g j) (Y o) = 𝟘 :=
        ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.g.first.inlet c.g.second.out
            (fun e => c.g.inOut (congrArg Child.idx e)) j o
    have hwu : B p (ffLateralIn p h j) U = 𝟘 :=
        ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.g.second.inlet c.k
            (fun e => c.li (congrArg Child.idx e.symm)) j o
    unfold prep
    simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        cl104_gWU p g c.k c.ki,hwy,hwu,cl104_gWV,mul_zero,add_zero,and_self]

def ready (z : V p) : Prop :=
    inletClean p c z ∧ B p (X o) z = 𝟘 ∧ B p (Y o) z = 𝟘

theorem new_ready (z : V p) (hz : inletClean p c z) : ready p c (round p c b z) := by
    have he := round_empty p c b z
    rw [(hz o).1,(hz o).2] at he
    exact ⟨fun j => ⟨(inlet_advance p c b z j).1.trans (hz (s j)).1,
        (inlet_advance p c b z j).2.trans (hz (s j)).2⟩,he⟩

theorem running_level (z : V p) (hz : ready p c z) (n : TreeN) :
    let w := UnaryPath.iterate (round p c b) n z
    ready p c w ∧ B p U w = cl104Pow aa n * B p U z := by
    induction n with
    | nil => exact ⟨hz,(one_mul _).symm⟩
    | cons d n ih =>
        cases d
        dsimp only at ih
        let w := UnaryPath.iterate (round p c b) n z
        change ready p c (round p c b w) ∧ B p U (round p c b w) = (aa*cl104Pow aa n)*B p U z
        refine ⟨new_ready p c b w ih.1.1,?_⟩
        have hh := round_bank p c b w
        have h0 : B p (X o) w = 𝟘 := ih.1.2.1
        have h1 : B p U w = cl104Pow aa n * B p U z := ih.2
        rw [h0,h1,mul_zero,neg_zero,add_zero,← mul_assoc] at hh
        exact hh

theorem both_forever (n : TreeN) :
    let z := round p c b (prep p c aa (-(q*q)))
    let w := UnaryPath.iterate (round p c b) n z
    let d := cl104Pow aa n * (aa*aa)
    B p (X (s o)) (round p c b w) = aa*(q*d) ∧
    B p (Y (s o)) (round p c b w) = q*(q*d) ∧
    B p (X (s o)) (round p c b w) ≠ 𝟘 ∧
    B p (Y (s o)) (round p c b w) ≠ 𝟘 := by
    dsimp only
    let z := round p c b (prep p c aa (-(q*q)))
    let w := UnaryPath.iterate (round p c b) n z
    have hh := running_level p c b z (new_ready p c b _ (prep_clean p c aa (-(q*q)))) n
    have hd := (first_contact p c b aa (-(q*q))).2.2.1
    change B p U z = aa*aa at hd
    have he : B p U w = cl104Pow aa n * (aa*aa) := by rw [← hd]; exact hh.2
    have h0 : B p (X o) w = 𝟘 := hh.1.2.1
    have h1 : B p (Y o) w = 𝟘 := hh.1.2.2
    have hr := round_reads p c b w
    dsimp only at hr
    rw [h0,h1,he] at hr
    simp only [mul_zero,add_zero,neg_zero] at hr
    have ha := native_outlet_amplitude_pos b
    have hp : ∀ j, 𝟘 < cl104Pow aa j := by
        intro j
        induction j with
        | nil => exact TreeR.zero_lt_one
        | cons d j ih => cases d; exact TreeR.mul_pos ha ih
    have hq := cl104_beta_ne_zero b
    have ha' : aa ≠ 𝟘 := fun e => TreeR.lt_irrefl 𝟘 (e ▸ ha)
    have hpow : cl104Pow aa n ≠ 𝟘 := fun e => TreeR.lt_irrefl 𝟘 (e ▸ hp n)
    have hx := TreeR.mul_ne_zero' hq (TreeR.mul_ne_zero' hpow (TreeR.mul_ne_zero' ha' ha'))
    exact ⟨hr.1,hr.2,hr.1 ▸ TreeR.mul_ne_zero' ha' hx,hr.2 ▸ TreeR.mul_ne_zero' hq hx⟩

end CNNA.DelayedContact
