import Phase3_0250.CL160NativeRetentionFeedback

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent CNNA.ClosedReturn CNNA.RetentionFeedback
namespace CNNA.PersistentRecordFeedback

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
variable (p : N) (c : Ports) (b : TreeN)
local notation "g" => c.g.first
local notation "h" => c.g.second
local notation "X" => ffLateralOut p g
local notation "Y" => ffLateralOut p h
local notation "U" => cl104U p g c.k
local notation "q" => cl104Beta b
local notation "aa" => cl104A b
local notation "L" => ffLateralLimit p g true
local notation "T" => round p c b
local notation "C" => ffBufferRead c.g.first.node c.g.first.arity c.g.first.out

def tailRead (j : TreeN) (z : V p) : F := B p (X (s (s j))) z

theorem tail_read (j : TreeN) (z : V p) :
    tailRead p c j (T z) = tailRead p c j z := by
    have hh := (retained p c b (L z) j).1
    have hl := ff_lateral_limit_pair p g true (X (s (s j))) z
    rw [(ff_lateral_limit_arrows p g (s j)).2.2.2.2.1] at hl
    exact hh.trans hl

theorem tail_fixed (j : TreeN) : T (X (s (s j))) = X (s (s j)) := by
    apply unit_on_axis p _ _ (cl104_gVV p g _)
    · rw [round_pair,cl104_gVV]
    · exact (tail_read p c b j (X (s (s j)))).trans (cl104_gVV p g _)

def orbit (z : V p) (n : TreeN) : V p := cnnaMemory_iter p T n z

theorem orbit_tail_read (j : TreeN) (z : V p) (n : TreeN) :
    tailRead p c j (orbit p c b z n) = tailRead p c j z := by
    induction n with
    | nil => rfl
    | cons hd n ih =>
        cases hd
        change tailRead p c j (T (orbit p c b z n)) = _
        rw [tail_read,ih]

def phaseLabel (z : V p) : F := tailRead p c o z * tailRead p c (s o) z

theorem label_orbit (z : V p) (n : TreeN) :
    phaseLabel p c (orbit p c b z n) = phaseLabel p c z := by
    rw [phaseLabel,orbit_tail_read,orbit_tail_read]
    rfl

theorem label_neg (z : V p) :
    phaseLabel p c (S p (-𝟙) z) = phaseLabel p c z := by
    unfold phaseLabel tailRead
    rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
        neg_mul (𝟙 : F),neg_mul (𝟙 : F),one_mul,one_mul,neg_mul_neg]

theorem blank_stays_blank (z : V p) (hz : ∀ j, tailRead p c j z = 𝟘) (n : TreeN) :
    ∀ j, tailRead p c j (orbit p c b z n) = 𝟘 :=
    fun j => (orbit_tail_read p c b j z n).trans (hz j)

theorem tail_read_active_edit (z : V p) (t : F) (j : TreeN) :
    tailRead p c j (A p z (S p t (X (s o)))) = tailRead p c j z := by
    have hne : s (s j) ≠ s o := fun he => TreeN.succ_ne_zero j (TreeN.succ_injective he)
    unfold tailRead
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        cl104_gVVne p g _ _ hne,mul_zero,add_zero]

theorem label_active_edit (z : V p) (t : F) (n : TreeN) :
    phaseLabel p c (orbit p c b (A p z (S p t (X (s o)))) n) =
        phaseLabel p c (orbit p c b z n) := by
    rw [label_orbit,label_orbit]
    unfold phaseLabel
    rw [tail_read_active_edit,tail_read_active_edit]

theorem fresh_active_axis : fresh p c (T (X (s o))) = -(q*q) := by
    have hh := (round_reads p c b (X (s o))).2.1
    have hb : bank p c (X (s o)) = 𝟘 := cl104_gUV p g c.k c.ko _
    have hr : record p c (X (s o)) = 𝟙 := cl104_gVV p g _
    have hs : slot p c (X (s o)) = 𝟘 :=
        ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.g.secondOut c.g.first.out
            (fun he => c.g.outOut (congrArg Child.idx he.symm)) o (s o)
    unfold drive at hh
    rw [hb,hr,hs,mul_zero,mul_one,zero_add,mul_neg,add_zero] at hh
    exact hh

theorem fresh_active_nonzero : fresh p c (T (X (s o))) ≠ 𝟘 := by
    rw [fresh_active_axis]
    intro he
    exact TreeR.mul_ne_zero' (cl104_beta_ne_zero b) (cl104_beta_ne_zero b)
        (by rw [← neg_neg (q*q),he,neg_zero])

theorem tail_edit_silent (z : V p) (t : F) (j : TreeN) :
    fresh p c (T (A p z (S p t (X (s (s j)))))) = fresh p c (T z) := by
    have hh : B p (Y (s o)) (X (s (s j))) = 𝟘 :=
        ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.g.secondOut c.g.first.out
            (fun he => c.g.outOut (congrArg Child.idx he.symm)) (s o) (s (s j))
    unfold CNNA.ClosedReturn.fresh
    rw [round_add,round_scale,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_right,tail_fixed,hh,mul_zero,add_zero]

theorem active_edit_changes_fresh (z : V p) (t : F) (ht : t ≠ 𝟘) :
    fresh p c (T (A p z (S p t (X (s o))))) ≠ fresh p c (T z) := by
    rw [direct_feedback]
    intro he
    have hzero : t*(-(q*q)) = 𝟘 := by
        have h' := congrArg (fun w : F => -(fresh p c (T z)) + w) he
        rw [← add_assoc,neg_add_cancel,zero_add] at h'
        exact h'
    have hq : -(q*q) ≠ 𝟘 := by
        rw [← fresh_active_axis p c b]
        exact fresh_active_nonzero p c b
    exact TreeR.mul_ne_zero' ht hq hzero

theorem retained_axis_inside (j : TreeN) :
    P p C (X (s (s j))) = X (s (s j)) :=
    ff_buffer_read_same p c.g.first.node c.g.first.arity c.g.first.out _

theorem output_leaks :
    P p C (X (s o)) = X (s o) ∧ P p C (T (X (s o))) ≠ T (X (s o)) := by
    refine ⟨ff_buffer_read_same p c.g.first.node c.g.first.arity c.g.first.out _,?_⟩
    intro he
    have hh : P p C (Y (s o)) = Z p :=
        ff_buffer_read_cross p c.g.first.node c.g.first.arity c.g.first.out c.g.secondOut c.g.outOut _
    have hf := congrArg (B p (Y (s o))) he
    rw [← omegaHaarCompletion_reminimize_selfAdjoint,hh,omegaHaarCompletion_pair_zero_left] at hf
    exact fresh_active_nonzero p c b hf.symm

def jointMark (x y r : F) : V p :=
    A p (S p x (X (s (s o)))) (A p (S p y (X (s (s (s o))))) (S p r (X (s o))))

theorem joint_inside (x y r : F) : P p C (jointMark p c x y r) = jointMark p c x y r := by
    unfold jointMark
    rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_add,
        omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_reminimize_scale,
        omegaHaarCompletion_reminimize_scale,retained_axis_inside,retained_axis_inside,
        show P p C (X (s o)) = X (s o) from ff_buffer_read_same p c.g.first.node c.g.first.arity c.g.first.out (s o)]

theorem joint_reads (x y r : F) :
    tailRead p c o (jointMark p c x y r) = x ∧
        tailRead p c (s o) (jointMark p c x y r) = y := by
    have h23 : s (s o) ≠ s (s (s o)) := by decide
    have h21 : s (s o) ≠ s o := by decide
    have h31 : s (s (s o)) ≠ s o := by decide
    unfold jointMark tailRead
    simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        cl104_gVV,cl104_gVVne p g _ _ h23,cl104_gVVne p g _ _ h23.symm,
        cl104_gVVne p g _ _ h21,cl104_gVVne p g _ _ h31,mul_one,mul_zero,
        add_zero,zero_add,and_self]

theorem joint_label (x y r : F) (n : TreeN) :
    phaseLabel p c (orbit p c b (jointMark p c x y r) n) = x*y := by
    rw [label_orbit]
    obtain ⟨h₁,h₂⟩ := joint_reads p c x y r
    unfold phaseLabel
    rw [h₁,h₂]

theorem joint_fresh (x y r : F) : fresh p c (T (jointMark p c x y r)) = r*(-(q*q)) := by
    have h₂ : B p (Y (s o)) (X (s (s o))) = 𝟘 :=
        ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.g.secondOut c.g.first.out
            (fun he => c.g.outOut (congrArg Child.idx he.symm)) (s o) (s (s o))
    have h₃ : B p (Y (s o)) (X (s (s (s o)))) = 𝟘 :=
        ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.g.secondOut c.g.first.out
            (fun he => c.g.outOut (congrArg Child.idx he.symm)) (s o) (s (s (s o)))
    unfold jointMark CNNA.ClosedReturn.fresh
    rw [round_add,round_add,round_scale,round_scale,round_scale,tail_fixed,tail_fixed,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_scale_right,h₂,h₃,mul_zero,mul_zero,zero_add,zero_add]
    change r*fresh p c (T (X (s o))) = _
    rw [fresh_active_axis]

theorem invariant_probe_fixed (l : V p) (D : V p → V p)
    (norm : ∀ x y, B p (D x) (D y) = B p x y)
    (unit : B p l l = 𝟙) (inv : ∀ x, B p l (D x) = B p l x) : D l = l := by
    apply unit_on_axis p l (D l) unit
    · rw [norm,unit]
    · rw [inv,unit]

theorem invariant_probe_edit_silent (l f x : V p) (D : V p → V p)
    (norm : ∀ x y, B p (D x) (D y) = B p x y)
    (add : ∀ x y, D (A p x y) = A p (D x) (D y))
    (scale : ∀ t x, D (S p t x) = S p t (D x))
    (unit : B p l l = 𝟙) (inv : ∀ x, B p l (D x) = B p l x)
    (ho : B p f l = 𝟘) (t : F) :
    B p f (D (A p x (S p t l))) = B p f (D x) := by
    rw [add,scale,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        invariant_probe_fixed p l D norm unit inv,ho,mul_zero,add_zero]

end CNNA.PersistentRecordFeedback
