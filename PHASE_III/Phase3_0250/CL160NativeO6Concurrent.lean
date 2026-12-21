import Phase3_0250.CL160NativeO6SeamResponse

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeSampling CNNA.PaperFO6Seam
namespace CNNA.PaperFO6Concurrent

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "X" => ffLateralOut
local notation "Y" => ffLateralIn
local notation "T" => ewBridgeOutletStep
local notation "U" => cl104U
local notation "E" => omegaHaarCompletion_energy
local notation "a" => cl104A
local notation "q" => cl104Beta

set_option maxHeartbeats 220000

theorem single (p : N) (g : FFLateralSite) (k : Child (r248Arity g.arity))
    (hko : k.idx ≠ g.out.idx) (hki : k.idx ≠ g.inlet.idx) (b : TreeN) (z : V p) :
    B p (U p g k) (T p g k b z) = a b*B p (U p g k) z + -(q b*B p (X p g o) z) ∧
    B p (X p g (s o)) (T p g k b z) = q b*B p (U p g k) z + a b*B p (X p g o) z := by
    have hu := cl104_step_pair p g k hko b (U p g k) z
    have hv := cl104_step_pair p g k hko b (X p g o) z
    rw [cl104_step_u p g k hko hki,omegaHaarCompletion_pair_add_left,
        omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_left] at hu
    rw [cl104_step_v0 p g k hko hki,omegaHaarCompletion_pair_add_left,
        omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_left] at hv
    rw [← hu,← hv]
    generalize B p (U p g k) (T p g k b z) = x
    generalize B p (X p g (s o)) (T p g k b z) = y
    let i := PE.var o
    let j := PE.var (s o)
    let t := PE.var (s (s o))
    let w := PE.var (s (s (s o)))
    let h := i*t+j*w
    let l := (-j)*t+i*w
    constructor
    · symm
      have hh := polyCheck_sound (lookup [a b,q b,x,y]) (show polyCheck
          (i*h+ -(j*l)) ((j*j+i*i)*t) = true from by decide +kernel)
      change a b*(a b*x+q b*y)+ -(q b*((-q b)*x+a b*y)) = (q b*q b+a b*a b)*x at hh
      rw [cl104_beta_sq,one_mul] at hh
      exact hh
    · symm
      have hh := polyCheck_sound (lookup [a b,q b,x,y]) (show polyCheck
          (j*h+i*l) ((j*j+i*i)*w) = true from by decide +kernel)
      change q b*(a b*x+q b*y)+a b*((-q b)*x+a b*y) = (q b*q b+a b*a b)*y at hh
      rw [cl104_beta_sq,one_mul] at hh
      exact hh

def mode (p : N) (g : FFLateralSite) (c : Child (r248Arity g.arity)) (j : TreeN) : V p :=
    ffBufferMode p g.node g.arity (ffBufferWord g.arity c j)

theorem cross_read (p : N) (g : FFLateralSite) (k : Child (r248Arity g.arity))
    (hko : k.idx ≠ g.out.idx) (b : TreeN) (z : V p) (c : Child (r248Arity g.arity))
    (hc : c.idx ≠ g.out.idx) (hd : c.idx ≠ g.inlet.idx) (he : k.idx ≠ c.idx) (j : TreeN) :
    B p (mode p g c j) (T p g k b z) = B p (mode p g c j) z := by
    have hk : B p (U p g k) (mode p g c j) = 𝟘 :=
        ff_buffer_arms_orthogonal p g.node g.arity k c (fun h => he (congrArg Child.idx h)) o j
    have hv : B p (X p g o) (mode p g c j) = 𝟘 :=
        ff_buffer_arms_orthogonal p g.node g.arity g.out c (fun h => hc (congrArg Child.idx h.symm)) o j
    have hx : T p g k b (mode p g c j) = mode p g c j := by
        rw [ewBridgeOutletStep,cl104_rot_spectator p g k b _ hk hv]
        have hl := ff_lateral_other_cut_fixed p g false c hc hd (mode p g c j)
        have hw : omegaHaarCompletion_reminimize p (ffBufferRead g.node g.arity c) (mode p g c j) =
            mode p g c j := ff_buffer_read_same p g.node g.arity c j
        rw [hw] at hl
        exact hl
    have ht := cl104_step_pair p g k hko b (mode p g c j) z
    rw [hx] at ht
    exact ht

structure Ports where
    g : FFPairedLateralSite
    k : Child (r248Arity g.first.arity)
    ko : k.idx ≠ g.first.out.idx
    ki : k.idx ≠ g.first.inlet.idx
    lo : k.idx ≠ g.secondOut.idx
    li : k.idx ≠ g.secondIn.idx

section Word
variable (p : N) (c : Ports) (b : TreeN)
local notation "g₁" => c.g.first
local notation "g₂" => c.g.second
local notation "U₀" => U p g₁ c.k
local notation "R" => T p g₁ c.k b
local notation "L" => T p g₂ c.k b

def run (z : V p) : V p := L (R z)

def clean (z : V p) : Prop :=
    ∀ j, B p (Y p g₁ j) z = 𝟘 ∧ B p (Y p g₂ j) z = 𝟘

def emptySlots (z : V p) : Prop :=
    B p (X p g₁ o) z = 𝟘 ∧ B p (X p g₂ o) z = 𝟘

theorem advance_clean (z : V p) (h : clean p c z) :
    clean p c (run p c b z) ∧ emptySlots p c (run p c b z) := by
    have hf (j : TreeN) : B p (Y p g₁ j) (R z) = 𝟘 := by
        have hh := cl104_step_pair p g₁ c.k c.ko b (Y p g₁ (s j)) z
        rw [cl104_step_ws p g₁ c.k c.ki,(h (s j)).1] at hh
        exact hh
    have hs (j : TreeN) : B p (Y p g₂ j) (R z) = 𝟘 :=
        (cross_read p g₁ c.k c.ko b z c.g.secondIn (Ne.symm c.g.outIn)
            (Ne.symm c.g.inIn) c.li j).trans (h j).2
    constructor
    · intro j
      constructor
      · exact (cross_read p g₂ c.k c.lo b (R z) c.g.first.inlet c.g.inOut c.g.inIn c.ki j).trans (hf j)
      · have hh := cl104_step_pair p g₂ c.k c.lo b (Y p g₂ (s j)) (R z)
        rw [cl104_step_ws p g₂ c.k c.li,hs] at hh
        exact hh
    · constructor
      · have hh := cl104_step_pair p g₁ c.k c.ko b (Y p g₁ o) z
        rw [cl104_step_w0 p g₁ c.k c.ki,(h o).1] at hh
        exact (cross_read p g₂ c.k c.lo b (R z) c.g.first.out c.g.outOut c.g.outIn c.ko o).trans hh
      · have hh := cl104_step_pair p g₂ c.k c.lo b (Y p g₂ o) (R z)
        rw [cl104_step_w0 p g₂ c.k c.li,hs] at hh
        exact hh

theorem step (z : V p) :
    let d := a b*B p U₀ z + -(q b*B p (X p g₁ o) z)
    B p (X p g₁ (s o)) (run p c b z) = q b*B p U₀ z + a b*B p (X p g₁ o) z ∧
    B p (X p g₂ (s o)) (run p c b z) = q b*d + a b*B p (X p g₂ o) z ∧
    B p U₀ (run p c b z) = a b*d + -(q b*B p (X p g₂ o) z) := by
    have hx := single p g₁ c.k c.ko c.ki b z
    have hy := single p g₂ c.k c.lo c.li b (R z)
    have ht : B p (X p g₂ o) (R z) = B p (X p g₂ o) z :=
        cross_read p g₁ c.k c.ko b z c.g.secondOut (Ne.symm c.g.outOut) (Ne.symm c.g.inOut) c.lo o
    have hh : B p (U p g₂ c.k) (R z) = a b*B p U₀ z + -(q b*B p (X p g₁ o) z) := hx.1
    rw [hh,ht] at hy
    exact ⟨(cross_read p g₂ c.k c.lo b (R z) c.g.first.out c.g.outOut c.g.outIn c.ko (s o)).trans hx.2,hy.2,hy.1⟩

def path (z : V p) : TreeN → V p
    | [] => run p c b z
    | _ :: n => run p c b (path z n)

theorem future (z : V p) (h : clean p c z) (n : TreeN) :
    let t := path p c b z n
    clean p c t ∧ emptySlots p c t ∧
        B p U₀ t = cl104Pow (a b*a b) n * B p U₀ (run p c b z) := by
    induction n with
    | nil =>
        have hh := advance_clean p c b z h
        exact ⟨hh.1, hh.2, (one_mul _).symm⟩
    | cons j n ih =>
        cases j
        have hh := advance_clean p c b _ ih.1
        refine ⟨hh.1,hh.2,?_⟩
        have hu := (step p c b (path p c b z n)).2.2
        rw [ih.2.1.1,ih.2.1.2,mul_zero,neg_zero,add_zero,add_zero,ih.2.2] at hu
        change B p U₀ (run p c b (path p c b z n)) =
            ((a b*a b)*cl104Pow (a b*a b) n)*B p U₀ (run p c b z)
        rw [hu,mul_assoc,mul_assoc]

theorem fresh (z : V p) (h : clean p c z) (n : TreeN) :
    let t := path p c b z (s n)
    let e := cl104Pow (a b*a b) n * B p U₀ (run p c b z)
    B p (X p g₁ (s o)) t = q b*e ∧ B p (X p g₂ (s o)) t = q b*(a b*e) := by
    have hh := future p c b z h n
    have hu := step p c b (path p c b z n)
    dsimp only at hu
    rw [hh.2.1.1,hh.2.1.2,mul_zero,mul_zero,neg_zero,add_zero,add_zero,add_zero,hh.2.2] at hu
    exact ⟨hu.1,hu.2.1⟩

def start (y : F) : V p := A p (X p g₁ o) (S p y (X p g₂ o))

theorem orthogonal : B p (X p g₁ o) (X p g₂ o) = 𝟘 :=
    ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.g.first.out c.g.secondOut
        (fun h => c.g.outOut (congrArg Child.idx h)) o o

theorem initial_reads (y : F) :
    let z := start p c y
    clean p c z ∧ B p U₀ z = 𝟘 ∧ B p (X p g₁ o) z = 𝟙 ∧
    B p (X p g₂ o) z = y ∧ E p z = 𝟙+y*y := by
    have h1 (j : TreeN) : B p (Y p g₁ j) (X p g₂ o) = 𝟘 :=
        ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.g.first.inlet c.g.secondOut
            (fun h => c.g.inOut (congrArg Child.idx h)) j o
    have h2 (j : TreeN) : B p (Y p g₂ j) (X p g₁ o) = 𝟘 :=
        ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.g.secondIn c.g.first.out
            (fun h => c.g.outIn (congrArg Child.idx h.symm)) j o
    have h3 : B p U₀ (X p g₂ o) = 𝟘 := cl104_gUV p g₂ c.k c.lo o
    have h4 : B p (X p g₂ o) (X p g₁ o) = 𝟘 := (omegaHaarCompletion_pair_comm p _ _).trans (orthogonal p c)
    dsimp only
    constructor
    · intro j
      simp only [start,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
          cl104_gWV,h1,h2,mul_zero,add_zero,and_self]
    · rw [← omegaHaarCompletion_pair_self]
      simp only [start,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
          omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
          cl104_gUV p g₁ c.k c.ko,h3,orthogonal p c,h4,cl104_gVV,mul_zero,zero_add,add_zero,mul_one,and_self]

theorem split (y : F) :
    let z := run p c b (start p c y)
    B p (X p g₁ (s o)) z = a b ∧ B p (X p g₂ (s o)) z = -(q b*q b)+a b*y ∧
    B p U₀ z = -(q b*(a b+y)) := by
    obtain ⟨_,h0,h1,h2,_⟩ := initial_reads p c y
    have hu := step p c b (start p c y)
    dsimp only at hu
    rw [h0,h1,h2,mul_zero,mul_zero,mul_one,mul_one,zero_add,zero_add,
        mul_neg,mul_neg,mul_comm (a b) (q b),← neg_add,← left_distrib] at hu
    exact hu

theorem phase_stop (n : TreeN) :
    let z := start p c (-(a b))
    let t := path p c b z (s n)
    E p z = 𝟙+a b*a b ∧
    B p (X p g₁ (s o)) (run p c b z) = a b ∧
    B p (X p g₂ (s o)) (run p c b z) = -𝟙 ∧
    B p (X p g₁ (s o)) t = 𝟘 ∧ B p (X p g₂ (s o)) t = 𝟘 := by
    obtain ⟨h,_,_,_,he⟩ := initial_reads p c (-(a b))
    obtain ⟨h1,h2,hb⟩ := split p c b (-(a b))
    have hh := fresh p c b _ h n
    dsimp only at hh
    rw [neg_mul_neg] at he
    rw [mul_neg,← neg_add,cl104_beta_sq] at h2
    rw [add_neg_cancel,mul_zero,neg_zero] at hb
    simp only [hb,mul_zero] at hh
    exact ⟨he,h1,h2,hh⟩

theorem positive_cancel (u v : F) (hu : 𝟘 < u) : u*v = 𝟘 ↔ v = 𝟘 := by
    constructor
    · intro h
      apply TreeR.le_antisymm
      · apply TreeR.le_of_not_lt
        intro hv
        have hp := TreeR.mul_pos hu hv
        rw [h] at hp
        exact TreeR.lt_irrefl _ hp
      · apply TreeR.le_of_not_lt
        intro hv
        have hp := TreeR.mul_lt_mul_of_pos_left hu hv
        rw [h,mul_zero] at hp
        exact TreeR.lt_irrefl _ hp
    · intro h
      rw [h,mul_zero]

theorem no_one_sided_tail (z : V p) (h : clean p c z) (n : TreeN) :
    let t := path p c b z (s n)
    B p (X p g₂ (s o)) t = 𝟘 ↔ B p (X p g₁ (s o)) t = 𝟘 := by
    have hh := fresh p c b z h n
    dsimp only
    rw [hh.2,hh.1,← mul_assoc,mul_comm (q b) (a b),mul_assoc]
    exact positive_cancel _ _ (native_outlet_amplitude_pos b)

theorem power_pos (n : TreeN) : 𝟘 < cl104Pow (a b*a b) n := by
    have hh := native_outlet_amplitude_pos b
    induction n with
    | nil => exact TreeR.zero_lt_one
    | cons h n ih => exact TreeR.mul_pos (TreeR.mul_pos hh hh) ih

theorem stop_iff (y : F) (n : TreeN) :
    let t := path p c b (start p c y) (s n)
    (B p (X p g₁ (s o)) t = 𝟘 ↔ y = -(a b)) ∧
    (B p (X p g₂ (s o)) t = 𝟘 ↔ y = -(a b)) := by
    have hc := (initial_reads p c y).1
    have hh := fresh p c b _ hc n
    have hn := no_one_sided_tail p c b _ hc n
    have hh' : B p (X p g₁ (s o)) (path p c b (start p c y) (s n)) =
        ((q b*q b)*cl104Pow (a b*a b) n)*(-(a b+y)) := by
        rw [hh.1,(split p c b y).2.2,← mul_neg,
            mul_comm (cl104Pow _ _) (q b*_),
            ← mul_assoc,← mul_assoc,mul_assoc (q b*q b),mul_comm (-(a b+y)),← mul_assoc]
    dsimp only
    dsimp only at hn
    rw [hn,hh',positive_cancel _ _ (TreeR.mul_pos (beta_square_positive b) (power_pos b n)),and_self]
    constructor
    · intro h
      have ht := congrArg (fun z : F => -z) h
      change -(-(a b+y)) = -(𝟘 : F) at ht
      rw [neg_neg,neg_zero] at ht
      exact add_left_cancel (ht.trans (add_neg_cancel (a b)).symm)
    · intro h
      rw [h,add_neg_cancel,neg_zero]

theorem keeps_both (y : F) (hy : 𝟘 < y) (n : TreeN) :
    let t := path p c b (start p c y) (s n)
    B p (X p g₁ (s o)) t ≠ 𝟘 ∧ B p (X p g₂ (s o)) t ≠ 𝟘 := by
    have ha := native_outlet_amplitude_pos b
    have hn := TreeR.add_lt_add_right (a b) hy
    rw [zero_add] at hn
    have hh : y ≠ -(a b) := by
        intro h
        have ht := TreeR.lt_trans ha hn
        rw [h,neg_add_cancel] at ht
        exact TreeR.lt_irrefl _ ht
    have ht := stop_iff p c b y n
    exact ⟨fun h => hh (ht.1.mp h),fun h => hh (ht.2.mp h)⟩

theorem phase_persists (n : TreeN) :
    let z := start p c (a b)
    let t := path p c b z (s n)
    E p z = 𝟙+a b*a b ∧ B p (X p g₁ (s o)) (run p c b z) = a b ∧
    B p (X p g₁ (s o)) t ≠ 𝟘 ∧ B p (X p g₂ (s o)) t ≠ 𝟘 :=
    ⟨(initial_reads p c _).2.2.2.2,(split p c b _).1,keeps_both p c b _ (native_outlet_amplitude_pos b) n⟩

theorem temporary_dark :
    ∃ y : F, 𝟘 < y ∧
        B p (X p g₁ (s o)) (run p c b (start p c y)) = a b ∧
        B p (X p g₂ (s o)) (run p c b (start p c y)) = 𝟘 ∧
        ∀ n : TreeN, B p (X p g₁ (s o)) (path p c b (start p c y) (s n)) ≠ 𝟘 ∧
            B p (X p g₂ (s o)) (path p c b (start p c y) (s n)) ≠ 𝟘 := by
    have h₀ : (𝟘 : QStar) < cl104AQ b := by
        have h := native_outlet_amplitude_pos b
        rw [cl104_a_rational,← ofQ_zero] at h
        exact TreeR.lt_of_ofQ_lt h
    let y := ofQ (inv (cl104AQ b)*cl104BetaSqQ b)
    have hy : 𝟘 < y := by
        rw [← ofQ_zero]
        exact ofQ_lt_ofQ (TOField.mul_pos (TOField.inv_pos h₀) (cl104_beta_sq_pos b))
    have ht : a b*y = q b*q b := by
        unfold y
        rw [cl104_a_rational,cl104_beta_sq_rational,← ofQ_mul,← mul_assoc,
            TField.mul_inv_cancel _ (fun h => TOField.ne_of_lt h₀ h.symm),one_mul]
    refine ⟨y,hy,(split p c b y).1,?_,keeps_both p c b y hy⟩
    rw [(split p c b y).2.1,ht,neg_add_cancel]

theorem preserved_pair (z w : V p) :
    B p (run p c b z) (run p c b w) = B p z w := by
    rw [run,run,cl104_step_pair p g₂ c.k c.lo,cl104_step_pair p g₁ c.k c.ko]

theorem retained (z : V p) (j : TreeN) :
    B p (X p g₁ (s (s j))) (run p c b z) = B p (X p g₁ (s j)) z ∧
    B p (X p g₂ (s (s j))) (run p c b z) = B p (X p g₂ (s j)) z := by
    have hu := cl104_step_pair p g₁ c.k c.ko b (X p g₁ (s j)) z
    have hv := cl104_step_pair p g₂ c.k c.lo b (X p g₂ (s j)) (R z)
    rw [cl104_step_vs p g₁ c.k c.ko] at hu
    rw [cl104_step_vs p g₂ c.k c.lo] at hv
    exact ⟨(cross_read p g₂ c.k c.lo b (R z) c.g.first.out c.g.outOut c.g.outIn c.ko _).trans hu,
        hv.trans (cross_read p g₁ c.k c.ko b z c.g.secondOut (Ne.symm c.g.outOut)
            (Ne.symm c.g.inOut) c.lo _)⟩

theorem retained_orbit (z : V p) (n : TreeN) :
    B p (X p g₁ (s n)) (path p c b z n) = B p (X p g₁ (s o)) (run p c b z) ∧
    B p (X p g₂ (s n)) (path p c b z n) = B p (X p g₂ (s o)) (run p c b z) := by
    induction n with
    | nil => exact ⟨rfl,rfl⟩
    | cons h n ih =>
        cases h
        have hh := retained p c b (path p c b z n) n
        exact ⟨hh.1.trans ih.1,hh.2.trans ih.2⟩

end Word

def fivePorts : Ports where
    g := {
        first := ⟨TreeZ.zeroZ,s o,by decide +kernel,[],s (s (s o)),
            ⟨o, TreeN.zero_lt_succ _⟩,
            ⟨s o,TreeN.lt_trans (TreeN.lt_succ_self _)
                (TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_succ_self _)))⟩,
            by decide +kernel⟩
        secondOut := ⟨s (s o),TreeN.lt_trans (TreeN.lt_succ_self _)
            (TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_succ_self _))⟩
        secondIn := ⟨s (s (s o)),TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_succ_self _)⟩
        secondSeparate := by decide +kernel
        outOut := by decide +kernel
        outIn := by decide +kernel
        inOut := by decide +kernel
        inIn := by decide +kernel
    }
    k := ⟨s (s (s (s o))),TreeN.lt_succ_self _⟩
    ko := by decide +kernel
    ki := by decide +kernel
    lo := by decide +kernel
    li := by decide +kernel

end CNNA.PaperFO6Concurrent
