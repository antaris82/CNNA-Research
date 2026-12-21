import Phase3_0250.CL160NativeO6Concurrent

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent CNNA.PaperFNativeSampling
namespace CNNA.ClosedReturn

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable (p : N) (c : Ports) (b : TreeN)
local notation "g" => c.g.first
local notation "h" => c.g.second
local notation "X" => ffLateralOut p g
local notation "Y" => ffLateralOut p h
local notation "W" => ffLateralIn p h
local notation "U" => cl104U p g c.k
local notation "aa" => cl104A b
local notation "q" => cl104Beta b
local notation "L" => ffLateralLimit p g true
local notation "T" => ewBridgeOutletStep p g c.k b
local notation "R" => ewBridgeOutletStep p h c.k b

def round (z : V p) : V p := run p c b (L z)

theorem round_pair (x z : V p) : B p (round p c b x) (round p c b z) = B p x z := by
    unfold round
    rw [preserved_pair,ff_lateral_limit_pair]

theorem round_add (x z : V p) : round p c b (A p x z) = A p (round p c b x) (round p c b z) := by
    unfold round run
    rw [ff_lateral_limit_add,cl104_step_add p g c.k,cl104_step_add p h c.k]

theorem round_scale (t : F) (z : V p) : round p c b (S p t z) = S p t (round p c b z) := by
    unfold round run
    rw [ff_lateral_limit_scale,cl104_step_scale p g c.k,cl104_step_scale p h c.k]

theorem back_read (z : V p) :
    B p U (L z) = B p U z ∧ B p (X o) (L z) = B p (X (s o)) z ∧
        B p (Y o) (L z) = B p (Y o) z := by
    have hu := ff_lateral_limit_pair p g true U z
    rw [cl104_lateral_fix_u p g c.k c.ko c.ki] at hu
    have hx := ff_lateral_limit_pair p g true (X (s o)) z
    rw [(ff_lateral_limit_arrows p g o).2.2.2.2.1] at hx
    have hf := ff_lateral_other_cut_fixed p g true c.g.secondOut (Ne.symm c.g.outOut)
        (Ne.symm c.g.inOut) (Y o)
    rw [show omegaHaarCompletion_reminimize p (ffBufferRead c.g.first.node c.g.first.arity c.g.secondOut) (Y o) =
        Y o from ff_buffer_read_same p c.g.first.node c.g.first.arity c.g.secondOut o] at hf
    have hy := ff_lateral_limit_pair p g true (Y o) z
    rw [hf] at hy
    exact ⟨hu,hx,hy⟩

def bank (z : V p) : F := B p U z
def record (z : V p) : F := B p (X (s o)) z
def slot (z : V p) : F := B p (Y o) z
def fresh (z : V p) : F := B p (Y (s o)) z

def drive (z : V p) : F := aa*bank p c z + -(q*record p c z)

theorem round_reads (z : V p) :
    record p c (round p c b z) = q*bank p c z + aa*record p c z ∧
    fresh p c (round p c b z) = q*drive p c b z + aa*slot p c z ∧
    bank p c (round p c b z) = aa*drive p c b z + -(q*slot p c z) := by
    obtain ⟨hu,hx,hy⟩ := back_read p c z
    have hs := step p c b (L z)
    dsimp only at hs
    rw [hu,hx,hy] at hs
    exact hs

theorem right_slot (z : V p) : slot p c (round p c b z) = B p (W o) z := by
    have ht := cl104_step_pair p h c.k c.lo b (W o) (T (L z))
    rw [cl104_step_w0 p h c.k c.li] at ht
    have hc := cross_read p g c.k c.ko b (L z) c.g.secondIn (Ne.symm c.g.outIn)
        (Ne.symm c.g.inIn) c.li o
    have hf := ff_lateral_other_cut_fixed p g true c.g.secondIn (Ne.symm c.g.outIn)
        (Ne.symm c.g.inIn) (W o)
    rw [show omegaHaarCompletion_reminimize p (ffBufferRead c.g.first.node c.g.first.arity c.g.secondIn) (W o) =
        W o from ff_buffer_read_same p c.g.first.node c.g.first.arity c.g.secondIn o] at hf
    have hw := ff_lateral_limit_pair p g true (W o) z
    rw [hf] at hw
    exact ht.trans (hc.trans hw)

theorem right_inlet (z : V p) (j : TreeN) :
    B p (W j) (round p c b z) = B p (W (s j)) z := by
    have ht := cl104_step_pair p h c.k c.lo b (W (s j)) (T (L z))
    rw [cl104_step_ws p h c.k c.li] at ht
    have hc := cross_read p g c.k c.ko b (L z) c.g.secondIn (Ne.symm c.g.outIn)
        (Ne.symm c.g.inIn) c.li (s j)
    have hf := ff_lateral_other_cut_fixed p g true c.g.secondIn (Ne.symm c.g.outIn)
        (Ne.symm c.g.inIn) (W (s j))
    rw [show omegaHaarCompletion_reminimize p (ffBufferRead c.g.first.node c.g.first.arity c.g.secondIn) (W (s j)) =
        W (s j) from ff_buffer_read_same p c.g.first.node c.g.first.arity c.g.secondIn (s j)] at hf
    have hw := ff_lateral_limit_pair p g true (W (s j)) z
    rw [hf] at hw
    exact ht.trans (hc.trans hw)

def prep (x y : F) : V p := A p (S p x U) (S p y (X (s o)))

theorem prep_reads (x y : F) : bank p c (prep p c x y) = x ∧
    record p c (prep p c x y) = y ∧ slot p c (prep p c x y) = 𝟘 ∧
    (∀ j, B p (W j) (prep p c x y) = 𝟘) := by
    have hyu : B p (Y o) U = 𝟘 :=
        ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.g.secondOut c.k
            (fun e => c.lo (congrArg Child.idx e.symm)) o o
    have hyx : B p (Y o) (X (s o)) = 𝟘 :=
        ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.g.secondOut c.g.first.out
            (fun e => c.g.outOut (congrArg Child.idx e.symm)) o (s o)
    unfold bank record slot prep
    simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        cl104_gUU,cl104_gVV,cl104_gUV p g c.k c.ko,cl104_gVU p g c.k c.ko,hyu,hyx,
        mul_one,mul_zero,add_zero,zero_add,true_and]
    intro j
    have hwu : B p (W j) U = 𝟘 :=
        ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.g.secondIn c.k
            (fun e => c.li (congrArg Child.idx e.symm)) j o
    have hwx : B p (W j) (X (s o)) = 𝟘 :=
        ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.g.secondIn c.g.first.out
            (fun e => c.g.outIn (congrArg Child.idx e.symm)) j (s o)
    rw [hwu,hwx,mul_zero,mul_zero,add_zero]

theorem prep_energy (x y : F) : B p (prep p c x y) (prep p c x y) = x*x+y*y := by
    have hh := prep_reads p c x y
    change B p (prep p c x y) (A p (S p x U) (S p y (X (s o)))) = _
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_comm p (prep p c x y) U,
        omegaHaarCompletion_pair_comm p (prep p c x y) (X (s o))]
    have h₁ : B p U (prep p c x y) = x := hh.1
    have h₂ : B p (X (s o)) (prep p c x y) = y := hh.2.1
    rw [h₁,h₂]

theorem direct_feedback (z : V p) (t : F) :
    fresh p c (round p c b (A p z (S p t (X (s o))))) =
        fresh p c (round p c b z) + t*(-(q*q)) := by
    unfold fresh
    rw [round_add,round_scale,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right]
    have hh := round_reads p c b (X (s o))
    have hb : bank p c (X (s o)) = 𝟘 := cl104_gUV p g c.k c.ko _
    have hr : record p c (X (s o)) = 𝟙 := cl104_gVV p g _
    have hs : slot p c (X (s o)) = 𝟘 :=
        ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.g.secondOut c.g.first.out
            (fun e => c.g.outOut (congrArg Child.idx e.symm)) o (s o)
    have he := hh.2.1
    unfold drive at he
    rw [hb,hr,hs,mul_zero,mul_one,zero_add,mul_neg,add_zero] at he
    change B p (Y (s o)) (round p c b (X (s o))) = _ at he
    rw [he]

theorem phase_energy (x y : F) :
    (aa*x + -(q*y))*(aa*x + -(q*y)) + (q*x+aa*y)*(q*x+aa*y) = x*x+y*y := by
    let i := PE.var o
    let j := PE.var (s o)
    let t := PE.var (s (s o))
    let w := PE.var (s (s (s o)))
    let d := i*t+ -(j*w)
    let r := j*t+i*w
    have hh := polyCheck_sound (lookup [aa,q,x,y]) (show polyCheck
        (d*d+r*r) ((j*j+i*i)*(t*t+w*w)) = true from by decide +kernel)
    change (aa*x+ -(q*y))*(aa*x+ -(q*y))+(q*x+aa*y)*(q*x+aa*y) = (q*q+aa*aa)*(x*x+y*y) at hh
    rw [cl104_beta_sq,one_mul] at hh
    exact hh

theorem unit_dark_then_return :
    let z := prep p c q aa
    let z₁ := round p c b z
    let z₂ := round p c b z₁
    B p z z = 𝟙 ∧ record p c z₁ = 𝟙 ∧ fresh p c z₁ = 𝟘 ∧
        bank p c z₁ = 𝟘 ∧ record p c z₂ = aa ∧
        fresh p c z₂ = -(q*q) ∧ bank p c z₂ = -(aa*q) ∧
        fresh p c z₂ ≠ 𝟘 ∧ record p c z₂ ≠ 𝟘 := by
    dsimp only
    let z := prep p c q aa
    let z₁ := round p c b z
    let z₂ := round p c b z₁
    obtain ⟨hu,hr,hs,hw⟩ := prep_reads p c q aa
    have hd : drive p c b z = 𝟘 := by
        unfold drive
        rw [hu,hr,mul_comm aa q,add_neg_cancel]
    obtain ⟨h₁,h₂,h₃⟩ := round_reads p c b z
    rw [hu,hr,cl104_beta_sq] at h₁
    rw [hd,hs,mul_zero,mul_zero,add_zero] at h₂
    rw [hd,hs,mul_zero,mul_zero,neg_zero,add_zero] at h₃
    have hs₁ : slot p c z₁ = 𝟘 := (right_slot p c b z).trans (hw o)
    have hd₁ : drive p c b z₁ = -q := by
        unfold drive
        rw [h₁,h₃,mul_zero,mul_one,zero_add]
    obtain ⟨h₄,h₅,h₆⟩ := round_reads p c b z₁
    rw [h₁,h₃,mul_zero,mul_one,zero_add] at h₄
    rw [hd₁,hs₁,mul_neg,mul_zero,add_zero] at h₅
    rw [hd₁,hs₁,mul_neg,mul_zero,neg_zero,add_zero] at h₆
    have hq := cl104_beta_ne_zero b
    have ha : aa ≠ 𝟘 := fun e => TreeR.lt_irrefl 𝟘 (e ▸ native_outlet_amplitude_pos b)
    refine ⟨(prep_energy p c q aa).trans (cl104_beta_sq b),h₁,h₂,h₃,h₄,h₅,h₆,?_,?_⟩
    · intro he
      rw [h₅] at he
      exact TreeR.mul_ne_zero' hq hq (by rw [← neg_neg (q*q),he,neg_zero])
    · rw [h₄]
      exact ha

theorem no_two_dark (z : V p) (hs : slot p c z = 𝟘) (ht : slot p c (round p c b z) = 𝟘)
    (h₁ : fresh p c (round p c b z) = 𝟘)
    (h₂ : fresh p c (round p c b (round p c b z)) = 𝟘) :
    bank p c z = 𝟘 ∧ record p c z = 𝟘 := by
    let w := round p c b z
    have hq := cl104_beta_ne_zero b
    have hd := (round_reads p c b z).2.1
    rw [h₁,hs,mul_zero,add_zero] at hd
    have hd₀ := TreeR.eq_zero_of_mul_eq_zero_of_ne hq hd.symm
    have hu := (round_reads p c b z).2.2
    rw [hd₀,hs,mul_zero,mul_zero,neg_zero,add_zero] at hu
    have he := (round_reads p c b w).2.1
    rw [h₂,ht,mul_zero,add_zero] at he
    have hd₁ := TreeR.eq_zero_of_mul_eq_zero_of_ne hq he.symm
    unfold drive at hd₁
    rw [hu,mul_zero,zero_add] at hd₁
    have hprod : q*record p c w = 𝟘 := by rw [← neg_neg (q*record p c w),hd₁,neg_zero]
    have hr := TreeR.eq_zero_of_mul_eq_zero_of_ne hq hprod
    have hrot := (round_reads p c b z).1
    change record p c w = _ at hrot
    have hrot₀ := hrot.symm.trans hr
    have henergy := phase_energy b (bank p c z) (record p c z)
    change drive p c b z*drive p c b z + (q*bank p c z+aa*record p c z)*(q*bank p c z+aa*record p c z) = _ at henergy
    rw [hd₀,hrot₀,zero_mul,add_zero] at henergy
    have hb := c109_mul_self_nonneg (bank p c z)
    have hc := c109_mul_self_nonneg (record p c z)
    have hb' := TreeR.add_le_add_right (bank p c z*bank p c z) hc
    rw [zero_add,add_comm (record p c z*record p c z),← henergy] at hb'
    have hc' := TreeR.add_le_add_right (record p c z*record p c z) hb
    rw [zero_add,← henergy] at hc'
    constructor
    · exact TreeR.eq_of_not_not_eq (fun hn => TreeR.mul_ne_zero' hn hn (TreeR.le_antisymm hb' hb))
    · exact TreeR.eq_of_not_not_eq (fun hn => TreeR.mul_ne_zero' hn hn (TreeR.le_antisymm hc' hc))

def activeEnergy (z : V p) : F := bank p c z*bank p c z + record p c z*record p c z

theorem active_ledger (z : V p) (hz : slot p c z = 𝟘) :
    activeEnergy p c (round p c b z) +
        fresh p c (round p c b z)*fresh p c (round p c b z) = activeEnergy p c z := by
    obtain ⟨hr,hf,hu⟩ := round_reads p c b z
    rw [hz,mul_zero,add_zero] at hf
    rw [hz,mul_zero,neg_zero,add_zero] at hu
    unfold activeEnergy
    rw [hr,hf,hu]
    let d := drive p c b z
    let r := q*bank p c z+aa*record p c z
    let i := PE.var o
    let j := PE.var (s o)
    let t := PE.var (s (s o))
    let w := PE.var (s (s (s o)))
    have hh := polyCheck_sound (lookup [aa,q,d,r]) (show polyCheck
        ((i*t)*(i*t)+w*w+(j*t)*(j*t)) ((j*j+i*i)*(t*t)+w*w) = true from by decide +kernel)
    change (aa*d)*(aa*d)+r*r+(q*d)*(q*d) = (q*q+aa*aa)*(d*d)+r*r at hh
    rw [cl104_beta_sq,one_mul] at hh
    change (aa*d)*(aa*d)+r*r+(q*d)*(q*d) = _
    rw [hh]
    exact phase_energy b (bank p c z) (record p c z)

def clean (z : V p) : Prop := slot p c z = 𝟘 ∧ ∀ j, B p (W j) z = 𝟘

theorem clean_next (z : V p) (hz : clean p c z) : clean p c (round p c b z) :=
    ⟨(right_slot p c b z).trans (hz.2 o),
        fun j => (right_inlet p c b z j).trans (hz.2 (s j))⟩

def emitted (z : V p) : TreeN → F
    | [] => 𝟘
    | _ :: n => emitted z n + fresh p c (UnaryPath.iterate (round p c b) (s n) z) *
        fresh p c (UnaryPath.iterate (round p c b) (s n) z)

theorem clean_orbit (z : V p) (hz : clean p c z) (n : TreeN) :
    clean p c (UnaryPath.iterate (round p c b) n z) := by
    induction n with
    | nil => exact hz
    | cons d n ih =>
        cases d
        exact clean_next p c b _ ih

theorem orbit_ledger (z : V p) (hz : clean p c z) (n : TreeN) :
    activeEnergy p c (UnaryPath.iterate (round p c b) n z) + emitted p c b z n =
        activeEnergy p c z := by
    induction n with
    | nil => exact add_zero _
    | cons d n ih =>
        cases d
        let w := UnaryPath.iterate (round p c b) n z
        change activeEnergy p c (round p c b w) +
            (emitted p c b z n + fresh p c (round p c b w)*fresh p c (round p c b w)) = _
        rw [add_comm (emitted p c b z n),← add_assoc,active_ledger p c b w (clean_orbit p c b z hz n).1]
        exact ih

theorem no_persistent_dark (z : V p) (hz : clean p c z) (n : TreeN)
    (h₁ : fresh p c (UnaryPath.iterate (round p c b) (s n) z) = 𝟘)
    (h₂ : fresh p c (UnaryPath.iterate (round p c b) (s (s n)) z) = 𝟘) :
    bank p c (UnaryPath.iterate (round p c b) n z) = 𝟘 ∧
        record p c (UnaryPath.iterate (round p c b) n z) = 𝟘 :=
    no_two_dark p c b _ (clean_orbit p c b z hz n).1 (clean_orbit p c b z hz (s n)).1 h₁ h₂

theorem returned_energy :
    let z := prep p c q aa
    let w := round p c b (round p c b z)
    record p c w*record p c w = aa*aa ∧
        fresh p c w*fresh p c w = ofQ (cl104BetaSqQ b*cl104BetaSqQ b) ∧
        bank p c w*bank p c w = (aa*aa)*(q*q) := by
    dsimp only
    obtain ⟨_,_,_,_,hr,hf,hu,_,_⟩ := unit_dark_then_return p c b
    rw [hr,hf,hu,neg_mul_neg,neg_mul_neg,mul_mul_mul_comm aa q aa q,
        cl104_beta_sq_rational,ofQ_mul]
    exact ⟨rfl,rfl,rfl⟩

theorem scaled_beta :
    TreeR.ConvergesTo (fun b => scaleArity b*(cl104Beta b*cl104Beta b)) (ofQ sixteenQ) := by
    have hh := native_scaled_emission_limit
    have he : (fun b => scaleArity b*(𝟙 + -nativeOutletSurvival b)) =
        (fun b => scaleArity b*(cl104Beta b*cl104Beta b)) := by
        funext b
        rw [native_outlet_emission_factor,cl104_beta_sq_rational]
    rw [he] at hh
    exact hh

theorem scaled_return_energy :
    TreeR.ConvergesTo (fun b =>
        (scaleArity b*scaleArity b) *
        (fresh p c (round p c b (round p c b (prep p c (cl104Beta b) (cl104A b)))) *
         fresh p c (round p c b (round p c b (prep p c (cl104Beta b) (cl104A b)))) ))
        (ofQ sixteenQ*ofQ sixteenQ) := by
    have hh := TreeR.converges_mul scaled_beta scaled_beta
    have he : (fun b => (scaleArity b*(cl104Beta b*cl104Beta b)) *
        (scaleArity b*(cl104Beta b*cl104Beta b))) =
        (fun b => (scaleArity b*scaleArity b) *
        (fresh p c (round p c b (round p c b (prep p c (cl104Beta b) (cl104A b)))) *
         fresh p c (round p c b (round p c b (prep p c (cl104Beta b) (cl104A b)))) )) := by
        funext b
        rw [(returned_energy p c b).2.1,ofQ_mul,← cl104_beta_sq_rational,mul_mul_mul_comm]
    rw [he] at hh
    exact hh

end CNNA.ClosedReturn
