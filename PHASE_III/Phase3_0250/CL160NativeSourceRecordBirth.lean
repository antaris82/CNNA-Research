import Phase3_0250.CL160NativePersistentRecordFeedback

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent CNNA.PersistentRecordFeedback CNNA.RetentionFeedback
namespace CNNA.SourceRecordBirth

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
local notation "gg" => c.g.second
local notation "X" => ffLateralOut p g
local notation "Y" => ffLateralOut p gg
local notation "I" => ffLateralIn p g
local notation "J" => ffLateralIn p gg
local notation "U" => cl104U p g c.k
local notation "q" => cl104Beta b
local notation "aa" => cl104A b
local notation "H" => ewBridgeOutletStep p g c.k b
local notation "T" => CNNA.ClosedReturn.round p c b
local notation "BK" => CNNA.ClosedReturn.bank p c
local notation "RC" => CNNA.ClosedReturn.record p c
local notation "SL" => CNNA.ClosedReturn.slot p c
local notation "FR" => CNNA.ClosedReturn.fresh p c
local notation "DR" => CNNA.ClosedReturn.drive p c b
local notation "C" => ffBufferRead c.g.first.node c.g.first.arity c.g.first.out
local notation "D" => ffBufferRead c.g.first.node c.g.first.arity c.g.secondOut

def source (x y t : F) : V p :=
    A p (S p x U) (A p (S p y (I o)) (S p t (I (s o))))

theorem source_bank (x y t : F) : B p U (source p c x y t) = x := by
    unfold source
    simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        cl104_gUU,cl104_gUW p g c.k c.ki,mul_one,mul_zero,add_zero]

theorem source_left_read (x y t : F) (j : TreeN) :
    B p (X j) (source p c x y t) = 𝟘 := by
    unfold source
    simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        cl104_gVU p g c.k c.ko,cl104_gVW,mul_zero,add_zero]

theorem source_inlet_reads (x y t : F) :
    B p (I o) (source p c x y t) = y ∧
        B p (I (s o)) (source p c x y t) = t := by
    have hh : o ≠ s o := by decide
    unfold source
    simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        cl104_gWU p g c.k c.ki,cl104_gWW,cl104_gWWne p g _ _ hh,
        cl104_gWWne p g _ _ hh.symm,mul_one,mul_zero,add_zero,zero_add,and_self]

theorem source_energy (x y t : F) :
    B p (source p c x y t) (source p c x y t) = x*x+(y*y+t*t) := by
    have hb := source_bank p c x y t
    obtain ⟨hl,hr⟩ := source_inlet_reads p c x y t
    change B p (A p (S p x U) (A p (S p y (I o)) (S p t (I (s o))))) (source p c x y t) = _
    rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_left,
        omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_left,
        omegaHaarCompletion_pair_scale_left,hb,hl,hr]

theorem source_projection (x y t : F) (d : Child (r248Arity c.g.first.arity))
    (hk : d.idx ≠ c.k.idx) (hi : d.idx ≠ c.g.first.inlet.idx) :
    P p (ffBufferRead c.g.first.node c.g.first.arity d) (source p c x y t) = Z p := by
    have hu : P p (ffBufferRead c.g.first.node c.g.first.arity d) U = Z p :=
        ff_buffer_read_cross p c.g.first.node c.g.first.arity d c.k hk o
    have h₀ : P p (ffBufferRead c.g.first.node c.g.first.arity d) (I o) = Z p :=
        ff_buffer_read_cross p c.g.first.node c.g.first.arity d c.g.first.inlet hi o
    have h₁ : P p (ffBufferRead c.g.first.node c.g.first.arity d) (I (s o)) = Z p :=
        ff_buffer_read_cross p c.g.first.node c.g.first.arity d c.g.first.inlet hi (s o)
    unfold source
    rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_add,
        omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_reminimize_scale,
        omegaHaarCompletion_reminimize_scale,hu,h₀,h₁,
        omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_scale_zeroVector,
        omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_add_zero,omegaHaarCompletion_add_zero]

theorem source_empty (x y t : F) :
    P p C (source p c x y t) = Z p ∧ P p D (source p c x y t) = Z p :=
    ⟨source_projection p c x y t c.g.first.out c.ko.symm c.g.first.separate,
      source_projection p c x y t c.g.secondOut c.lo.symm c.g.inOut.symm⟩

theorem source_right_slot (x y t : F) : SL (source p c x y t) = 𝟘 := by
    have hy : P p D (Y o) = Y o :=
        ff_buffer_read_same p c.g.first.node c.g.first.arity c.g.secondOut o
    unfold CNNA.ClosedReturn.slot
    calc
        _ = B p (P p D (Y o)) (source p c x y t) := congrArg (fun z => B p z (source p c x y t)) hy.symm
        _ = _ := by
            rw [omegaHaarCompletion_reminimize_selfAdjoint,(source_empty p c x y t).2,
                omegaHaarCompletion_pair_zero_right]

theorem source_right_inlet (x y t : F) (j : TreeN) :
    B p (J j) (source p c x y t) = 𝟘 := by
    let d := ffBufferRead c.g.first.node c.g.first.arity c.g.secondIn
    have hy : P p d (J j) = J j :=
        ff_buffer_read_same p c.g.first.node c.g.first.arity c.g.secondIn j
    have hz : P p d (source p c x y t) = Z p :=
        source_projection p c x y t c.g.secondIn c.li.symm c.g.inIn.symm
    calc
        _ = B p (P p d (J j)) (source p c x y t) := congrArg (fun z => B p z (source p c x y t)) hy.symm
        _ = _ := by rw [omegaHaarCompletion_reminimize_selfAdjoint,hz,omegaHaarCompletion_pair_zero_right]

theorem open_slot (z : V p) : B p (X o) (H z) = B p (I o) z := by
    have hh := cl104_step_pair p g c.k c.ko b (I o) z
    rw [cl104_step_w0 p g c.k c.ki] at hh
    exact hh

theorem open_inlet (z : V p) (j : TreeN) :
    B p (I j) (H z) = B p (I (s j)) z := by
    have hh := cl104_step_pair p g c.k c.ko b (I (s j)) z
    rw [cl104_step_ws p g c.k c.ki] at hh
    exact hh

theorem open_older (z : V p) (j : TreeN) :
    B p (X (s (s j))) (H z) = B p (X (s j)) z := by
    have hh := cl104_step_pair p g c.k c.ko b (X (s j)) z
    rw [cl104_step_vs p g c.k c.ko] at hh
    exact hh

def midBank (x y : F) : F := aa*(aa*x) + -(q*y)
def capture (x y t : F) : V p := H (H (H (source p c x y t)))

theorem capture_reads (x y t : F) :
    BK (capture p c b x y t) = aa*midBank b x y + -(q*t) ∧
        RC (capture p c b x y t) = q*midBank b x y+aa*t ∧
        tailRead p c o (capture p c b x y t) = q*(aa*x)+aa*y ∧
        tailRead p c (s o) (capture p c b x y t) = q*x := by
    let z := source p c x y t
    have h₁ := single p g c.k c.ko c.ki b z
    change B p U (H z) = aa*B p U z + -(q*B p (X o) z) ∧
        B p (X (s o)) (H z) = q*B p U z+aa*B p (X o) z at h₁
    have hbank : B p U z = x := source_bank p c x y t
    have hslot : B p (X o) z = 𝟘 := source_left_read p c x y t o
    obtain ⟨hI₀,hI₁⟩ := source_inlet_reads p c x y t
    rw [hbank,hslot,mul_zero,neg_zero,add_zero] at h₁
    have hs₁ : B p (X o) (H z) = y := (open_slot p c b z).trans hI₀
    have hs₂ : B p (X o) (H (H z)) = t :=
        (open_slot p c b (H z)).trans ((open_inlet p c b z o).trans hI₁)
    have h₂ := single p g c.k c.ko c.ki b (H z)
    rw [h₁.1,hs₁] at h₂
    have h₃ := single p g c.k c.ko c.ki b (H (H z))
    rw [h₂.1,hs₂] at h₃
    refine ⟨h₃.1,h₃.2,?_,?_⟩
    · exact (open_older p c b (H (H z)) o).trans h₂.2
    · have h₁out : B p (X (s o)) (H z) = q*x := by rw [h₁.2,mul_zero,add_zero]
      exact (open_older p c b (H (H z)) (s o)).trans
        ((open_older p c b (H z) o).trans h₁out)

theorem capture_right_slot (x y t : F) : SL (capture p c b x y t) = 𝟘 := by
    unfold capture CNNA.ClosedReturn.slot
    change B p (mode p g c.g.secondOut o) (H (H (H (source p c x y t)))) = _
    rw [cross_read p g c.k c.ko b _ c.g.secondOut c.g.outOut.symm c.g.inOut.symm c.lo o,
        cross_read p g c.k c.ko b _ c.g.secondOut c.g.outOut.symm c.g.inOut.symm c.lo o,
        cross_read p g c.k c.ko b _ c.g.secondOut c.g.outOut.symm c.g.inOut.symm c.lo o]
    exact source_right_slot p c x y t

theorem capture_right_inlet (x y t : F) (j : TreeN) :
    B p (J j) (capture p c b x y t) = 𝟘 := by
    unfold capture
    change B p (mode p g c.g.secondIn j) (H (H (H (source p c x y t)))) = _
    rw [cross_read p g c.k c.ko b _ c.g.secondIn c.g.outIn.symm c.g.inIn.symm c.li j,
        cross_read p g c.k c.ko b _ c.g.secondIn c.g.outIn.symm c.g.inIn.symm c.li j,
        cross_read p g c.k c.ko b _ c.g.secondIn c.g.outIn.symm c.g.inIn.symm c.li j]
    exact source_right_inlet p c x y t j

theorem capture_energy (x y t : F) :
    B p (capture p c b x y t) (capture p c b x y t) = x*x+(y*y+t*t) := by
    unfold capture
    rw [cl104_step_pair p g c.k c.ko,cl104_step_pair p g c.k c.ko,
        cl104_step_pair p g c.k c.ko,source_energy]

theorem capture_label (x y t : F) (n : TreeN) :
    phaseLabel p c (orbit p c b (capture p c b x y t) n) =
        (q*(aa*x)+aa*y)*(q*x) := by
    rw [label_orbit]
    unfold phaseLabel
    obtain ⟨_,_,h₁,h₂⟩ := capture_reads p c b x y t
    rw [h₁,h₂]

theorem source_blank_label (x y t : F) (n : TreeN) :
    phaseLabel p c (orbit p c b (source p c x y t) n) = 𝟘 := by
    rw [label_orbit]
    unfold phaseLabel tailRead
    rw [source_left_read,source_left_read,mul_zero]

theorem capture_matched (x y t : F) (n : TreeN) :
    B p (capture p c b x y t) (capture p c b x y t) =
        B p (capture p c b x y (-t)) (capture p c b x y (-t)) ∧
    phaseLabel p c (orbit p c b (capture p c b x y t) n) =
        phaseLabel p c (orbit p c b (capture p c b x y (-t)) n) := by
    rw [capture_energy,capture_energy,neg_mul_neg,capture_label,capture_label]
    exact ⟨rfl,rfl⟩

theorem capture_fresh (x y t : F) :
    FR (T (capture p c b x y t)) =
        q*(aa*(aa*midBank b x y + -(q*t)) + -(q*(q*midBank b x y+aa*t))) := by
    have hh := (CNNA.ClosedReturn.round_reads p c b (capture p c b x y t)).2.1
    obtain ⟨hb,hr,_,_⟩ := capture_reads p c b x y t
    unfold CNNA.ClosedReturn.drive at hh
    rw [hb,hr,capture_right_slot,mul_zero,add_zero] at hh
    exact hh

theorem matched_fresh_difference (x y t : F) :
    FR (T (capture p c b x y t)) + -(FR (T (capture p c b x y (-t)))) =
        -((aa+aa)*(q*q)*(t+t)) := by
    rw [capture_fresh,capture_fresh]
    let i := PE.var o
    let j := PE.var (s o)
    let k := PE.var (s (s o))
    let l := PE.var (s (s (s o)))
    let f := fun t : PE => j*(i*(i*k+ -(j*t))+ -(j*(j*k+i*t)))
    exact polyCheck_sound (lookup [aa,q,midBank b x y,t])
        (show polyCheck (f l+ -(f (-l))) (-((i+i)*(j*j)*(l+l))) = true from by decide +kernel)

theorem two_nonzero : (omegaRealTwo : F) ≠ 𝟘 := by
    have h₁ : (𝟘 : F) < 𝟙 := TreeR.zero_lt_one
    have h₂ := TreeR.add_lt_add_right (𝟙 : F) h₁
    rw [zero_add] at h₂
    exact fun he => TreeR.lt_irrefl 𝟘 (he ▸ (TreeR.lt_trans h₁ h₂))

theorem amplitude_ne : aa ≠ 𝟘 :=
    fun he => TreeR.lt_irrefl 𝟘 (he ▸ CNNA.PaperFNativeSampling.native_outlet_amplitude_pos b)

theorem doubled_ne (r : F) (hr : r ≠ 𝟘) : r+r ≠ 𝟘 := by
    rw [← omegaRealTwo_mul_eq_add]
    exact TreeR.mul_ne_zero' two_nonzero hr

theorem matched_fresh_different (x y t : F) (ht : t ≠ 𝟘) :
    FR (T (capture p c b x y t)) ≠ FR (T (capture p c b x y (-t))) := by
    intro he
    have hd := matched_fresh_difference p c b x y t
    rw [he,add_neg_cancel] at hd
    have hn := TreeR.mul_ne_zero'
        (TreeR.mul_ne_zero' (doubled_ne aa (amplitude_ne b))
            (TreeR.mul_ne_zero' (cl104_beta_ne_zero b) (cl104_beta_ne_zero b)))
        (doubled_ne t ht)
    exact hn (by rw [← neg_neg ((aa+aa)*(q*q)*(t+t)),← hd,neg_zero])

theorem theta_pos : 𝟘 < aa*(q*q) := by
    have hq : (𝟘 : F) < q*q := by
        rw [cl104_beta_sq_rational,← ofQ_zero]
        exact TreeR.ofQ_lt_ofQ (cl104_beta_sq_pos b)
    exact TreeR.mul_pos (CNNA.PaperFNativeSampling.native_outlet_amplitude_pos b) hq

theorem positive_label (t : F) (n : TreeN) :
    phaseLabel p c (orbit p c b (capture p c b 𝟙 (q+q) t) n) =
        aa*(q*q)+aa*(q*q)+aa*(q*q) := by
    rw [capture_label,mul_one,mul_one]
    let i := PE.var o
    let j := PE.var (s o)
    exact polyCheck_sound (lookup [aa,q])
        (show polyCheck ((j*i+i*(j+j))*j) (i*(j*j)+i*(j*j)+i*(j*j)) = true from by decide +kernel)

theorem negative_label (t : F) (n : TreeN) :
    phaseLabel p c (orbit p c b (capture p c b 𝟙 (-(q+q)) t) n) = -(aa*(q*q)) := by
    rw [capture_label,mul_one,mul_one]
    let i := PE.var o
    let j := PE.var (s o)
    exact polyCheck_sound (lookup [aa,q])
        (show polyCheck ((j*i+i*(-(j+j)))*j) (-(i*(j*j))) = true from by decide +kernel)

theorem label_phase_pair (t : F) (n : TreeN) :
    B p (capture p c b 𝟙 (q+q) t) (capture p c b 𝟙 (q+q) t) =
        B p (capture p c b 𝟙 (-(q+q)) t) (capture p c b 𝟙 (-(q+q)) t) ∧
    𝟘 < phaseLabel p c (orbit p c b (capture p c b 𝟙 (q+q) t) n) ∧
    phaseLabel p c (orbit p c b (capture p c b 𝟙 (-(q+q)) t) n) < 𝟘 := by
    rw [capture_energy,capture_energy,neg_mul_neg,positive_label,negative_label]
    have hp := theta_pos b
    have h₂ := TreeR.add_lt_add_right (aa*(q*q)) hp
    rw [zero_add] at h₂
    have h₃ := TreeR.add_lt_add_right (aa*(q*q)) h₂
    have hn := TreeR.add_lt_add_right (-(aa*(q*q))) hp
    rw [zero_add,add_neg_cancel] at hn
    exact ⟨rfl,TreeR.lt_trans hp (TreeR.lt_trans h₂ h₃),hn⟩

def tunedInput : F := (q+q)*aa
def tunedLast : F := aa*aa*(aa*aa+ -(q*q))
def tuned : V p := capture p c b (tunedInput b) 𝟘 (tunedLast b)

theorem tuned_reads : BK (tuned p c b) = (aa*aa)*q ∧
    RC (tuned p c b) = (aa*aa)*aa := by
    obtain ⟨hb,hr,_,_⟩ := capture_reads p c b (tunedInput b) 𝟘 (tunedLast b)
    change BK (tuned p c b) = _ at hb
    change RC (tuned p c b) = _ at hr
    unfold midBank tunedInput tunedLast at hb hr
    rw [mul_zero,neg_zero,add_zero] at hb hr
    let i := PE.var o
    let j := PE.var (s o)
    let m := i*(i*((j+j)*i))
    let l := i*i*(i*i+ -(j*j))
    have h₁ := polyCheck_sound (lookup [aa,q])
        (show polyCheck (i*m+ -(j*l)) ((j*j+i*i)*(i*i*j)) = true from by decide +kernel)
    have h₂ := polyCheck_sound (lookup [aa,q])
        (show polyCheck (j*m+i*l) ((j*j+i*i)*(i*i*i)) = true from by decide +kernel)
    change aa*(aa*(aa*((q+q)*aa))) + -(q*(aa*aa*(aa*aa+ -(q*q)))) =
        (q*q+aa*aa)*(aa*aa*q) at h₁
    change q*(aa*(aa*((q+q)*aa))) + aa*(aa*aa*(aa*aa+ -(q*q))) =
        (q*q+aa*aa)*(aa*aa*aa) at h₂
    rw [cl104_beta_sq,one_mul] at h₁ h₂
    exact ⟨hb.trans h₁,hr.trans h₂⟩

theorem tuned_label_nonzero (n : TreeN) :
    phaseLabel p c (orbit p c b (tuned p c b) n) ≠ 𝟘 := by
    unfold tuned
    rw [capture_label,mul_zero,add_zero]
    have hq := cl104_beta_ne_zero b
    have ha := amplitude_ne b
    have hu : tunedInput b ≠ 𝟘 := TreeR.mul_ne_zero' (doubled_ne q hq) ha
    exact TreeR.mul_ne_zero' (TreeR.mul_ne_zero' hq (TreeR.mul_ne_zero' ha hu))
        (TreeR.mul_ne_zero' hq hu)

theorem tuned_dark_then_regeneration :
    FR (T (tuned p c b)) = 𝟘 ∧ RC (T (tuned p c b)) = aa*aa ∧
        FR (T (T (tuned p c b))) = -(q*q*(aa*aa)) ∧ FR (T (T (tuned p c b))) ≠ 𝟘 := by
    let z := tuned p c b
    obtain ⟨hb,hr⟩ := tuned_reads p c b
    have hs : SL z = 𝟘 := capture_right_slot p c b _ _ _
    have hi : B p (J o) z = 𝟘 := capture_right_inlet p c b _ _ _ o
    have hz : DR z = 𝟘 := by
        unfold CNNA.ClosedReturn.drive
        rw [hb,hr]
        let i := PE.var o
        let j := PE.var (s o)
        exact polyCheck_sound (lookup [aa,q])
            (show polyCheck (i*(i*i*j)+ -(j*(i*i*i))) PE.zero = true from by decide +kernel)
    obtain ⟨hr₁,hf₁,hb₁⟩ := CNNA.ClosedReturn.round_reads p c b z
    rw [hb,hr] at hr₁
    let i := PE.var o
    let j := PE.var (s o)
    have hp := polyCheck_sound (lookup [aa,q])
        (show polyCheck (j*(i*i*j)+i*(i*i*i)) ((j*j+i*i)*(i*i)) = true from by decide +kernel)
    change q*(aa*aa*q)+aa*(aa*aa*aa) = (q*q+aa*aa)*(aa*aa) at hp
    rw [cl104_beta_sq,one_mul] at hp
    have hr' := hr₁.trans hp
    rw [hz,hs,mul_zero,mul_zero,add_zero] at hf₁
    rw [hz,hs,mul_zero,mul_zero,neg_zero,add_zero] at hb₁
    have hs₁ : SL (T z) = 𝟘 := (CNNA.ClosedReturn.right_slot p c b z).trans hi
    have hd₁ : DR (T z) = -(q*(aa*aa)) := by
        unfold CNNA.ClosedReturn.drive
        rw [hb₁,hr',mul_zero,zero_add]
    have hf₂ := (CNNA.ClosedReturn.round_reads p c b (T z)).2.1
    rw [hd₁,hs₁,mul_zero,add_zero,mul_neg,← mul_assoc] at hf₂
    refine ⟨hf₁,hr',hf₂,?_⟩
    rw [hf₂]
    intro he
    have hn := TreeR.mul_ne_zero' (TreeR.mul_ne_zero' (cl104_beta_ne_zero b) (cl104_beta_ne_zero b))
        (TreeR.mul_ne_zero' (amplitude_ne b) (amplitude_ne b))
    exact hn (by rw [← neg_neg (q*q*(aa*aa)),he,neg_zero])

theorem label_not_sufficient (f : F → F)
    (hf : ∀ x y t : F, FR (T (capture p c b x y t)) =
        f (phaseLabel p c (capture p c b x y t))) : False := by
    have hl : phaseLabel p c (capture p c b 𝟙 𝟘 𝟙) =
        phaseLabel p c (capture p c b 𝟙 𝟘 (-𝟙)) :=
        (capture_matched p c b 𝟙 𝟘 𝟙 o).2
    have hh := (hf 𝟙 𝟘 𝟙).trans ((congrArg f hl).trans (hf 𝟙 𝟘 (-𝟙)).symm)
    have h₁ : (𝟙 : F) ≠ 𝟘 := fun he => TreeR.lt_irrefl 𝟘 (he ▸ TreeR.zero_lt_one)
    exact matched_fresh_different p c b 𝟙 𝟘 𝟙 h₁ hh

theorem tuned_label_exact (n : TreeN) :
    phaseLabel p c (orbit p c b (tuned p c b) n) =
        (omegaRealTwo*omegaRealTwo)*(aa*aa*aa)*(q*q*(q*q)) := by
    unfold tuned
    rw [capture_label,mul_zero,add_zero]
    unfold tunedInput omegaRealTwo
    let i := PE.var o
    let j := PE.var (s o)
    let k := PE.one+PE.one
    exact polyCheck_sound (lookup [aa,q])
        (show polyCheck ((j*(i*((j+j)*i)))*(j*((j+j)*i)))
            ((k*k)*(i*i*i)*(j*j*(j*j))) = true from by decide +kernel)

theorem tuned_label_feedback_ledger (n : TreeN) :
    aa*phaseLabel p c (orbit p c b (tuned p c b) n) =
        (omegaRealTwo*omegaRealTwo)*(FR (T (T (tuned p c b)))*FR (T (T (tuned p c b)))) := by
    rw [tuned_label_exact,(tuned_dark_then_regeneration p c b).2.2.1]
    let i := PE.var o
    let j := PE.var (s o)
    let k := PE.var (s (s o))
    exact polyCheck_sound (lookup [aa,q,omegaRealTwo])
        (show polyCheck (i*((k*k)*(i*i*i)*(j*j*(j*j))))
            ((k*k)*((-(j*j*(i*i)))*(-(j*j*(i*i))))) = true from by decide +kernel)

open CNNA.PaperFNativeSampling in
theorem amplitude_limit : TreeR.ConvergesTo cl104A (𝟙 : F) := by
    let eight : F := (𝟙+𝟙)*((𝟙+𝟙)*(𝟙+𝟙))
    have hl := native_lambda_converges
    have hh := TreeR.converges_add (omegaRealConverges_constant (𝟙 : F))
        (TreeR.converges_neg (TreeR.converges_mul (omegaRealConverges_constant eight)
        (TreeR.converges_mul hl (TreeR.converges_add (omegaRealConverges_constant (𝟙 : F)) (TreeR.converges_neg hl)))))
    simp only [neg_zero,add_zero,zero_mul,mul_zero] at hh
    have he : (fun b => 𝟙 + -(eight*(ofQ (ffGapAdjacent b)*(𝟙 + -ofQ (ffGapAdjacent b))))) = cl104A := by
        funext b
        exact (cl104_a_closed b).symm
    rw [he] at hh
    exact hh

theorem beta_square_limit :
    TreeR.ConvergesTo (fun b => cl104Beta b*cl104Beta b) (𝟘 : F) := by
    have h := TreeR.converges_add (omegaRealConverges_constant (𝟙 : F))
        (TreeR.converges_neg (TreeR.converges_mul amplitude_limit amplitude_limit))
    rw [mul_one,add_neg_cancel] at h
    have he : (fun b => 𝟙 + -(cl104A b*cl104A b)) = (fun b => cl104Beta b*cl104Beta b) := by
        funext b
        rw [← cl104_beta_sq b,add_assoc,add_neg_cancel,add_zero]
    rw [he] at h
    exact h

open CNNA.PaperFNativeSampling in
theorem scaled_tuned_return_energy :
    TreeR.ConvergesTo (fun b => (scaleArity b*scaleArity b)*
        (CNNA.ClosedReturn.fresh p c (CNNA.ClosedReturn.round p c b (CNNA.ClosedReturn.round p c b (tuned p c b)))*
         CNNA.ClosedReturn.fresh p c (CNNA.ClosedReturn.round p c b (CNNA.ClosedReturn.round p c b (tuned p c b)))))
        (ofQ sixteenQ*ofQ sixteenQ) := by
    have hs := TreeR.converges_mul CNNA.ClosedReturn.scaled_beta CNNA.ClosedReturn.scaled_beta
    have ha := TreeR.converges_mul amplitude_limit amplitude_limit
    have hh := TreeR.converges_mul hs (TreeR.converges_mul ha ha)
    simp only [mul_one] at hh
    have he : (fun b => (scaleArity b*(cl104Beta b*cl104Beta b))*
        (scaleArity b*(cl104Beta b*cl104Beta b))*
        ((cl104A b*cl104A b)*(cl104A b*cl104A b))) =
        (fun b => (scaleArity b*scaleArity b)*
        (CNNA.ClosedReturn.fresh p c (CNNA.ClosedReturn.round p c b (CNNA.ClosedReturn.round p c b (tuned p c b)))*
         CNNA.ClosedReturn.fresh p c (CNNA.ClosedReturn.round p c b (CNNA.ClosedReturn.round p c b (tuned p c b))))) := by
        funext b
        rw [(tuned_dark_then_regeneration p c b).2.2.1]
        let i := PE.var o
        let j := PE.var (s o)
        let k := PE.var (s (s o))
        exact polyCheck_sound (lookup [scaleArity b,cl104A b,cl104Beta b])
            (show polyCheck ((i*(k*k))*(i*(k*k))*((j*j)*(j*j)))
                ((i*i)*((-(k*k*(j*j)))*(-(k*k*(j*j))))) = true from by decide +kernel)
    rw [he] at hh
    exact hh

open CNNA.PaperFNativeSampling in
theorem scaled_tuned_label (n : TreeN → TreeN) :
    TreeR.ConvergesTo (fun b => (scaleArity b*scaleArity b)*
        phaseLabel p c (orbit p c b (tuned p c b) (n b)))
        ((omegaRealTwo*omegaRealTwo)*(ofQ sixteenQ*ofQ sixteenQ)) := by
    have hs := TreeR.converges_mul CNNA.ClosedReturn.scaled_beta CNNA.ClosedReturn.scaled_beta
    have ha := TreeR.converges_mul (TreeR.converges_mul amplitude_limit amplitude_limit) amplitude_limit
    have hh := TreeR.converges_mul
        (TreeR.converges_mul (omegaRealConverges_constant (omegaRealTwo*omegaRealTwo)) ha) hs
    simp only [mul_one] at hh
    have he : (fun b => ((omegaRealTwo*omegaRealTwo)*(cl104A b*cl104A b*cl104A b))*
        ((scaleArity b*(cl104Beta b*cl104Beta b))*(scaleArity b*(cl104Beta b*cl104Beta b)))) =
        (fun b => (scaleArity b*scaleArity b)*phaseLabel p c (orbit p c b (tuned p c b) (n b))) := by
        funext b
        rw [tuned_label_exact]
        let i := PE.var o
        let j := PE.var (s o)
        let k := PE.var (s (s o))
        let l := PE.var (s (s (s o)))
        let lhs := ((l*l)*(j*j*j))*((i*(k*k))*(i*(k*k)))
        let rhs := (i*i)*((l*l)*(j*j*j)*(k*k*(k*k)))
        exact polyCheck_sound (lookup [scaleArity b,cl104A b,cl104Beta b,omegaRealTwo])
            (show polyCheck lhs rhs = true from by decide +kernel)
    rw [he] at hh
    exact hh

theorem unscaled_tuned_label (n : TreeN → TreeN) :
    TreeR.ConvergesTo (fun b => phaseLabel p c (orbit p c b (tuned p c b) (n b))) (𝟘 : F) := by
    have ha := TreeR.converges_mul (TreeR.converges_mul amplitude_limit amplitude_limit) amplitude_limit
    have hs := TreeR.converges_mul beta_square_limit beta_square_limit
    have hh := TreeR.converges_mul
        (TreeR.converges_mul (omegaRealConverges_constant (omegaRealTwo*omegaRealTwo)) ha) hs
    simp only [mul_one,mul_zero] at hh
    have he : (fun b => (omegaRealTwo*omegaRealTwo)*(cl104A b*cl104A b*cl104A b)*
        (cl104Beta b*cl104Beta b*(cl104Beta b*cl104Beta b))) =
        (fun b => phaseLabel p c (orbit p c b (tuned p c b) (n b))) := by
        funext b
        exact (tuned_label_exact p c b (n b)).symm
    rw [he] at hh
    exact hh

end CNNA.SourceRecordBirth
