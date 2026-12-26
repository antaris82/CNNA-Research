import Phase3_0262.CR03c95fa5Preparation

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent (Ports)
open CNNA.MemoryGeometry CNNA.MemoryLaw CNNA.OrbitShift CNNA.SourcePreparation
open CNNA.PairedRadiation CNNA.FeedbackLaw CNNA.EmissionBalance

namespace CNNA.PreparedAnalyzer

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "K" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "I" => UnaryPath.iterate
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
variable (p : N) (c : Ports) (b : TreeN) (t : K) (weak : Bool)
local notation "a" => cl104A b
local notation "r" => (a * a)
local notation "β" => cl104Beta b
local notation "M" => MemoryGeometry.ray p c b t
local notation "U" => cl104U p c.g.first c.k
local notation "F" => MemoryLaw.drive p c b t weak
local notation "Y" => residual p c b t weak
local notation "L" => BlindPrefix.sample p c b t weak
local notation "O" => atOut p c
local notation "X" => MemorySpectrum.pulse p c b t weak

def frame (d : Bool) (m k : TreeN) :=
    I F (k+s (s m)) (Y (M d) d m)
local notation "W" => frame p c b t weak

theorem retained (ht : (𝟙+r)*t=𝟙) (d : Bool) (m k : TreeN) :
    O (W d m k) k = X d (s m) ∧ O (W d m k) (s k) = X d m ∧
    O (W d m k) (s (s k)) = (𝟘,𝟘) := by
    have h₁ (n : TreeN) (hn : TreeN.PathLE m n) : L (Y (M d) d m) (s n) o = X d n := by
      rw [residual_late p c b t weak ht (M d) d m (s n) o
          (by rw [TreeN.add_zero]; exact TreeN.lt_succ_of_le hn),BlindPrefix.sample,forward_ray]
      rfl
    change L (Y (M d) d m) (k+s (s m)) k = _ ∧
      L (Y (M d) d m) (k+s (s m)) (s k) = _ ∧
      L (Y (M d) d m) (k+s (s m)) (s (s k)) = _
    refine ⟨(BlindPrefix.shifted p c b t weak ht _ _ _).trans (h₁ (s m) (TreeN.le_succ m)),?_,?_⟩
    · rw [TreeN.add_succ,← TreeN.succ_add,BlindPrefix.shifted p c b t weak ht]
      exact h₁ m (TreeN.le_refl _)
    · apply residual_early p c b t weak ht
      rw [TreeN.add_succ,TreeN.add_succ,TreeN.add_succ,TreeN.add_succ,TreeN.add_comm]
      exact TreeN.le_refl _

theorem area_bridge (ht : (𝟙+r)*t=𝟙) (d : Bool) (m k : TreeN) :
    RealAnalyzer.area p c (W d m k) k =
      PairedRadiation.area p c (orbit p c b (orders weak d) U (s (s m))) := by
    obtain ⟨hn,hp,_⟩ := retained p c b t weak ht d m k
    rw [RealAnalyzer.area,hn,hp,MemorySpectrum.pulse,MemorySpectrum.pulse,
        observed p c b t ht,observed p c b t ht,PairedRadiation.area]
    have he : O (orbit p c b (orders weak d) U (s (s m))) (s o) =
        O (orbit p c b (orders weak d) U (s m)) o := by
      change O (applyOrder p c b (orders weak d (s m)) (orbit p c b (orders weak d) U (s m))) (s o) = _
      cases orders weak d (s m) <;> simp only [applyOrder,PairedRadiation.out_stream,swap_out_stream]
    rw [he]
    rfl

theorem area_zero_iff (ht : (𝟙+r)*t=𝟙) (d : Bool) (m k : TreeN) :
    RealAnalyzer.area p c (W d m k) k = 𝟘 ↔ weak = false := by
    rw [area_bridge p c b t weak ht,detect p c b _ U (bank_clean p c) (bank_empty p c)
        (bank_positive p c)]
    change follow weak (orders weak d m) = orders weak d m ↔ _
    cases weak <;> cases orders _ d m <;> decide

def reverse (z : C) : C := (z.2,z.1)
def advance (w : Bool) (ρ : K) (z : C) : C :=
    if w then (ρ*z.2,ρ*z.1) else (ρ*z.1,ρ*z.2)

theorem pulse_pair (ht : (𝟙+r)*t=𝟙) (m : TreeN) : X true m = reverse (X false m) := by
    have h : orders weak true m = !(orders weak false m) := by
      induction m with
      | nil => rfl
      | cons j m ih =>
        cases j
        change follow weak (orders weak true m) = !(follow weak (orders weak false m))
        rw [ih]
        cases weak <;> rfl
    rw [MemorySpectrum.pulse_shape p c b t ht,MemorySpectrum.pulse_shape p c b t ht,
        PaperFNativeSampling.creal_scale,PaperFNativeSampling.creal_scale,h]
    cases orders weak false m <;> rfl

theorem pulse_step (ht : (𝟙+r)*t=𝟙) (d : Bool) (m : TreeN) :
    X d (s m) = advance weak r (X d m) := by
    have h : orders weak d (s m) = follow weak (orders weak d m) := rfl
    rw [MemorySpectrum.pulse_shape p c b t ht,MemorySpectrum.pulse_shape p c b t ht,
        PaperFNativeSampling.creal_scale,PaperFNativeSampling.creal_scale,h,cl104_pow_succ]
    cases weak <;> cases orders _ d m <;>
      simp only [follow,Bool.not_false,Bool.not_true,WeightedPair.shape,r179ComplexScale,
        advance,ite_true,Bool.false_eq_true,ite_false,mul_assoc]

def gap (z : C) := z.1*z.1 + -(z.2*z.2)

theorem pulse_gap (ht : (𝟙+r)*t=𝟙) (d : Bool) (m : TreeN) : gap (X d m) ≠ 𝟘 := by
    have hr : 𝟘 < cl104Pow r m := by
      induction m with
      | nil => exact zero_lt_one
      | cons j n ih =>
        cases j
        change 𝟘 < cl104Pow r (s n)
        rw [cl104_pow_succ]
        exact TreeR.mul_pos (PaperFNativeSampling.native_outlet_survival_interval b).1 ih
    let x := cl104Pow r m * β
    have hx : x ≠ 𝟘 := TreeR.mul_ne_zero' (r171Positive_ne_zero _ hr) (cl104_beta_ne_zero b)
    have h : gap (x,a*x) ≠ 𝟘 := by
      change PairedRadiation.wedge (x,a*x) (a*x,x) ≠ 𝟘
      rw [cross_formula]
      exact TreeR.mul_ne_zero' (TreeR.mul_ne_zero' (cl104_beta_ne_zero b) (cl104_beta_ne_zero b))
          (TreeR.mul_ne_zero' hx hx)
    rw [MemorySpectrum.pulse_shape p c b t ht,PaperFNativeSampling.creal_scale]
    have he : cl104Pow r m*(a*β) = a*x := mul_left_comm _ _ _
    cases orders weak d m
    · change gap (x,cl104Pow r m*(a*β)) ≠ 𝟘
      rw [he]
      exact h
    · change gap (cl104Pow r m*(a*β),x) ≠ 𝟘
      rw [he]
      intro hh
      apply h
      rw [show gap (x,a*x) = -(gap (a*x,x)) by
        simp only [gap,neg_add,neg_neg,add_comm],hh,neg_zero]

def response (w : Bool) (ρ q : K) (z : C) :=
    let u := z.1
    let v := (advance w ρ z).1 + z.2
    u*u + v*v + -(q*u*v + q*u*v)

def factor (w : Bool) (ρ q : K) :=
    if w then -(ρ*(ρ + (𝟙+𝟙))) else ρ * (ρ + -(q+q))

theorem response_difference (w : Bool) (ρ q : K) (z : C) :
    response w ρ q z + -(response w ρ q (reverse z)) = factor w ρ q * gap z := by
    let x := PE.var o
    let y := PE.var (s o)
    let u := PE.var (s (s o))
    let v := PE.var (s (s (s o)))
    let f (i j : PE) := i*i+j*j + -(v*i*j + v*i*j)
    cases w
    · exact polyCheck_sound (lookup [z.1,z.2,ρ,q]) (show polyCheck
          (f x (u*x+y) + -(f y (u*y+x))) ((u * (u + -(v+v))) * (x*x + -(y*y))) = true
            from by decide +kernel)
    · exact polyCheck_sound (lookup [z.1,z.2,ρ,q]) (show polyCheck
          (f x (u*y+y) + -(f y (u*x+x))) ((-(u * (u+(PE.one+PE.one)))) * (x*x + -(y*y))) = true
            from by decide +kernel)

def power (q : K) (d : Bool) (m k : TreeN) :=
    RealAnalyzer.energy p c (𝟙,𝟘) (𝟘,𝟙) q (W d m k) k

local notation "E" => power p c b t weak

theorem measured (ht : (𝟙+r)*t=𝟙) (q : K) (d : Bool) (m k : TreeN) :
    E q d m k = response weak r q (X d m) := by
    obtain ⟨hn,hp,hz⟩ := retained p c b t weak ht d m k
    simp only [power,RealAnalyzer.energy,RealAnalyzer.trace,RealAnalyzer.tap,RealAnalyzer.dot,
        hn,hp,hz,pulse_step p c b t weak ht,one_mul,zero_mul,add_zero,zero_add,response]

theorem power_difference (ht : (𝟙+r)*t=𝟙) (q : K) (m k : TreeN) :
    E q false m k + -(E q true m k) = factor weak r q * gap (X false m) := by
    rw [measured p c b t weak ht,measured p c b t weak ht,pulse_pair p c b t weak ht,
        response_difference]

private theorem diff_zero (x y : K) : x + -y = 𝟘 ↔ x = y := by
    constructor
    · intro h
      exact add_right_cancel (h.trans (add_neg_cancel y).symm)
    · intro h
      rw [h,add_neg_cancel]

theorem factor_zero (q : K) : factor weak r q = 𝟘 ↔ weak = false ∧ r = q+q := by
    have hr : 𝟘 < r := (PaperFNativeSampling.native_outlet_survival_interval b).1
    have hrn := r171Positive_ne_zero _ hr
    cases weak
    · change r * (r + -(q+q)) = 𝟘 ↔ _
      constructor
      · intro h
        exact ⟨rfl,(diff_zero _ _).mp (TreeR.mul_left_cancel_of_ne hrn (h.trans (mul_zero _).symm))⟩
      · intro h
        rw [(diff_zero _ _).mpr h.2,mul_zero]
    · have hpos (x y : K) (hx : 𝟘 < x) (hy : 𝟘 < y) : 𝟘 < x+y := by
        have h := TreeR.add_lt_add_right y hx
        rw [zero_add] at h
        exact TreeR.lt_trans hy h
      have hh := TreeR.mul_ne_zero' hrn (r171Positive_ne_zero _ (hpos _ _ hr
          (hpos _ _ zero_lt_one zero_lt_one)))
      constructor
      · intro h
        change -(r*(r+(𝟙+𝟙))) = 𝟘 at h
        exact False.elim (hh (by rw [← neg_neg (r*_),h,neg_zero]))
      · intro h
        cases h.1

theorem power_equal_iff (ht : (𝟙+r)*t=𝟙) (q : K) (m k : TreeN) :
    E q false m k = E q true m k ↔ weak = false ∧ r = q+q := by
    rw [← diff_zero,power_difference p c b t weak ht,← factor_zero]
    constructor
    · intro h
      rw [mul_comm] at h
      exact TreeR.mul_left_cancel_of_ne (pulse_gap p c b t weak ht false m) (h.trans (mul_zero _).symm)
    · intro h
      rw [h,zero_mul]

theorem power_separates (ht : (𝟙+r)*t=𝟙) (m k : TreeN) :
    E 𝟘 false m k ≠ E 𝟘 true m k := by
    intro he
    have hh := ((power_equal_iff p c b t weak ht 𝟘 m k).mp he).2
    rw [add_zero] at hh
    exact r171Positive_ne_zero _ (PaperFNativeSampling.native_outlet_survival_interval b).1 hh

def ownResponse (w : Bool) (ρ : K) (z : C) :=
    let u := z.1
    let v := (advance w ρ z).1 + z.2
    r173RotationNorm z * (u*u + v*v) + -(RealAnalyzer.dot z (advance w ρ z) * (u*v + u*v))

theorem own_difference (w : Bool) (ρ : K) (z : C) :
    ownResponse w ρ z + -(ownResponse w ρ (reverse z)) =
       r173RotationNorm z * (factor w ρ ρ * gap z) := by
    let x := PE.var o
    let y := PE.var (s o)
    let u := PE.var (s (s o))
    let f (i j k l : PE) :=
        (i*i+j*j)*(i*i+(k+j)*(k+j)) + -((i*k+j*l)*(i*(k+j)+i*(k+j)))
    cases w
    · exact polyCheck_sound (lookup [z.1,z.2,ρ]) (show polyCheck
          (f x y (u*x) (u*y) + -(f y x (u*y) (u*x)))
          ((x*x+y*y) * ((u * (u + -(u+u))) * (x*x + -(y*y)))) = true
            from by decide +kernel)
    · exact polyCheck_sound (lookup [z.1,z.2,ρ]) (show polyCheck
          (f x y (u*y) (u*x) + -(f y x (u*x) (u*y)))
          ((x*x+y*y) * ((-(u * (u+(PE.one+PE.one)))) * (x*x + -(y*y)))) = true
            from by decide +kernel)

def selfPower (d : Bool) (m k : TreeN) :=
    RealAnalyzer.selfPower p c (𝟙,𝟘) (𝟘,𝟙) (W d m k) k

local notation "H" => selfPower p c b t weak

theorem self_measured (ht : (𝟙+r)*t=𝟙) (d : Bool) (m k : TreeN) :
    H d m k = ownResponse weak r (X d m) := by
    obtain ⟨hn,hp,hz⟩ := retained p c b t weak ht d m k
    simp only [selfPower,RealAnalyzer.selfPower,RealAnalyzer.trace,RealAnalyzer.tap,RealAnalyzer.dot,
        hn,hp,hz,pulse_step p c b t weak ht,one_mul,zero_mul,add_zero,zero_add,ownResponse]

theorem self_difference (ht : (𝟙+r)*t=𝟙) (m k : TreeN) :
    H false m k + -(H true m k) =
        r173RotationNorm (X false m) * (factor weak r r * gap (X false m)) := by
    rw [self_measured p c b t weak ht,self_measured p c b t weak ht,pulse_pair p c b t weak ht,
        own_difference]

theorem self_separates (ht : (𝟙+r)*t=𝟙) (m k : TreeN) :
    H false m k ≠ H true m k := by
    intro he
    have hh := (diff_zero _ _).mpr he
    rw [self_difference p c b t weak ht] at hh
    have hg := pulse_gap p c b t weak ht false m
    have hn : X false m ≠ (𝟘,𝟘) := by
      intro hx
      apply hg
      rw [hx]
      exact add_neg_cancel _
    have hf : factor weak r r ≠ 𝟘 := by
      intro h
      have hh' := ((factor_zero b weak r).mp h).2
      have hr : r ≠ 𝟘 := r171Positive_ne_zero _ (PaperFNativeSampling.native_outlet_survival_interval b).1
      exact hr (add_left_cancel (hh'.symm.trans (add_zero _).symm))
    exact TreeR.mul_ne_zero' (LoopCharacters.nonzero_norm _ hn) (TreeR.mul_ne_zero' hf hg) hh

def interior (d : Bool) (m n k : TreeN) :=
    I F (k+s (s (s n))) (Y (M d) d m)
local notation "G" => interior p c b t weak

theorem interior_retained (ht : (𝟙+r)*t=𝟙) (d : Bool) (m n k : TreeN) (hm : TreeN.PathLE m n) :
    O (G d m n k) k = X d (s (s n)) ∧ O (G d m n k) (s k) = X d (s n) ∧
    O (G d m n k) (s (s k)) = X d n := by
    have h₁ (i j : TreeN) (hj : TreeN.PathLE m j) : L (Y (M d) d m) (i+s j) i = X d j := by
      rw [BlindPrefix.shifted p c b t weak ht,residual_late p c b t weak ht (M d) d m (s j) o
          (by rw [TreeN.add_zero]; exact TreeN.lt_succ_of_le hj),BlindPrefix.sample,forward_ray]
      rfl
    have hm' := TreeN.le_trans hm (TreeN.le_succ n)
    change L (Y (M d) d m) (k+s (s (s n))) k = _ ∧
      L (Y (M d) d m) (k+s (s (s n))) (s k) = _ ∧
      L (Y (M d) d m) (k+s (s (s n))) (s (s k)) = _
    refine ⟨h₁ k _ (TreeN.le_trans hm' (TreeN.le_succ _)),?_⟩
    rw [TreeN.add_succ,← TreeN.succ_add]
    refine ⟨h₁ _ _ hm',?_⟩
    rw [TreeN.add_succ,← TreeN.succ_add]
    exact h₁ _ _ hm

def insideResponse (w : Bool) (ρ : K) (z : C) :=
    let y := advance w ρ z
    let x := advance w ρ y
    let u := y.1 + z.2
    let v := x.1 + y.2
    r173RotationNorm y * (u*u+v*v) + -(RealAnalyzer.dot y x * (u*v+u*v))

def insideFactor (w : Bool) (ρ : K) :=
    (ρ*ρ) * ((if w then (ρ+𝟙)*(ρ+𝟙) else 𝟙 + -(ρ*ρ)) * (ρ*ρ + -𝟙))

set_option maxHeartbeats 6500000 in
theorem inside_difference (w : Bool) (ρ : K) (z : C) :
    insideResponse w ρ z + -(insideResponse w ρ (reverse z)) =
       r173RotationNorm z * (insideFactor w ρ * gap z) := by
    let x := PE.var o
    let y := PE.var (s o)
    let u := PE.var (s (s o))
    let f (i j k l m : PE) :=
        let g := j+i
        let v := l+k
        (j*j+k*k)*(g*g+v*v) + -((j*l+k*m)*(g*v+g*v))
    let rhs (v : PE) := (x*x+y*y) * (((u*u) * (v * (u*u + -PE.one))) * (x*x + -(y*y)))
    cases w
    · exact polyCheck_sound (lookup [z.1,z.2,ρ]) (show polyCheck
          (f y (u*x) (u*y) (u*(u*x)) (u*(u*y)) + -(f x (u*y) (u*x) (u*(u*y)) (u*(u*x))))
          (rhs (PE.one + -(u*u))) = true from by decide +kernel)
    · exact polyCheck_sound (lookup [z.1,z.2,ρ]) (show polyCheck
          (f y (u*y) (u*x) (u*(u*x)) (u*(u*y)) + -(f x (u*x) (u*y) (u*(u*y)) (u*(u*x))))
          (rhs ((u+PE.one)*(u+PE.one))) = true from by decide +kernel)

def interiorPower (d : Bool) (m n k : TreeN) :=
    RealAnalyzer.selfPower p c (𝟙,𝟘) (𝟘,𝟙) (G d m n k) k
local notation "J" => interiorPower p c b t weak

theorem interior_measured (ht : (𝟙+r)*t=𝟙) (d : Bool) (m n k : TreeN) (hm : TreeN.PathLE m n) :
    J d m n k = insideResponse weak r (X d n) := by
    obtain ⟨hn,hp,hz⟩ := interior_retained p c b t weak ht d m n k hm
    simp only [interiorPower,RealAnalyzer.selfPower,RealAnalyzer.trace,RealAnalyzer.tap,RealAnalyzer.dot,
        hn,hp,hz,pulse_step p c b t weak ht,one_mul,zero_mul,add_zero,zero_add,insideResponse]

theorem inside_nonzero : insideFactor weak r ≠ 𝟘 := by
    obtain ⟨hr,hr'⟩ : 𝟘 < r ∧ r < 𝟙 := PaperFNativeSampling.native_outlet_survival_interval b
    have ht := TreeR.mul_lt_mul_of_pos_left hr hr'
    rw [mul_one] at ht
    have hh := TreeR.lt_trans ht hr'
    have h₁ : r*r ≠ 𝟙 := fun he => TreeR.lt_irrefl _ (he ▸ hh : (𝟙 : K) < 𝟙)
    have h₂ : r*r + -𝟙 ≠ 𝟘 := fun he => h₁ ((diff_zero _ _).mp he)
    have h₃ : 𝟙 + -(r*r) ≠ 𝟘 := fun he => h₁ ((diff_zero _ _).mp he).symm
    have h₄ := TreeR.add_lt_add_right 𝟙 hr
    rw [zero_add] at h₄
    have h₅ := r171Positive_ne_zero _ (TreeR.lt_trans zero_lt_one h₄)
    refine TreeR.mul_ne_zero' (r171Positive_ne_zero _ (TreeR.mul_pos hr hr)) (TreeR.mul_ne_zero' ?_ h₂)
    cases weak
    · exact h₃
    · exact TreeR.mul_ne_zero' h₅ h₅

theorem interior_separates (ht : (𝟙+r)*t=𝟙) (m n k : TreeN) (hm : TreeN.PathLE m n) :
    J false m n k ≠ J true m n k := by
    intro he
    have hh := (diff_zero _ _).mpr he
    rw [interior_measured p c b t weak ht false m n k hm,interior_measured p c b t weak ht true m n k hm,
        pulse_pair p c b t weak ht,inside_difference] at hh
    have hg := pulse_gap p c b t weak ht false n
    have hn : X false n ≠ (𝟘,𝟘) := by
      intro hx
      apply hg
      rw [hx]
      exact add_neg_cancel _
    exact TreeR.mul_ne_zero' (LoopCharacters.nonzero_norm _ hn)
        (TreeR.mul_ne_zero' (inside_nonzero b weak) hg) hh

end CNNA.PreparedAnalyzer
