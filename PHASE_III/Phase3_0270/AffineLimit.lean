import Phase3_0270.ArmSignal
import Phase3_0270.ContactDynamics

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open CNNA.PaperELimit LocalStar.Rootless.PortBridge LocalStar.Rootless.RegisterExistingComplex
open CNNA.PaperEPrototype CNNA.IntrinsicCounter
namespace CNNA.PaperEContact.Affine

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "C" => r173RotationCoord
local notation "M" => r173RotationMul
local notation "H" => c109Half
local notation "O" => ffFoilAdjacentCoord o
local notation "num" => (TreeR.natR : TreeN → F)
local notation "three" => (s TreeN.two)
local notation "four" => (s three)
local notation "five" => (s four)
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "P" => omegaHaarCompletion_pair
local notation "R" => (ofQ threeQuarterQ + ofQ threeQuarterQ)


private theorem rotor (c d x y : F) :
    let a := c*x + -(d*y)
    let b := d*x + c*y
    (c*a + -(d*b) + ((-(c+c))*a + (c*c+d*d)*x) = 𝟘) ∧
    (d*a + c*b + ((-(c+c))*b + (c*c+d*d)*y) = 𝟘) := by
  let v := PE.var o
  let w := PE.var u
  let t := PE.var TreeN.two
  let r := PE.var three
  let a := v*t + -(w*r)
  let b := w*t + v*r
  exact ⟨polyCheck_sound (lookup [c,d,x,y]) (show polyCheck
    (v*a + -(w*b) + ((-(v+v))*a + (v*v+w*w)*t)) PE.zero = true from by decide +kernel),
    polyCheck_sound (lookup [c,d,x,y]) (show polyCheck
    (w*a + v*b + ((-(v+v))*b + (v*v+w*w)*r)) PE.zero = true from by decide +kernel)⟩

private def recurrent (f : TreeN → F) : Prop :=
  ∀ k, f (s (s k)) + (R*f (s k) + f k) = 𝟘

private theorem axes (q : C) :
    recurrent (fun k => (turn q k).1) ∧ recurrent (fun k => (turn q k).2) := by
  have ht (k : TreeN) :
      (turn q (s (s k))).1 + (R*(turn q (s k)).1 + (turn q k).1) = 𝟘 ∧
      (turn q (s (s k))).2 + (R*(turn q (s k)).2 + (turn q k).2) = 𝟘 := by
    have hu : O.1*O.1 + O.2*O.2 = 𝟙 := c109_coord_unit o apparatus.out
    have hc : -(O.1+O.1) = R := by rw [binary_first,phaseC,ofQ_neg,neg_add,neg_neg]
    have hr := rotor O.1 O.2 (turn q k).1 (turn q k).2
    dsimp only at hr
    rw [hu,one_mul,one_mul,hc] at hr
    rw [turn_succ,turn_succ]
    exact hr
  exact ⟨fun k => (ht k).1,fun k => (ht k).2⟩

structure Linear (p : N) (f : V p → F) : Prop where
  add : ∀ x y, f (A p x y) = f x+f y
  scale : ∀ t x, f (S p t x) = t*f x

private theorem axial (p : N) (q : C) (f : V p → F) (hf : Linear p f) :
    recurrent (fun k => f (port p (turn q k).1 (turn q k).2)) := by
  intro k
  dsimp only [port,omegaHaarSpectralPlane]
  simp only [hf.add,hf.scale,left_distrib]
  have hx := (axes q).1 k
  have hy := (axes q).2 k
  rw [add_add_add_comm (R * _),add_add_add_comm,← mul_assoc,← mul_assoc,
    ← right_distrib,← right_distrib,← right_distrib,← right_distrib,hx,hy,zero_mul,zero_mul,add_zero]

private theorem join {f g : TreeN → F} (h : recurrent f) (j : ∀ k, g (s (s k)) = g k) (k : TreeN) :
    f (s (s (s (s k)))) + g (s (s (s (s k)))) + R*(f (s (s (s k)))+g (s (s (s k)))) =
    f k + g k + R*(f (s k)+g (s k)) := by
  have hi : f (s (s (s (s k)))) + R*f (s (s (s k))) = f k + R*f (s k) := by
    apply add_left_cancel (a := f (s (s k)))
    rw [add_comm (f (s (s k))),add_assoc,h (s (s k)),add_comm (f k),h k]
  rw [j,j,j,left_distrib,left_distrib,add_add_add_comm,add_add_add_comm (f k),hi]

theorem balance (p : N) (q : C) (f : V p → F) (hf : Linear p f) (k : TreeN) :
    f (journey p q (s (s (s (s k))))) + R*f (journey p q (s (s (s k)))) =
    f (journey p q k) + R*f (journey p q (s k)) := by
  have twice (n : TreeN) : SyncOmega.sign (s (s n)) * f (SyncOmega.marker p) =
      SyncOmega.sign n * f (SyncOmega.marker p) := by
    change - -SyncOmega.sign n * _ = _
    rw [neg_neg]
  have decomp (n : TreeN) : f (journey p q n) = f (port p (turn q n).1 (turn q n).2)
      + SyncOmega.sign n * f (SyncOmega.marker p) := by
    rw [journey,SyncOmega.split_run,SyncOmega.pure,free p q,hf.add,hf.scale]
  rw [decomp,decomp,decomp,decomp]
  exact join (g:=fun j => SyncOmega.sign j * f (SyncOmega.marker p)) (axial p q f hf) twice k


open CNNA.PaperECalibration.SeedBounds

local notation "w" => (SingleArm.weightAt false ideal)
local notation "v" => (SingleArm.valueAt false ideal)
local notation "d₃" => (shift three)
local notation "b₀" => (ofQ threeQuarterQ)
local notation "q₀" => (ofQ quarterQ)
local notation "S₀" => (ofQ r162SevenQ)

private theorem base : w o = H := by
  rw [SingleArm.weightAt,turn_zero]
  change H*(𝟙*𝟙)=H
  rw [one_mul,mul_one]

private theorem prefix_value (n : TreeN) : v n = shift n + v o := by
  rw [SingleArm.valueAt,SingleArm.valueAt,turn_zero,shift,increment,add_assoc,
    neg_add_cancel,add_zero]

private theorem quarter_seven : q₀*S₀ = 𝟙+b₀ := by
  rw [← ofQ_mul,← ofQ_one,← ofQ_add]
  exact congrArg ofQ (of_decide_eq_true (inst := decEqK _ _) (by decide +kernel))

private theorem weight (k : TreeN) :
    w (s k) = w k + -((𝟙+b₀)*v (s k)) := by
  rw [← SingleArm.weight_step,← mul_assoc,quarter_seven]

private theorem bound₅ (t a r h : F) :
    (𝟙+h+r + (h + -(t*r))) +
      ((h + -(t*r)) + -((𝟙+t)*(r+a+(h + -(t*r)) + -h))) =
    𝟙+(h+h)+(h + -((𝟙+t)*a)) + (-(t*r)+(t*(-(r + -(t*r))))) := by
  let T := PE.var o
  let M₀ := PE.var u
  let R₀ := PE.var TreeN.two
  let I₀ := PE.var three
  let D := I₀ + -(T*R₀)
  exact polyCheck_sound (lookup [t,a,r,h]) (show polyCheck
    ((PE.one+I₀+R₀ + D) + (D + -((PE.one+T)*(R₀+M₀+D + -I₀))))
    (PE.one+(I₀+I₀)+(I₀ + -((PE.one+T)*M₀)) + (-(T*R₀)+(T*(-(R₀ + -(T*R₀)))))) = true
    from by decide +kernel)

private theorem mass₅ : 𝟙+𝟙 ≤ acc false ideal five := by
  have hm : w three = H + -(b₀*d₃) := by
    rw [SingleArm.weightAt,w3,phaseC,ofQ_neg,neg_mul,halfR_agree]
  have hw : w u = H + -((𝟙+b₀)*v o) := by
    have hh := weight o
    rwa [show s o=u from rfl,base,prefix_value u,first,zero_add] at hh
  have hb : acc false ideal three = 𝟙+H+d₃ := by
    rw [acc₃,halfR_agree]
  change 𝟙+𝟙 ≤ acc false ideal three + w three + w four
  rw [hb,weight three,← SingleArm.value_step,ideal_unit,mul_one,hm,prefix_value three,
    bound₅,c109_half_double,← hw]
  have ht : 𝟘 ≤ b₀ := TreeR.le_of_lt (by rw [← ofQ_zero]; exact ofQ_lt_ofQ threeQuarter_pos)
  have hq : 𝟘 ≤ q₀ := TreeR.le_of_lt (by rw [← ofQ_zero]; exact ofQ_lt_ofQ quarter_pos)
  have hd : 𝟘 ≤ -d₃ := by
    have hh := TreeR.neg_le_neg (TreeR.le_of_lt third_lt)
    rw [neg_neg,halfR_agree] at hh
    exact TreeR.le_trans (TreeR.le_of_lt c109_half_pos) hh
  have hq' : -(d₃ + -(b₀*d₃)) = q₀*(-d₃) := by
    have he : q₀+b₀ = 𝟙 := by rw [← ofQ_add,quarter_complement,ofQ_one]
    rw [mul_neg]
    have hi := congrArg (fun x : F => x+ -(b₀*d₃))
      (show q₀*d₃ + b₀*d₃ = d₃ from by rw [← right_distrib,he,one_mul])
    rw [add_assoc,add_neg_cancel,add_zero] at hi
    rw [hi]
  rw [hq',← mul_neg]
  have hl := TreeR.add_le_add (r84C_mul_nonneg ht hd)
    (r84C_mul_nonneg ht (r84C_mul_nonneg hq hd))
  rw [zero_add] at hl
  have hh := TreeR.add_le_add (bounds false ideal u).1 hl
  rw [zero_add] at hh
  have hh' := TreeR.add_le_add_left ((𝟙:F)+𝟙) hh
  rwa [add_zero,← add_assoc ((𝟙:F)+𝟙)] at hh'


private theorem valid (n : TreeN) : Stable ideal false n := by
  refine ⟨identity _ _ _,?_⟩
  rw [credit,ideal_unit,mul_one,ideal_history]
  have hh := IntrinsicCounter.calibrated false n
  have he := congrArg (fun x : F => x + -num (pick false n)) hh.1
  rw [add_right_comm,add_neg_cancel,zero_add] at he
  rw [← he]
  exact hh.2

private theorem mass_pos : 𝟘 < capacity ideal := by
  rw [ideal_unit]
  exact TreeR.zero_lt_one

private theorem advanceOne (k : TreeN) :
    pick false (s k) = pick false k ∨ pick false (s k) = pick false k + u :=
  LocalGate.increments mass_pos rfl (bounds false ideal k) (valid k) (valid (s k))

private theorem zero_two : pick false TreeN.two = o := by
  rcases advanceOne TreeN.two with h|h
  · exact h.symm.trans before
  · rw [before,TreeN.add_one] at h
    exact nomatch h

private theorem pair_marks :
    pick false four = pick false three + u ∧ pick false five = pick false four + u := by
  have h := (identified false five).2 TreeN.two
  rw [← ideal_history,show TreeN.two = u+u from rfl,TreeR.natR_add,TreeR.natR_one] at h
  have h₅ : TreeN.PathLE (s u) (pick false five) := h mass₅
  have h₄ : pick false four = pick false three + u := by
    rcases advanceOne three with he|he
    · rcases advanceOne four with h'|h'
      · rw [h',he,before] at h₅
        cases h₅
      · rw [h',he,before,TreeN.zero_add] at h₅
        exact False.elim (TreeN.lt_irrefl u (TreeN.lt_of_succ_le h₅))
    exact he
  refine ⟨h₄,?_⟩
  rcases advanceOne four with he|he
  · rw [he,h₄,before,TreeN.zero_add] at h₅
    exact False.elim (TreeN.lt_irrefl u (TreeN.lt_of_succ_le h₅))
  exact he

theorem marks (p : N) : ¬fires p ideal false o ∧ ¬fires p ideal false u ∧
    fires p ideal false three ∧ fires p ideal false four := by
  refine ⟨initial_silence _ _ _ mass_pos (valid u),?_,
    (signal_iff p _ _ _ mass_pos (valid three) (valid four)).mpr pair_marks.1,
    (signal_iff p _ _ _ mass_pos (valid four) (valid five)).mpr pair_marks.2⟩
  rw [signal_iff p _ _ _ mass_pos (valid u) (valid TreeN.two)]
  intro h
  rw [show s u = TreeN.two from rfl,zero_two,TreeN.add_one] at h
  exact nomatch h


private theorem cost : 𝟘 < R := by
  have ht : 𝟘 < b₀ := by rw [← ofQ_zero]; exact ofQ_lt_ofQ threeQuarter_pos
  exact CNNA.Elastic.sum_pos ht ht

theorem obstruction (p : N) (f : V p → F) (hf : Linear p f)
    (test : F → Prop) (mono : ∀ {x y : F}, x ≤ y → test x → test y) :
    ¬∀ n, fires p ideal false n ↔ test (f (journey p ideal n)) := by
  intro h
  obtain ⟨h₀,h₁,h₃,h₄⟩ := marks p
  have hfa : f (journey p ideal o) ≤ f (journey p ideal four) :=
    TreeR.le_of_not_lt (fun hh => h₀ ((h o).mpr (mono (TreeR.le_of_lt hh) ((h four).mp h₄))))
  have hfb : f (journey p ideal three) ≤ f (journey p ideal u) := by
    apply TreeR.le_of_not_lt
    intro hh
    have hu := TreeR.add_lt_add_right (f (journey p ideal o)) (TreeR.mul_lt_mul_of_pos_left cost hh)
    rw [add_comm _ (f (journey p ideal o)),add_comm _ (f (journey p ideal o))] at hu
    have hw := TreeR.lt_of_lt_of_le hu
      (TreeR.add_le_add_right (R*f (journey p ideal three)) hfa)
    exact TreeR.not_lt_of_le (show _ ≤ _ from by
      change f (journey p ideal four)+R*f (journey p ideal three) ≤
        f (journey p ideal o)+R*f (journey p ideal u)
      have he := balance p ideal f hf o
      change f (journey p ideal four)+R*f (journey p ideal three) =
        f (journey p ideal o)+R*f (journey p ideal u) at he
      rw [he]
      exact TreeR.le_refl _) hw
  exact h₁ ((h u).mpr (mono hfb ((h three).mp h₃)))

theorem no_threshold (p : N) (v₀ : V p) (price : F) :
    ¬∀ n, fires p ideal false n ↔ price ≤ P p v₀ (journey p ideal n) :=
  obstruction p (P p v₀) ⟨omegaHaarCompletion_pair_add_right p v₀,
    fun t x => omegaHaarCompletion_pair_scale_right p v₀ x t⟩
    (fun x => price ≤ x) (fun h g => TreeR.le_trans g h)

end CNNA.PaperEContact.Affine
