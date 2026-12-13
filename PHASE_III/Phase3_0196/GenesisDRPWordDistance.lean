import Phase3_0196.GenesisDRPWordBank

open CSR CRing TField TreeR LocalStar.PolyId
namespace LocalStar.Rootless

set_option maxHeartbeats 1500000

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "P" => omegaHaarCompletion_reminimize
local notation "C" => ffFoilRaceCell

private def k0 : PE := PE.var TreeN.zero
private def k1 : PE := PE.var (TreeN.succ TreeN.zero)
private def k2 : PE := PE.var (TreeN.succ (TreeN.succ TreeN.zero))
private def k3 : PE := PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))
private def k4 : PE := PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))
private def k5 : PE := PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))
private def k6 : PE := PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))

private theorem stagePairCert : polyCheck
    ((k0*k4)*(k2*k5)+((k1*k4)*(k3*k5)+(k0*k2+k1*k3)*k6))
    ((k0*k2+k1*k3)*(k4*k5+k6)) = true := by decide +kernel

theorem ff_wd_stage_pair (src : Bool) (a b c d : F) (xs ys : List FFWordPacket) :
    ffWBDot ((ffWordStage src a b xs).map FFWordPacket.amp)
            ((ffWordStage src c d ys).map FFWordPacket.amp) =
      (a*c+b*d)*ffWBDot (xs.map FFWordPacket.amp) (ys.map FFWordPacket.amp) := by
    induction xs generalizing ys with
    | nil => change 𝟘 = _ * 𝟘; rw [mul_zero]
    | cons x xs ih =>
      cases ys with
      | nil =>
        cases src <;> cases x <;> (change 𝟘 = _ * 𝟘; rw [mul_zero])
      | cons y ys =>
        rcases x with ⟨i,j,z⟩
        rcases y with ⟨k,l,w⟩
        cases src <;>
          change (a*z)*(c*w)+((b*z)*(d*w)+
            ffWBDot ((ffWordStage _ a b xs).map FFWordPacket.amp)
                    ((ffWordStage _ c d ys).map FFWordPacket.amp)) =
              (a*c+b*d)*(z*w+ffWBDot (xs.map FFWordPacket.amp) (ys.map FFWordPacket.amp)) <;>
          rw [ih] <;> exact polyCheck_sound
            (ρ := lookup [a,b,c,d,z,w,ffWBDot (xs.map FFWordPacket.amp) (ys.map FFWordPacket.amp)]) stagePairCert

def ffWordPairGain (u v : F) : List Bool → F
    | [] => 𝟙
    | true :: ts => u * ffWordPairGain u v ts
    | false :: ts => v * ffWordPairGain u v ts

theorem ff_wd_layers_pair (a b c d e f g h : F) (ts : List Bool) (xs ys : List FFWordPacket) :
    ffWBDot ((ffWordLayers a b c d ts xs).map FFWordPacket.amp)
      ((ffWordLayers e f g h ts ys).map FFWordPacket.amp) =
      ffWordPairGain (a*e+b*f) (c*g+d*h) ts *
        ffWBDot (xs.map FFWordPacket.amp) (ys.map FFWordPacket.amp) := by
    induction ts generalizing xs ys with
    | nil => change _ = 𝟙 * _; rw [one_mul]; rfl
    | cons t ts ih =>
      cases t
      · change ffWBDot ((ffWordLayers a b c d ts (ffWordStage false c d xs)).map FFWordPacket.amp)
          ((ffWordLayers e f g h ts (ffWordStage false g h ys)).map FFWordPacket.amp) =
          ((c*g+d*h)*ffWordPairGain (a*e+b*f) (c*g+d*h) ts) *
              ffWBDot (xs.map FFWordPacket.amp) (ys.map FFWordPacket.amp)
        rw [ih,ff_wd_stage_pair false c d g h,mul_left_comm,mul_assoc]
      · change ffWBDot ((ffWordLayers a b c d ts (ffWordStage true a b xs)).map FFWordPacket.amp)
          ((ffWordLayers e f g h ts (ffWordStage true e f ys)).map FFWordPacket.amp) =
          ((a*e+b*f)*ffWordPairGain (a*e+b*f) (c*g+d*h) ts) *
              ffWBDot (xs.map FFWordPacket.amp) (ys.map FFWordPacket.amp)
        rw [ih,ff_wd_stage_pair true a b e f,mul_left_comm,mul_assoc]

def ffWordNativeProduct (p v : N) (n : TreeN) (d : Child (r248Arity n))
    (a b c e : F) (ts : List Bool) : H p :=
    ffWordBank p v n d o ((ffWordLayers a b c e ts [⟨o,o,𝟙⟩]).map FFWordPacket.amp)

theorem ff_wd_native_pair (p v : N) (n : TreeN) (z : Child (r248Arity n))
    (a b c d e f g h : F) (ts : List Bool) :
    B p (ffWordNativeProduct p v n z a b c d ts) (ffWordNativeProduct p v n z e f g h ts) =
      ffWordPairGain (a*e+b*f) (c*g+d*h) ts := by
    unfold ffWordNativeProduct
    rw [ff_wb_pair,ff_wd_layers_pair]
    change _ * ((𝟙 : F)*𝟙+𝟘) = _
    rw [mul_one,add_zero,mul_one]

private theorem diffCert : polyCheck
    ((k0+ -k2)+ -(k2+ -k1))
    (k0+k1+ -(k2+k2)) = true := by decide +kernel

theorem ff_wd_difference_energy (p : N) (x y : H p) :
    E p (D p x y) = E p x+E p y+ -(B p x y+B p x y) := by
    rw [← omegaHaarCompletion_pair_self p (D p x y),omegaHaarCompletion_pair_difference_left,
      omegaHaarCompletion_pair_difference_right p x x y,omegaHaarCompletion_pair_difference_right p y x y,
      omegaHaarCompletion_pair_comm p y x,omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self]
    exact polyCheck_sound (ρ := lookup [E p x,E p y,B p x y]) diffCert

private theorem gainCert : polyCheck
    ((k0*k0)*PE.one+(k0*k0)*PE.one+ -(k0*(k0*k1)+k0*(k0*k1)))
    ((PE.one+PE.one)*((k0*k0)*(PE.one+ -k1))) = true := by decide +kernel

theorem ff_wd_unit_cut_gain (p : N) (q : OmegaHaarAnchorIndex) (x y u v : H p) (lam s t : F)
    (hx : E p x+E p y+ -(B p x y+B p x y) = (𝟙+ -s)+(𝟙+ -s))
    (hu : E p u = 𝟙) (hv : E p v = 𝟙) (hp : B p u v = t)
    (projX : P p q x = S p lam u) (projY : P p q y = S p lam v) :
    (lam*lam)*(𝟙+ -t) ≤ 𝟙+ -s := by
    have hh := omegaHaarCompletion_reminimize_nonexpansive p q x y
    rw [projX,projY,ff_wd_difference_energy,ff_wd_difference_energy,hx,
      omegaHaarCompletion_energy_scale,omegaHaarCompletion_energy_scale,hu,hv,
      omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,hp] at hh
    have hg := polyCheck_sound (ρ := lookup [lam,t]) gainCert
    change (lam*lam)*𝟙+(lam*lam)*𝟙+ -(lam*(lam*t)+lam*(lam*t)) =
      (𝟙+𝟙)*((lam*lam)*(𝟙+ -t)) at hg
    rw [hg, ← one_mul (𝟙+ -s), ← right_distrib] at hh
    have hpos : 𝟘 < ((𝟙 : F)+𝟙) := by
      have h := TreeR.add_lt_add_right (𝟙 : F) (TreeR.zero_lt_one (K := QStar))
      rw [zero_add] at h
      exact TreeR.lt_trans TreeR.zero_lt_one h
    apply TreeR.le_of_not_lt
    intro hcontra
    have hc := TreeR.mul_lt_mul_of_pos_left hpos hcontra
    apply TreeR.not_lt_of_le _ hc
    exact hh

def ffWordReadyInput (p v : N) (n : TreeN) (l r z : Child (r248Arity n))
    (a b c d : F) : H p :=
    A p (A p (C p v n l a b) (C p v n r c d)) (ffWordBank p v n z o [𝟙])

theorem ff_wd_ready_input_pair (p v : N) (n : TreeN) (l r z : Child (r248Arity n))
    (hlr : l ≠ r) (hlz : l ≠ z) (hrz : r ≠ z) (a b c d e f g h : F) :
    B p (ffWordReadyInput p v n l r z a b c d) (ffWordReadyInput p v n l r z e f g h) =
      ((a*e+b*f)+(c*g+d*h))+𝟙 := by
    let x := A p (C p v n l a b) (C p v n r c d)
    let y := A p (C p v n l e f) (C p v n r g h)
    let w := ffWordBank p v n z o [𝟙]
    have hz (a' b' c' d' : F) : B p (A p (C p v n l a' b') (C p v n r c' d')) w = 𝟘 := by
      unfold w
      rw [omegaHaarCompletion_pair_add_left,ff_wb_cell_pair_other_bank_zero p v n l z hlz,
        ff_wb_cell_pair_other_bank_zero p v n r z hrz,add_zero]
    have hx : B p x w = 𝟘 := hz a b c d
    have hy : B p w y = 𝟘 := (omegaHaarCompletion_pair_comm p w y).trans (hz e f g h)
    have hw : B p w w = 𝟙 := by
      unfold w
      rw [ff_wb_pair]
      change (𝟙 : F)*𝟙+𝟘 = 𝟙
      rw [mul_one,add_zero]
    change B p (A p x w) (A p y w) = _
    rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right p x y w,
      omegaHaarCompletion_pair_add_right p w y w,hx,hy,hw,add_zero,zero_add]
    unfold x y
    rw [ff_rp_cell_pair_split p v n l r hlr]

private theorem budgetCert : polyCheck
    ((PE.one+PE.one+PE.one)+(PE.one+PE.one+PE.one)+ -((k0+PE.one+PE.one)+(k0+PE.one+PE.one)))
    ((PE.one+ -k0)+(PE.one+ -k0)) = true := by decide +kernel

theorem ff_wd_ready_distance (p v : N) (n : TreeN) (l r z : Child (r248Arity n))
    (hlr : l ≠ r) (hlz : l ≠ z) (hrz : r ≠ z) (a b c d e f : F)
    (hu : a*a+b*b = 𝟙) (hv : e*e+f*f = 𝟙) (hw : c*c+d*d = 𝟙) :
    E p (D p (ffWordReadyInput p v n l r z a b c d) (ffWordReadyInput p v n l r z e f c d)) =
      (𝟙+ -(a*e+b*f))+(𝟙+ -(a*e+b*f)) := by
    have hx : E p (ffWordReadyInput p v n l r z a b c d) = (𝟙+𝟙)+𝟙 :=
      ff_wb_joint_energy p v n l r z hlr hlz hrz a b c d hu hw []
    have hy : E p (ffWordReadyInput p v n l r z e f c d) = (𝟙+𝟙)+𝟙 :=
      ff_wb_joint_energy p v n l r z hlr hlz hrz e f c d hv hw []
    rw [ff_wd_difference_energy,hx,hy,ff_wd_ready_input_pair p v n l r z hlr hlz hrz, hw]
    exact polyCheck_sound (ρ := lookup [a*e+b*f]) budgetCert

theorem ff_wd_native_word_attenuation (p v : N) (n : TreeN)
    (l r z : Child (r248Arity n)) (hlr : l ≠ r) (hlz : l ≠ z) (hrz : r ≠ z)
    (a b c d e f lam : F) (hu : a*a+b*b = 𝟙) (hv : e*e+f*f = 𝟙) (hw : c*c+d*d = 𝟙)
    (ts : List Bool) (U : H p → H p)
    (hU : ∀ x y, E p (D p (U x) (U y)) = E p (D p x y))
    (hread : let x := ffWordReadyInput p v n l r z a b c d
             let y := ffWordReadyInput p v n l r z e f c d
             P p (ffBufferRead v n z) (U x) = S p lam (ffWordNativeProduct p v n z a b c d ts) ∧
             P p (ffBufferRead v n z) (U y) = S p lam (ffWordNativeProduct p v n z e f c d ts)) :
    (lam*lam)*(𝟙+ -ffWordPairGain (a*e+b*f) 𝟙 ts) ≤ 𝟙+ -(a*e+b*f) := by
    let x := ffWordReadyInput p v n l r z a b c d
    let y := ffWordReadyInput p v n l r z e f c d
    let u := ffWordNativeProduct p v n z a b c d ts
    let w := ffWordNativeProduct p v n z e f c d ts
    have hd := ff_wd_ready_distance p v n l r z hlr hlz hrz a b c d e f hu hv hw
    have hx : E p (U x)+E p (U y)+ -(B p (U x) (U y)+B p (U x) (U y)) =
        (𝟙+ -(a*e+b*f))+(𝟙+ -(a*e+b*f)) := by
      rw [← ff_wd_difference_energy,hU]
      exact hd
    have hp : B p u w = ffWordPairGain (a*e+b*f) 𝟙 ts := by
      unfold u w
      rw [ff_wd_native_pair,hw]
    exact ff_wd_unit_cut_gain p (ffBufferRead v n z) (U x) (U y) u w lam (a*e+b*f) _
      hx (ff_wb_native_product_energy p v n z a b c d hu hw ts)
      (ff_wb_native_product_energy p v n z e f c d hv hw ts) hp hread.1 hread.2

def ffWordGapFactor (s : F) : List Bool → F
    | [] => 𝟘
    | true :: ts => 𝟙+s*ffWordGapFactor s ts
    | false :: ts => ffWordGapFactor s ts

private theorem factorCert : polyCheck
    ((PE.one+ -k0)+k0*((PE.one+ -k0)*k1))
    ((PE.one+ -k0)*(PE.one+k0*k1)) = true := by decide +kernel

theorem ff_wd_gain_factor (s : F) (ts : List Bool) :
    𝟙+ -ffWordPairGain s 𝟙 ts = (𝟙+ -s)*ffWordGapFactor s ts := by
    induction ts with
    | nil => change 𝟙+ -𝟙 = _ * 𝟘; rw [add_neg_cancel,mul_zero]
    | cons t ts ih =>
      cases t
      · change 𝟙+ -(𝟙*ffWordPairGain s 𝟙 ts) = _
        rw [one_mul]
        exact ih
      · change 𝟙+ -(s*ffWordPairGain s 𝟙 ts) = (𝟙+ -s)*(𝟙+s*ffWordGapFactor s ts)
        have eq : 𝟙+ -(s*ffWordPairGain s 𝟙 ts) =
            (𝟙+ -s)+s*(𝟙+ -ffWordPairGain s 𝟙 ts) := by
          rw [left_distrib,mul_one,mul_neg,add_assoc,← add_assoc (-s) s,neg_add_cancel,zero_add]
        rw [eq,ih]
        exact polyCheck_sound (ρ := lookup [s,ffWordGapFactor s ts]) factorCert

theorem ff_wd_attenuation_geometric (s lam : F) (ts : List Bool) (hs : s < 𝟙)
    (h : (lam*lam)*(𝟙+ -ffWordPairGain s 𝟙 ts) ≤ 𝟙+ -s) :
    (lam*lam)*ffWordGapFactor s ts ≤ 𝟙 := by
    have hp : 𝟘 < (𝟙+ -s) := by
      have hh := TreeR.add_lt_add_right (-s) hs
      rw [add_neg_cancel] at hh
      exact hh
    have he : (lam*lam)*((𝟙+ -s)*ffWordGapFactor s ts) =
        (𝟙+ -s)*((lam*lam)*ffWordGapFactor s ts) := mul_left_comm _ _ _
    rw [ff_wd_gain_factor,he] at h
    apply TreeR.le_of_not_lt
    intro ht
    have hb := TreeR.mul_lt_mul_of_pos_left hp ht
    rw [mul_one] at hb
    exact TreeR.not_lt_of_le h hb

theorem ff_wd_three_source_gain (s : F) :
    ffWordGapFactor s [true,true,true,false,false,false] = 𝟙+s+s*s := by
    change 𝟙+s*(𝟙+s*(𝟙+s*𝟘)) = _
    rw [mul_zero,add_zero,mul_one,left_distrib,mul_one,add_assoc]

theorem ff_wd_three_source_bound (s lam : F) (hs : s < 𝟙)
    (h : (lam*lam)*(𝟙+ -ffWordPairGain s 𝟙 [true,true,true,false,false,false]) ≤ 𝟙+ -s) :
    (lam*lam)*(𝟙+s+s*s) ≤ 𝟙 := by
    have hp := ff_wd_attenuation_geometric s lam [true,true,true,false,false,false] hs h
    rwa [ff_wd_three_source_gain] at hp

theorem ff_wd_three_source_not_unit (s : F) (hs : 𝟘 < s) (ht : s < 𝟙) :
    ¬ (𝟙+ -ffWordPairGain s 𝟙 [true,true,true,false,false,false]) ≤ 𝟙+ -s := by
    intro h
    have hp := ff_wd_three_source_bound s 𝟙 ht
      (by rw [one_mul,one_mul]; exact h)
    rw [one_mul,one_mul] at hp
    have h1 := TreeR.add_lt_add_right (𝟙 : F) hs
    rw [zero_add,add_comm s 𝟙] at h1
    have h2 := TreeR.add_lt_add_right (𝟙+s) (TreeR.mul_pos hs hs)
    rw [zero_add,add_comm (s*s)] at h2
    exact TreeR.not_lt_of_le hp (TreeR.lt_trans h1 h2)

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_wd_stage_pair
#print axioms LocalStar.Rootless.ff_wd_layers_pair
#print axioms LocalStar.Rootless.ff_wd_native_pair
#print axioms LocalStar.Rootless.ff_wd_difference_energy
#print axioms LocalStar.Rootless.ff_wd_unit_cut_gain

#print axioms LocalStar.Rootless.ff_wd_ready_input_pair
#print axioms LocalStar.Rootless.ff_wd_ready_distance
#print axioms LocalStar.Rootless.ff_wd_native_word_attenuation

#print axioms LocalStar.Rootless.ff_wd_gain_factor
#print axioms LocalStar.Rootless.ff_wd_attenuation_geometric
#print axioms LocalStar.Rootless.ff_wd_three_source_gain
#print axioms LocalStar.Rootless.ff_wd_three_source_bound
#print axioms LocalStar.Rootless.ff_wd_three_source_not_unit
