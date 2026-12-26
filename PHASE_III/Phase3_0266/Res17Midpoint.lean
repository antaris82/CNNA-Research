import Phase3_0264.LiveLedger

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent (mode)
open CNNA.SixArm (Site)
open CNNA.LoadedContact (pulse loaded)
open CNNA.ContactTreeN (turn turn_zero turn_one turn_unit denominator recip recip_spec)

namespace CNNA.Radiative.Midpoint

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "A" => omegaHaarCompletion_add
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "M" => r173RotationMul
set_option maxHeartbeats 130000
set_option maxRecDepth 4096

variable (p : N) (c : Site) (b : TreeN)
local notation "L" => mode p c.g.first c.l o
local notation "W" => ffLateralIn p c.g.second
local notation "O" => orbit p c b
local notation "P" => pulse p c

def reserve (r u : F) (d n : TreeN) (v : F) : F :=
    let x := B p L (O (P r u v d) (s (s d)+n))
    x*x

def transfer (r u t : F) : F :=
    let y := (M (turn (u*t)) (r,𝟘)).2
    y*y

private theorem cosine (x : F) :
    (turn (-x)).1 = (turn x).1 := by
    have hh := recip_spec (-x)
    rw [denominator,neg_mul_neg] at hh
    have he : recip (-x) = recip x := TreeR.inv_unique hh (recip_spec x)
    dsimp only [turn]
    rw [neg_mul_neg,he]

theorem balance (r u t : F) (d n : TreeN) :
    let read := reserve p c b r u d n
    read 𝟘 = r*r ∧ read (-t) = read t ∧ read t + transfer r u t = r*r := by
    dsimp only [reserve]
    rw [isolate,isolate,isolate]
    constructor
    · rw [mul_zero,turn_zero]
      change (𝟙*r + -(𝟘*𝟘))*(𝟙*r + -(𝟘*𝟘)) = _
      rw [one_mul,zero_mul,neg_zero,add_zero]
    constructor
    · rw [mul_neg]
      dsimp only [r173RotationMul]
      rw [cosine,mul_zero,mul_zero]
    · have he := r173Rotation_norm_mul (turn (u*t)) (r,𝟘)
      rw [show r173RotationNorm (turn (u*t)) = 𝟙 from turn_unit _,one_mul] at he
      change _ = r*r + 𝟘*𝟘 at he
      rw [zero_mul,add_zero] at he
      exact he

theorem full (r u t : F) (ht : u*t = 𝟙) : transfer r u t = r*r := by
    rw [transfer,ht,turn_one]
    change (𝟙*r+𝟘*𝟘)*(𝟙*r+𝟘*𝟘) = _
    rw [one_mul,zero_mul,add_zero]

theorem triplet (r u t : F) (d n : TreeN) (ht : u*t = 𝟙) :
    let read := reserve p c b r u d n
    read 𝟘 = r*r ∧ read t = 𝟘 ∧ read (-t) = 𝟘 := by
    obtain ⟨hz,he,hb⟩ := balance p c b r u t d n
    rw [full r u t ht] at hb
    have hx := CRing.add_right_cancel (hb.trans (zero_add _).symm)
    exact ⟨hz,hx,he.trans hx⟩

structure Form (X : Type) (join : X → X → X) where
    cross : X → X → F
    left : ∀ x y z, cross (join x y) z = cross x z + cross y z
    right : ∀ x y z, cross x (join y z) = cross x y + cross x z
    positive : ∀ x, 𝟘 ≤ cross x x

variable {X : Type} {join : X → X → X} (D : Form X join) (f : V p → X)

def quadratic (z : X) (x : V p) : F :=
    D.cross (join z (f x)) (join z (f x))

private theorem opposite (l : V p → F)
    (hl : ∀ x y, l (A p x y) = l x + l y)
    (v : V p) (t : F) :
    l (S p (-t) v) = -(l (S p t v)) := by
    have he := hl (Z p) (Z p)
    rw [omegaHaarCompletion_add_zero] at he
    have hz : l (Z p) = 𝟘 := CRing.add_left_cancel (he.symm.trans (add_zero _).symm)
    apply Eq.symm
    apply CRing.neg_eq_of_add_eq_zero
    rw [← hl,← omegaHaarCompletion_scale_add_scalar,add_neg_cancel,omegaHaarCompletion_scale_zero,hz]

private theorem sums (x y z w : F) :
    ((x+y)+(z+w)) + ((x+ -y)+(-z+w)) = (x+w)+(x+w) := by
    let i := PE.var o
    let j := PE.var (s o)
    let k := PE.var (s (s o))
    let l := PE.var (s (s (s o)))
    exact polyCheck_sound (lookup [x,y,z,w]) (show polyCheck
        (((i+j)+(k+l)) + ((i+ -j)+(-k+l))) ((i+l)+(i+l)) = true from by decide +kernel)

theorem parallelogram
    (hj : ∀ x y z, join (join x y) z = join x (join y z))
    (hf : ∀ x y, f (A p x y) = join (f x) (f y))
    (z : X) (x v : V p) (t : F) :
    let read := quadratic p D f z
    let h := f (S p t v)
    read (A p x (S p t v)) + read (A p x (S p (-t) v)) =
        (read x + D.cross h h) + (read x + D.cross h h) := by
    have hl (y : X) : D.cross (f (S p (-t) v)) y = -D.cross (f (S p t v)) y :=
        opposite p (fun u => D.cross (f u) y) (by
            intro u w
            rw [hf,D.left]) v t
    have hr (y : X) : D.cross y (f (S p (-t) v)) = -D.cross y (f (S p t v)) :=
        opposite p (fun u => D.cross y (f u)) (by
            intro u w
            rw [hf,D.right]) v t
    dsimp only [quadratic]
    rw [hf,hf,← hj,← hj]
    let m := join z (f x)
    have expand (y : X) :
        D.cross (join m y) (join m y) =
            (D.cross m m + D.cross m y) + (D.cross y m + D.cross y y) := by
        rw [D.left m y _,D.right m m y,D.right y m y]
    rw [expand,expand,hr,hl,hl,hr,neg_neg]
    exact sums _ _ _ _

theorem positive_midpoint
    (hj : ∀ x y z, join (join x y) z = join x (join y z))
    (hf : ∀ x y, f (A p x y) = join (f x) (f y))
    (z : X) (x v : V p) (t : F) :
    let read := quadratic p D f z
    read x + read x ≤ read (A p x (S p t v)) + read (A p x (S p (-t) v)) := by
    dsimp only
    rw [parallelogram p D f hj hf]
    have hh := TreeR.add_le_add_left (quadratic p D f z x) (D.positive (f (S p t v)))
    rw [add_zero] at hh
    exact TreeR.add_le_add hh hh

theorem direct (C : Form (V p) (A p)) (x v : V p) (t : F) :
    let read := fun y => C.cross y y
    read x + read x ≤ read (A p x (S p t v)) + read (A p x (S p (-t) v)) := by
    have hh := positive_midpoint p C id (omegaHaarCompletion_add_assoc p)
        (fun _ _ => rfl) (Z p) x v t
    simp only [quadratic,id,omegaHaarCompletion_zero_add] at hh
    exact hh

private theorem halves {x y : F} (h : x+x ≤ y+y) : x ≤ y := by
    apply TreeR.le_of_not_lt
    intro he
    have h₁ := TreeR.add_lt_add_right y he
    have h₂ := TreeR.add_lt_add_right x he
    rw [add_comm y x] at h₂
    exact TreeR.not_lt_of_le h (TreeR.lt_trans h₁ h₂)

private theorem cancel {x y z : F} (h : x+z ≤ y+z) : x ≤ y :=
    TreeR.le_of_not_lt (fun he => TreeR.not_lt_of_le h (TreeR.add_lt_add_right z he))

private theorem margin {w x y z e : F} (ha : x+y ≤ w+e) (hb : w+z ≤ x+e) :
    y+z ≤ e+e := by
    have hh := TreeR.add_le_add ha hb
    rw [add_add_add_comm x y w z,add_add_add_comm w e x e,add_comm w x,
        add_comm (x+w) (y+z),add_comm (x+w) (e+e)] at hh
    exact cancel hh

theorem robust
    (hj : ∀ x y z, join (join x y) z = join x (join y z))
    (hf : ∀ x y, f (A p x y) = join (f x) (f y))
    (z : X) (r u t e : F) (d n : TreeN)
    (hz : reserve p c b r u d n 𝟘 ≤ quadratic p D f z (P r u 𝟘 d)+e)
    (hp : quadratic p D f z (P r u t d) ≤ reserve p c b r u d n t+e)
    (hm : quadratic p D f z (P r u (-t) d) ≤ reserve p c b r u d n (-t)+e) :
    let h := f (S p t (W d))
    transfer r u t + D.cross h h ≤ e+e := by
    obtain ⟨h₀,he,hb⟩ := balance p c b r u t d n
    rw [h₀,← hb,LoadedContact.pulse_zero] at hz
    rw [he] at hm
    have hh := TreeR.add_le_add hp hm
    unfold pulse at hh
    rw [parallelogram p D f hj hf] at hh
    exact margin hz (halves hh)

theorem quarter_gap
    (hj : ∀ x y z, join (join x y) z = join x (join y z))
    (hf : ∀ x y, f (A p x y) = join (f x) (f y))
    (z : X) (r u t e : F) (d n : TreeN) (ht : u*t = 𝟙)
    (hz : reserve p c b r u d n 𝟘 ≤ quadratic p D f z (P r u 𝟘 d)+e)
    (hp : quadratic p D f z (P r u t d) ≤ reserve p c b r u d n t+e)
    (hm : quadratic p D f z (P r u (-t) d) ≤ reserve p c b r u d n (-t)+e) :
    r*r ≤ e+e := by
    have hh := robust p c b D f hj hf z r u t e d n hz hp hm
    rw [full r u t ht] at hh
    have he := TreeR.add_le_add_left (r*r) (D.positive (f (S p t (W d))))
    rw [add_zero] at he
    exact TreeR.le_trans he hh

theorem exclusion
    (hj : ∀ x y z, join (join x y) z = join x (join y z))
    (hf : ∀ x y, f (A p x y) = join (f x) (f y))
    (z : X) (r u t : F) (d n : TreeN) (ht : u*t = 𝟙) (hr : 𝟘 < r*r) :
    let fit := fun v => quadratic p D f z (P r u v d) = reserve p c b r u d n v
    ¬ (fit 𝟘 ∧ fit t ∧ fit (-t)) := by
    dsimp only
    rintro ⟨hz,hp,hm⟩
    have hh := quarter_gap p c b D f hj hf z r u t 𝟘 d n ht
        (by rw [hz,add_zero]; exact TreeR.le_refl _)
        (by rw [hp,add_zero]; exact TreeR.le_refl _)
        (by rw [hm,add_zero]; exact TreeR.le_refl _)
    rw [add_zero] at hh
    exact TreeR.not_lt_of_le hh hr

end CNNA.Radiative.Midpoint
