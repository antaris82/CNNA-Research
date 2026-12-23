import ContactTreeN
import Elastic

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent CNNA.SixArm CNNA.OmegaCellTreeN CNNA.Elastic
open CNNA.ContactTreeN (rtag ltag next next2 next_ne_next2)
namespace CNNA.OmegaLiftTreeN

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "M" => r173RotationMul
local notation "D" => r173RotationNorm
local notation "I" => r173RotationInv
local notation "G" => r173RotationUnit
local notation "B" => omegaHaarCompletion_pair
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "N" => OmegaNode TreeN.zero
local notation "S" => r179ComplexScale
local notation "rt" => r84C_sqrtR

def halfTurn : C := (-𝟙,𝟘)

theorem half_unit : G halfTurn := by
    change -(𝟙 : F)*(-𝟙)+𝟘*𝟘 = 𝟙
    rw [r67C_id7,one_mul,zero_mul,add_zero]

theorem half_read (z : C) : M halfTurn z = (-z.1,-z.2) := by
    unfold halfTurn r173RotationMul
    dsimp only
    rw [neg_mul,one_mul,zero_mul,neg_zero,add_zero,zero_mul,zero_add,neg_mul,one_mul]

variable (p : N) (c : Site) (center : TreeZ)
local notation "j₁" => next center
local notation "j₂" => next2 center

def sign (x : H p) := gate p c 𝟘 halfTurn j₂ x

theorem sign_one (x : H p) : cell p c (sign p c center x) j₁ = cell p c x j₁ :=
    gate_off p c 𝟘 halfTurn half_unit (next_ne_next2 center) x

theorem sign_two (x : H p) :
        cell p c (sign p c center x) j₂ = (-(cell p c x j₂).1,-(cell p c x j₂).2) :=
    (gate_same p c 𝟘 halfTurn j₂ x).trans (half_read _)

theorem sign_tags (x : H p) :
        rtag p c center (sign p c center x) = I (rtag p c center x) ∧
        ltag p c center (sign p c center x) = I (ltag p c center x) := by
    unfold rtag ltag
    rw [sign_one,sign_two]
    exact ⟨rfl,rfl⟩

def applyGate (z : C) (x : H p) : H p := ContactTreeN.mix p c center z (sign p c center x)

theorem apply_pair (z : C) (hz : G z) (x y : H p) :
        B p (applyGate p c center z x) (applyGate p c center z y) = B p x y :=
    (ContactTreeN.mix_pair p c center z hz _ _).trans (gate_pair p c 𝟘 halfTurn half_unit j₂ x y)

theorem apply_tags (z : C) (hz : G z) (x : H p) :
        rtag p c center (applyGate p c center z x) = mix z (rtag p c center x) ∧
        ltag p c center (applyGate p c center z x) = mix z (ltag p c center x) := by
    unfold applyGate
    rw [ContactTreeN.read_r p c center z hz,ContactTreeN.read_l p c center z hz,(sign_tags p c center x).1,(sign_tags p c center x).2]
    exact ⟨rfl,rfl⟩

theorem apply_off (z : C) (hz : G z) (x : H p) (j : TreeZ) (h₁ : j ≠ j₁) (h₂ : j ≠ j₂) :
        cell p c (applyGate p c center z x) j = cell p c x j :=
    (ContactTreeN.mix_off p c center z hz _ j h₁ h₂).trans (gate_off p c 𝟘 halfTurn half_unit h₂ x)

theorem apply_fixed (z : C) (x : H p) (h : ∀ i, cell p c x i = (𝟘,𝟘)) :
        applyGate p c center z x = x := by
    have hr (j : TreeZ) : B p x (right p c j) = 𝟘 := congrArg Prod.fst (h j)
    have hl (j : TreeZ) : B p x (left p c j) = 𝟘 := by
        have h' := congrArg Prod.snd (h j)
        change B p x (left p c (j+𝟘)) = 𝟘 at h'
        rwa [CSR.add_zero] at h'
    unfold applyGate ContactTreeN.mix ContactTreeN.rgate ContactTreeN.lgate sign gate
    rw [r174AmbientRotation_fixed_of_orthogonal p _ _ x halfTurn (hr _) (hl _),
        r174AmbientRotation_fixed_of_orthogonal p _ _ x z (hr _) (hr _),
        r174AmbientRotation_fixed_of_orthogonal p _ _ x z (hl _) (hl _)]

theorem apply_restore (z : C) (hz : G z) (x : H p) :
        cell p c (applyGate p c center z (applyGate p c center z x)) = cell p c x := by
    obtain ⟨ha,hb⟩ := apply_tags p c center z hz (applyGate p c center z x)
    rw [(apply_tags p c center z hz x).1,mix_involution z hz] at ha
    rw [(apply_tags p c center z hz x).2,mix_involution z hz] at hb
    funext j
    by_cases h₁ : j = j₁
    · subst j
      have h := congrArg Prod.fst ha
      have k := congrArg Prod.fst hb
      exact Prod.ext h k
    by_cases h₂ : j = j₂
    · subst j
      have h := congrArg Prod.snd ha
      have k := congrArg Prod.snd hb
      exact Prod.ext h k
    rw [apply_off p c center z hz _ j h₁ h₂,apply_off p c center z hz x j h₁ h₂]

theorem involution (z : C) (hz : G z) (x : H p) :
        applyGate p c center z (applyGate p c center z x) = x := by
    let y := applyGate p c center z (applyGate p c center z x)
    let e := omegaHaarCompletion_difference p y x
    have he := diff_null p c y x (apply_restore p c center z hz x)
    have hf : applyGate p c center z e = e := apply_fixed p c center z e he
    have hp : B p y e = B p x e := by
        have ha := apply_pair p c center z hz (applyGate p c center z x) e
        have hb := apply_pair p c center z hz x e
        rw [hf] at ha hb
        exact ha.trans hb
    have hn : B p e e = 𝟘 := by
        change B p (omegaHaarCompletion_difference p y x) e = 𝟘
        rw [omegaHaarCompletion_pair_difference_left,hp,add_neg_cancel]
    apply (omegaHaarCompletion_difference_zero_iff p y x).mp
    apply omegaHaarNamedEnergyCompletion_pinned_injective p
    exact ((omegaHaarCompletion_pair_self_zero p e).mp hn).trans
        (omegaHaarCompletion_zero_pinned p).symm

local notation "R" => rtag p c center
local notation "L" => ltag p c center

def source (x : H p) := directions (R x) (L x)
def first (x : H p) := charges (R x) (L x)
def second (x : H p) := other (R x) (L x)
def density (x : H p) := rt (D (R x) * D (L x))

structure State where
    x : H p
    factor : F
    pos : future (source p c center x)
    inv : density p c center x * factor = 𝟙

theorem admissible {x : H p} (h : future (source p c center x)) :
        ∃ s : State p c center, s.x = x := by
    have hp : 𝟘 < density p c center x := root_pos (TreeR.mul_pos h.1 h.2)
    obtain ⟨i,hi⟩ := TreeR.exists_inv_of_apart (Or.inr hp)
    exact ⟨⟨x,i,h,hi⟩,rfl⟩

theorem state_ext {v w : State p c center} (h : v.x = w.x) : v = w := by
    cases v with
    | mk x a hp ha =>
        cases w with
        | mk y b hq hb =>
            change x = y at h
            subst y
            have he := TreeR.inv_unique ha hb
            subst b
            rfl

def coeff (v : State p c center) := S v.factor (M (R v.x) (L v.x))

theorem coeff_spec (v : State p c center) : normalizes (R v.x) (L v.x) (coeff p c center v) := by
    change S (density p c center v.x) (S v.factor _) = _
    unfold r179ComplexScale
    dsimp only
    rw [← mul_assoc,← mul_assoc,v.inv,one_mul,one_mul]

theorem coeff_unit (v : State p c center) : G (coeff p c center v) :=
    scatter_unit v.pos (coeff_spec p c center v)

theorem apply_source (z : C) (hz : G z) (x : H p) :
        source p c center (applyGate p c center z x) = source p c center x := by
    unfold source directions
    rw [(apply_tags p c center z hz x).1,(apply_tags p c center z hz x).2,
        mix_norm z hz,mix_norm z hz]

theorem apply_density (z : C) (hz : G z) (x : H p) :
        density p c center (applyGate p c center z x) = density p c center x := by
    unfold density
    rw [(apply_tags p c center z hz x).1,(apply_tags p c center z hz x).2,
        mix_norm z hz,mix_norm z hz]

def step (v : State p c center) : State p c center :=
    ⟨applyGate p c center (coeff p c center v) v.x, v.factor,
        by rw [apply_source p c center _ (coeff_unit p c center v)]; exact v.pos,
        by rw [apply_density p c center _ (coeff_unit p c center v)]; exact v.inv⟩

theorem read (v : State p c center) :
        R (step p c center v).x = mix (coeff p c center v) (R v.x) ∧
        L (step p c center v).x = mix (coeff p c center v) (L v.x) :=
    apply_tags p c center _ (coeff_unit p c center v) v.x

theorem coeff_fixed (v : State p c center) : coeff p c center (step p c center v) = coeff p c center v := by
    apply scatter_unique (step p c center v).pos (coeff_spec p c center (step p c center v))
    rw [(read p c center v).1,(read p c center v).2]
    exact scatter_stable v.pos (coeff_spec p c center v)

theorem step_step (v : State p c center) : step p c center (step p c center v) = v := by
    apply state_ext
    change applyGate p c center (coeff p c center (step p c center v)) (step p c center v).x = v.x
    rw [coeff_fixed]
    exact involution p c center _ (coeff_unit p c center v) v.x

theorem step_energy (v : State p c center) :
        B p (step p c center v).x (step p c center v).x = B p v.x v.x :=
    apply_pair p c center _ (coeff_unit p c center v) v.x v.x

theorem step_local (v : State p c center) (j : TreeZ) (h₁ : j ≠ j₁) (h₂ : j ≠ j₂) :
        cell p c (step p c center v).x j = cell p c v.x j :=
    apply_off p c center _ (coeff_unit p c center v) v.x j h₁ h₂

theorem step_allowed (v : State p c center) :
        allowed (first p c center v.x) (second p c center v.x)
            (first p c center (step p c center v).x) (second p c center (step p c center v).x) := by
    unfold first second
    rw [(read p c center v).1,(read p c center v).2]
    exact scatter_allowed v.pos (coeff_spec p c center v)

theorem step_products (v : State p c center) :
        (R (step p c center v).x).1*(L (step p c center v).x).1 = (R v.x).1*(L v.x).1 ∧
        (R (step p c center v).x).2*(L (step p c center v).x).2 = (R v.x).2*(L v.x).2 := by
    rw [(read p c center v).1,(read p c center v).2]
    exact clock_products v.pos (coeff_spec p c center v)

theorem step_unique (v : State p c center) (h : approaching (first p c center v.x) (second p c center v.x))
        (a b : ResponseCone.NullPair) :
        (allowed (first p c center v.x) (second p c center v.x) a b ∧ noncrossing a b) ↔
        (a = first p c center (step p c center v).x ∧ b = second p c center (step p c center v).x) := by
    unfold first second
    rw [(read p c center v).1,(read p c center v).2]
    exact contact_output v.pos (coeff_spec p c center v) h a b

local notation "plus" => omegaHaarCompletion_add
local notation "subV" => omegaHaarCompletion_difference
local notation "h₀" => c109Half

def limitInput : H p := r169Frame p (left p c j₁) (left p c j₂) (rt h₀) (rt h₀)

def launch (u v : F) : H p := plus p (r169Frame p (right p c j₁) (right p c j₂) u v) (limitInput p c center)

def distSq (x y : H p) := B p (subV p x y) (subV p x y)

theorem launch_plane (u v : F) : subV p (launch p c center u v) (limitInput p c center) =
        r169Frame p (right p c j₁) (right p c j₂) u v := by
    apply omegaHaarCompletion_pair_ext
    intro x
    rw [omegaHaarCompletion_pair_difference_right,launch,omegaHaarCompletion_pair_add_right,
        add_assoc,add_neg_cancel,add_zero]

theorem launch_error (u v : F) : distSq p (launch p c center u v) (limitInput p c center) = u*u + v*v := by
    have hf := ContactTreeN.rframe p c center
    rw [distSq,launch_plane,r169Frame_pair p _ _ 𝟙 𝟙 hf.1 hf.2.1 hf.2.2]
    simp only [one_mul]

theorem launch_read (u v : F) : R (launch p c center u v) = (u,v) ∧
        L (launch p c center u v) = (rt h₀,rt h₀) := by
    obtain ⟨hu,hv⟩ := r174Frame_coord p _ _ (ContactTreeN.rframe p c center) u v
    obtain ⟨hw,hy⟩ := r174Frame_coord p _ _ (ContactTreeN.lframe p c center) (rt h₀) (rt h₀)
    have h₁ (i : TreeZ) : B p (limitInput p c center) (right p c i) = 𝟘 := by
        rw [limitInput,r169Frame_pair_left,lr,lr,mul_zero,zero_add]
    have h₂ (i : TreeZ) : B p (r169Frame p (right p c j₁) (right p c j₂) u v) (left p c i) = 𝟘 := by
        rw [r169Frame_pair_left,rl,rl,mul_zero,mul_zero,zero_add]
    unfold rtag ltag cell probe launch
    rw [CSR.add_zero,CSR.add_zero]
    simp only [omegaHaarCompletion_pair_add_left,hu,hv,h₁,h₂,add_zero,zero_add]
    unfold limitInput
    rw [hw,hy]
    exact ⟨True.intro,rfl⟩

theorem half_lt_one : h₀ < 𝟙 := by
    have h := TreeR.add_lt_add_right h₀ c109_half_pos
    rw [zero_add,c109_half_double] at h
    exact h

theorem launch_ray {t a b : F} (ht : 𝟘 < t) (hab : a+b = 𝟙)
        (hb : 𝟘 < b) (ha : h₀ < a) :
        ∃ v : State p c center, distSq p v.x (limitInput p c center) = t ∧
            future (first p c center v.x) ∧ future (second p c center v.x) ∧
            approaching (first p c center v.x) (second p c center v.x) ∧
            (first p c center (step p c center v).x).2 = a := by
    have hta := TreeR.mul_pos ht (TreeR.lt_trans c109_half_pos ha)
    have htb := TreeR.mul_pos ht hb
    let x := launch p c center (rt (t*a)) (rt (t*b))
    have hr : first p c center x = (t*a,h₀) ∧ second p c center x = (t*b,h₀) := by
        unfold first second charges other
        dsimp only [x]
        rw [(launch_read p c center _ _).1,(launch_read p c center _ _).2]
        dsimp only
        rw [r84C_sqrtR_square _ (TreeR.le_of_lt hta),
            r84C_sqrtR_square _ (TreeR.le_of_lt htb),
            r84C_sqrtR_square _ (TreeR.le_of_lt c109_half_pos)]
        exact ⟨rfl,rfl⟩
    have hs : total (first p c center x) (second p c center x) = (t,𝟙) := by
        rw [hr.1,hr.2,total]
        dsimp only
        rw [← left_distrib,hab,mul_one,c109_half_double]
    have hp : future (source p c center x) := by
        change future (total (first p c center x) (second p c center x))
        rw [hs]
        exact ⟨ht,TreeR.zero_lt_one⟩
    obtain ⟨v,hv⟩ := admissible p c center hp
    refine ⟨v,?_,?_,?_,?_,?_⟩
    · rw [hv,launch_error,r84C_sqrtR_square _ (TreeR.le_of_lt hta),
          r84C_sqrtR_square _ (TreeR.le_of_lt htb),← left_distrib,hab,mul_one]
    · rw [hv,hr.1]
      exact ⟨hta,c109_half_pos⟩
    · rw [hv,hr.2]
      exact ⟨htb,c109_half_pos⟩
    · rw [hv,approaching,hs,hr.1]
      change t*h₀ < 𝟙*(t*a)
      rw [one_mul]
      exact TreeR.mul_lt_mul_of_pos_left ht ha
    · obtain ⟨g,hg⟩ := fit_exists v.pos
      have hd : source p c center v.x = (t,𝟙) := hv ▸ hs
      have hf : g.v*t = 𝟙 := by
          rw [hd] at hg
          exact hg.2
      unfold first
      rw [(read p c center v).1,(read p c center v).2,(charges_after v.pos (coeff_spec p c center v) hg).1]
      change g.v*(first p c center v.x).1 = a
      rw [hv,hr.1]
      change g.v*(t*a) = a
      rw [← mul_assoc,hf,one_mul]

def quarterW : F := h₀*h₀
def eighthW : F := h₀*quarterW
def lower : F := h₀+quarterW
def upper : F := lower+eighthW

theorem quarter_pos : 𝟘 < quarterW := TreeR.mul_pos c109_half_pos c109_half_pos
theorem eighth_pos : 𝟘 < eighthW := TreeR.mul_pos c109_half_pos quarter_pos

theorem lower_sum : lower + quarterW = 𝟙 := by
    rw [lower,add_assoc,quarterW,← left_distrib,c109_half_double,mul_one,c109_half_double]

theorem upper_sum : upper + eighthW = 𝟙 := by
    rw [upper,add_assoc,eighthW,← right_distrib,c109_half_double,one_mul,lower_sum]

theorem lower_lt : h₀ < lower := by
    have h := TreeR.add_lt_add_right h₀ quarter_pos
    rw [zero_add,add_comm quarterW] at h
    exact h

theorem upper_lt : lower < upper := by
    have h := TreeR.add_lt_add_right lower eighth_pos
    rw [zero_add,add_comm eighthW] at h
    exact h

def incoming (v : State p c center) := future (first p c center v.x) ∧ future (second p c center v.x) ∧
    approaching (first p c center v.x) (second p c center v.x)

def outRead (v : State p c center) : F := (first p c center (step p c center v).x).2

theorem edge_split (d : F) (hd : 𝟘 < d) :
        ∃ v w : State p c center, incoming p c center v ∧ incoming p c center w ∧
            distSq p v.x (limitInput p c center) < d ∧ distSq p w.x (limitInput p c center) < d ∧
            outRead p c center v = lower ∧ outRead p c center w = upper := by
    have ht := TreeR.mul_pos hd c109_half_pos
    have h := TreeR.mul_lt_mul_of_pos_left hd half_lt_one
    rw [mul_one] at h
    obtain ⟨v,hv,hv₁,hv₂,hv₃,hv₄⟩ := launch_ray p c center ht lower_sum quarter_pos lower_lt
    obtain ⟨w,hw,hw₁,hw₂,hw₃,hw₄⟩ :=
        launch_ray p c center ht upper_sum eighth_pos (TreeR.lt_trans lower_lt upper_lt)
    exact ⟨v,w,⟨hv₁,hv₂,hv₃⟩,⟨hw₁,hw₂,hw₃⟩,by rw [hv]; exact h,by rw [hw]; exact h,hv₄,hw₄⟩

def stableAtEdge : Prop :=
    ∀ ε : F, 𝟘 < ε → ∃ d : F, 𝟘 < d ∧
        ∀ v w : State p c center, incoming p c center v → incoming p c center w →
            distSq p v.x (limitInput p c center) < d → distSq p w.x (limitInput p c center) < d →
            outRead p c center w < outRead p c center v + ε

theorem edge_obstruction : ¬ stableAtEdge p c center := by
    intro hs
    obtain ⟨d,hd,h⟩ := hs eighthW eighth_pos
    obtain ⟨v,w,hv,hw,ht,hu,h₁,h₂⟩ := edge_split p c center d hd
    have z := h v w hv hw ht hu
    rw [h₁,h₂,upper] at z
    exact TreeR.lt_irrefl _ z

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ

theorem sq_le (x a : H p) (h : B p a a = 𝟙) : B p x a * B p x a ≤ B p x x := by
    let d := subV p x (omegaHaarCompletion_scale p (B p x a) a)
    have hd := omegaHaarCompletion_pair_nonneg p d
    unfold d at hd
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_left,
        omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_left,h,mul_one,
        add_neg_cancel,mul_zero,neg_zero,add_zero,omegaHaarCompletion_pair_comm p a x] at hd
    have hu := TreeR.add_le_add_right (B p x a * B p x a) hd
    rw [zero_add,LocalStar.sub_add_cancel'] at hu
    exact hu

theorem sq_probe (x y : H p) :
        ((L x).1+ -(L y).1)*((L x).1+ -(L y).1) ≤ distSq p x y := by
    have h := sq_le p (subV p x y) _ (left_self p c j₁)
    rw [omegaHaarCompletion_pair_difference_left] at h
    unfold ltag cell probe
    rw [CSR.add_zero]
    exact h

theorem square_sub (x y : F) :
        (x+ -y)*(x+ -y) ≤ (x*x+y*y)+(x*x+y*y) := by
    have h := TreeR.add_le_add_right ((x+ -y)*(x+ -y)) (c109_mul_self_nonneg (x+y))
    rw [zero_add] at h
    let X := PE.var o
    let Y := PE.var (s o)
    have hh : (x+y)*(x+y)+(x+ -y)*(x+ -y) = (x*x+y*y)+(x*x+y*y) :=
        polyCheck_sound (lookup [x,y]) (show polyCheck
        ((X+Y)*(X+Y)+(X+ -Y)*(X+ -Y)) ((X*X+Y*Y)+(X*X+Y*Y)) = true from by decide +kernel)
    rw [hh] at h
    exact h

theorem upper_sq (x y : F) :
        (x+y)*(x+y) ≤ (x*x+y*y)+(x*x+y*y) := by
    have h := square_sub x (-y)
    rw [neg_neg,r67C_id7] at h
    exact h

theorem close_diff {x y a d : F}
        (hx : (x+ -a)*(x+ -a) < d) (hy : (y+ -a)*(y+ -a) < d) :
        (x+ -y)*(x+ -y) < (d+d)+(d+d) := by
    have join {i j k : F} (hi : i < k) (hj : j < k) : i+j < k+k := by
        have h₁ := TreeR.add_lt_add_right j hi
        have h₂ := TreeR.add_lt_add_right k hj
        rw [add_comm j k] at h₂
        exact TreeR.lt_trans h₁ h₂
    have h := square_sub (x+ -a) (y+ -a)
    rw [CRing.add_sub_add_right] at h
    exact TreeR.lt_of_le_of_lt h (join (join hx hy) (join hx hy))

def weight : F := (upper+lower)+(upper+lower)

theorem weight_pos : 𝟘 < weight := by
    have hl := TreeR.lt_trans c109_half_pos lower_lt
    have hu := TreeR.lt_trans hl upper_lt
    exact sum_pos (sum_pos hu hl) (sum_pos hu hl)

theorem read_gap {x y : F} (hx : x*x = upper) (hy : y*y = lower) :
        eighthW*eighthW ≤ weight*((x+ -y)*(x+ -y)) := by
    have h := upper_sq x y
    rw [hx,hy] at h
    have h₁ := TreeR.mul_le_mul_of_nonneg_left (c109_mul_self_nonneg (x+ -y)) h
    rw [mul_mul_mul_comm] at h₁
    have he : (x+ -y)*(x+y) = eighthW := by
        rw [right_distrib,left_distrib,left_distrib,neg_mul,neg_mul,mul_comm y x,
            add_assoc,← add_assoc (x*y),add_neg_cancel,zero_add,hx,hy,upper,add_comm lower,
            add_assoc,add_neg_cancel,add_zero]
    rw [he,mul_comm ((x+ -y)*(x+ -y))] at h₁
    exact h₁

theorem radius : ∃ ε : F, 𝟘 < ε ∧ weight*((ε+ε)+(ε+ε)) = eighthW*eighthW := by
    obtain ⟨i,hi⟩ := TreeR.exists_inv_of_apart (Or.inr weight_pos)
    have hp : 𝟘 < i := c109_pos_of_mul_pos weight_pos (by rw [mul_comm,hi]; exact TreeR.zero_lt_one)
    let e := i*(eighthW*eighthW)
    have he := TreeR.mul_pos hp (TreeR.mul_pos eighth_pos eighth_pos)
    refine ⟨h₀*(h₀*e),TreeR.mul_pos c109_half_pos (TreeR.mul_pos c109_half_pos he),?_⟩
    rw [← right_distrib h₀ h₀,c109_half_double,one_mul,← right_distrib h₀ h₀,
        c109_half_double,one_mul]
    unfold e
    rw [← mul_assoc,hi,one_mul]

def atEdge (f : H p → H p) : Prop :=
    ∀ ε : F, 𝟘 < ε → ∃ d : F, 𝟘 < d ∧
        ∀ v : State p c center, incoming p c center v → distSq p v.x (limitInput p c center) < d →
            distSq p (f v.x) (f (limitInput p c center)) < ε

def hard (f : H p → H p) : Prop :=
    ∀ v : State p c center, incoming p c center v →
        allowed (first p c center v.x) (second p c center v.x)
            (first p c center (f v.x)) (second p c center (f v.x)) ∧
        noncrossing (first p c center (f v.x)) (second p c center (f v.x))

theorem hard_read {f : H p → H p} (hh : hard p c center f)
        {v : State p c center} (hv : incoming p c center v) :
        (L (f v.x)).1 * (L (f v.x)).1 = outRead p c center v :=
    congrArg Prod.snd ((step_unique p c center v hv.2.2 _ _).mp (hh v hv)).1

theorem no_continuous_hard {f : H p → H p} (hh : hard p c center f) : ¬ atEdge p c center f := by
    intro hc
    obtain ⟨ε,hε,hρ⟩ := radius
    obtain ⟨d,hd,h⟩ := hc ε hε
    obtain ⟨v,w,hv,hw,ht,hu,h₁,h₂⟩ := edge_split p c center d hd
    have hw' := TreeR.lt_of_le_of_lt (sq_probe p c center _ _) (h w hw hu)
    have hv' := TreeR.lt_of_le_of_lt (sq_probe p c center _ _) (h v hv ht)
    have h₃ := TreeR.mul_lt_mul_of_pos_left weight_pos (close_diff hw' hv')
    rw [hρ] at h₃
    exact TreeR.not_lt_of_le (read_gap ((hard_read p c center hh hw).trans h₂)
        ((hard_read p c center hh hv).trans h₁)) h₃

theorem no_isometric_hard {f : H p → H p} (hh : hard p c center f) :
        ¬ (∀ x y, B p (f x) (f y) = B p x y) := by
    intro hi
    apply no_continuous_hard p c center hh
    intro ε hε
    refine ⟨ε,hε,?_⟩
    intro v _ h
    unfold distSq at h ⊢
    simp only [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
        hi] at h ⊢
    exact h

def target (x : H p) : C := tag (R x) (L x)
def donor (x : H p) : C := mate (R x) (L x)

theorem target_read (x : H p) : target p c center x = cell p c x j₁ := rfl
theorem donor_read (x : H p) : donor p c center x = cell p c x j₂ := rfl

theorem from_rest (v : State p c center)
        (hr : (R v.x).1 = (L v.x).1) (ha : 𝟘 < (R v.x).1*(R v.x).1)
        (hu : D (L v.x) < D (R v.x)) :
        𝟘 < ModeClock.current (cell p c (step p c center v).x j₁) ∧
        D (cell p c v.x j₁) < D (cell p c (step p c center v).x j₁) ∧
        (D (cell p c (step p c center v).x j₁) + -(D (cell p c v.x j₁))) =
            (D (cell p c v.x j₂) + -(D (cell p c (step p c center v).x j₂))) ∧
        ModeClock.compareRate (cell p c (step p c center v).x j₁) = D (cell p c v.x j₁) ∧
        ∃ t : F, D (cell p c (step p c center v).x j₁)*t =
            ModeClock.compareRate (cell p c (step p c center v).x j₁) ∧ 𝟘 < t ∧ t < 𝟙 := by
    rw [← target_read,← target_read,← donor_read,← donor_read]
    unfold target donor
    rw [(read p c center v).1,(read p c center v).2]
    exact rest_scattering v.pos (coeff_spec p c center v) hr ha hu

theorem measured_clock (v : State p c center)
        (hr : (R v.x).1 = (L v.x).1) (ha : 𝟘 < (R v.x).1*(R v.x).1)
        (hu : D (L v.x) < D (R v.x)) :
        ∃ u t : F, D (cell p c (step p c center v).x j₁)*u =
                       ModeClock.current (cell p c (step p c center v).x j₁) ∧
            D (cell p c (step p c center v).x j₁)*t =
                JointStep.plus (cell p c (step p c center v).x j₁) +
                -JointStep.minus (cell p c (step p c center v).x j₁) ∧
            𝟘 < u ∧ 𝟘 < t ∧ t < 𝟙 ∧ u*u+t*t = 𝟙 ∧
            (D (cell p c v.x j₂) + -(D (cell p c (step p c center v).x j₂)))*t =
                D (cell p c v.x j₁)*(𝟙+ -t) := by
    rw [← target_read,← target_read,← donor_read,← donor_read]
    unfold target donor
    rw [(read p c center v).1,(read p c center v).2]
    exact inertial_clock v.pos (coeff_spec p c center v) hr ha hu

end CNNA.OmegaLiftTreeN
