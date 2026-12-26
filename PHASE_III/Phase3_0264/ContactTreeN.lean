import Phase3_0264.OmegaCellTreeN
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeSampling CNNA.SixArm CNNA.OmegaCellTreeN
namespace CNNA.ContactTreeN
local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "M" => r173RotationMul
local notation "D" => r173RotationNorm
local notation "U" => r173RotationOne
local notation "I" => r173RotationInv
local notation "B" => omegaHaarCompletion_pair
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "N" => OmegaNode TreeN.zero
local notation "A" => r174AmbientRotation
local notation "G" => r173RotationUnit
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ

theorem q_sq (q : QStar) : 𝟘 ≤ q*q := by
    rcases TOField.le_total 𝟘 q with h|h
    · exact TOField.mul_nonneg h h
    · have h' := TOField.neg_le_neg h
      rw [neg_zero] at h'
      rw [← neg_mul_neg]
      exact TOField.mul_nonneg h' h'

def denominator (k : F) : F := 𝟙+k*k

def sep (f : CSeq QStar) : TreeR.RPosW (denominator (mkR f)) :=
    ⟨addSeq (constSeq 𝟙) (mulSeq f f),rfl,⟨o,o,by
        intro n _
        rw [eps_zero]
        exact TOField.le_add_of_nonneg_right (q_sq (f.seq n))⟩⟩

def recip : F → F :=
    Quot.lift (fun f => TreeR.rinvPos (denominator (mkR f)) (sep f)) (by
        intro f g h
        have h' : denominator (mkR f) = denominator (mkR g) := congrArg denominator (mkR_sound h)
        apply TreeR.inv_unique (TreeR.mul_rinvPos _ (sep f))
        rw [h']
        exact TreeR.mul_rinvPos _ (sep g))

theorem recip_spec (k : F) : denominator k * recip k = 𝟙 := by
    induction k using ind_mkR with
    | h f => exact TreeR.mul_rinvPos _ (sep f)

def turn (k : F) : C := ((𝟙+ -(k*k))*recip k,(k+k)*recip k)

theorem turn_unit (k : F) : G (turn k) := by
    let X := PE.var o
    let Y := PE.var (s o)
    let L := (PE.one+ -(X*X))*Y
    let R := (X+X)*Y
    let Z := (PE.one+X*X)*Y
    have hh : D (turn k) = denominator k * recip k * (denominator k * recip k) :=
        polyCheck_sound (lookup [k,recip k]) (show polyCheck (L*L+R*R) (Z*Z) = true from by decide +kernel)
    rw [recip_spec,one_mul] at hh
    exact hh

theorem turn_zero : turn 𝟘 = U := by
    have h := recip_spec 𝟘
    rw [denominator,zero_mul,add_zero,one_mul] at h
    unfold turn
    rw [zero_mul,neg_zero,add_zero,zero_add,zero_mul,one_mul,h]
    rfl

theorem turn_one : turn 𝟙 = quarter := by
    have h := recip_spec 𝟙
    rw [denominator,one_mul] at h
    unfold turn
    rw [one_mul,add_neg_cancel,zero_mul,h]
    rfl

def next (j : TreeZ) : TreeZ := j+𝟙
def next2 (j : TreeZ) : TreeZ := j+𝟙+𝟙

theorem next_ne_next2 (j : TreeZ) : next j ≠ next2 j := by
    intro h
    unfold next next2 at h
    have e : j+𝟙+𝟘 = j+𝟙+𝟙 := by rw [CSR.add_zero]; exact h
    exact TreeZ.zero_ne_one (CRing.add_left_cancel e)

theorem center_ne_next (j : TreeZ) : j ≠ next j := by
    intro h
    have e : j+𝟘 = j+𝟙 := by rw [CSR.add_zero]; exact h
    exact TreeZ.zero_ne_one (CRing.add_left_cancel e)

theorem two_ne_zero : (𝟙 : TreeZ)+𝟙 ≠ 𝟘 := by decide +kernel

theorem center_ne_next2 (j : TreeZ) : j ≠ next2 j := by
    intro h
    have e : j+𝟘 = j+(𝟙+𝟙) := by rw [CSR.add_zero,← CSR.add_assoc]; exact h
    exact two_ne_zero (CRing.add_left_cancel e).symm

variable (p : N) (c : Site) (a : TreeZ)


def rgate (z : C) := A p (right p c (next a)) (right p c (next2 a)) z
def lgate (z : C) := A p (left p c (next a)) (left p c (next2 a)) z

theorem rframe : r170OrthonormalFrame p (right p c (next a)) (right p c (next2 a)) :=
    ⟨right_self p c (next a),right_self p c (next2 a),right_off p c (Ne.symm (next_ne_next2 a))⟩

theorem lframe : r170OrthonormalFrame p (left p c (next a)) (left p c (next2 a)) :=
    ⟨left_self p c (next a),left_self p c (next2 a),left_off p c (Ne.symm (next_ne_next2 a))⟩

def mix (z : C) (x : H p) := lgate p c a z (rgate p c a z x)
def unmix (z : C) (x : H p) := rgate p c a (I z) (lgate p c a (I z) x)

theorem mix_pair (z : C) (hz : G z) (x y : H p) :
        B p (mix p c a z x) (mix p c a z y) = B p x y := by
    unfold mix rgate lgate
    rw [r174AmbientRotation_pair p _ _ _ _ (lframe p c a) z hz,
        r174AmbientRotation_pair p _ _ _ _ (rframe p c a) z hz]

theorem unmix_mix (z : C) (hz : G z) (x : H p) :
        unmix p c a z (mix p c a z x) = x := by
    unfold unmix mix rgate lgate
    rw [r174AmbientRotation_inverse p _ _ _ (lframe p c a) z hz,
        r174AmbientRotation_inverse p _ _ _ (rframe p c a) z hz]

theorem mix_unmix (z : C) (hz : G z) (x : H p) :
        mix p c a z (unmix p c a z x) = x := by
    unfold unmix mix rgate lgate
    rw [r174AmbientRotation_comp p _ _ _ (rframe p c a),r173Rotation_mul_inv z hz,
        r174AmbientRotation_one,r174AmbientRotation_comp p _ _ _ (lframe p c a),
        r173Rotation_mul_inv z hz,r174AmbientRotation_one]

theorem fixed_right (z : C) (i : TreeZ) (h₁ : i ≠ next a) (h₂ : i ≠ next2 a) :
        mix p c a z (right p c i) = right p c i := by
    unfold mix rgate lgate
    rw [r174AmbientRotation_fixed_of_orthogonal p _ _ _ z (right_off p c h₁) (right_off p c h₂),
        r174AmbientRotation_fixed_of_orthogonal p _ _ _ z (rl p c i (next a)) (rl p c i (next2 a))]

theorem fixed_left (z : C) (i : TreeZ) (h₁ : i ≠ next a) (h₂ : i ≠ next2 a) :
        mix p c a z (left p c i) = left p c i := by
    unfold mix rgate lgate
    rw [r174AmbientRotation_fixed_of_orthogonal p _ _ _ z (lr p c i (next a)) (lr p c i (next2 a)),
        r174AmbientRotation_fixed_of_orthogonal p _ _ _ z (left_off p c h₁) (left_off p c h₂)]

theorem mix_off (z : C) (hz : G z) (x : H p) (i : TreeZ) (h₁ : i ≠ next a) (h₂ : i ≠ next2 a) :
        cell p c (mix p c a z x) i = cell p c x i := by
    have hr := mix_pair p c a z hz x (right p c i)
    have hl := mix_pair p c a z hz x (left p c i)
    rw [fixed_right p c a z i h₁ h₂] at hr
    rw [fixed_left p c a z i h₁ h₂] at hl
    unfold cell probe
    rw [CSR.add_zero,hr,hl]

def rtag (x : H p) : C := ((cell p c x (next a)).1,(cell p c x (next2 a)).1)
def ltag (x : H p) : C := ((cell p c x (next a)).2,(cell p c x (next2 a)).2)

theorem read_r (z : C) (hz : G z) (x : H p) :
        rtag p c a (mix p c a z x) = M z (rtag p c a x) := by
    have h (i : TreeZ) (y : H p) :
            B p (lgate p c a z y) (right p c i) = B p y (right p c i) := by
        have h' := r174AmbientRotation_pair p _ _ y (right p c i) (lframe p c a) z hz
        rw [r174AmbientRotation_fixed_of_orthogonal p _ _ _ z (rl p c i (next a)) (rl p c i (next2 a))] at h'
        exact h'
    change (B p (lgate p c a z (rgate p c a z x)) (right p c (next a)),
        B p (lgate p c a z (rgate p c a z x)) (right p c (next2 a))) = _
    rw [h,h]
    exact r174AmbientRotation_coord p _ _ x (rframe p c a) z

theorem read_l (z : C) (hz : G z) (x : H p) :
        ltag p c a (mix p c a z x) = M z (ltag p c a x) := by
    have h (i : TreeZ) : B p (rgate p c a z x) (left p c i) = B p x (left p c i) := by
        have h' := r174AmbientRotation_pair p _ _ x (left p c i) (rframe p c a) z hz
        rw [r174AmbientRotation_fixed_of_orthogonal p _ _ _ z (lr p c i (next a)) (lr p c i (next2 a))] at h'
        exact h'
    have h' := r174AmbientRotation_coord p _ _ (rgate p c a z x) (lframe p c a) z
    rw [h,h] at h'
    unfold ltag cell probe
    rw [CSR.add_zero,CSR.add_zero]
    exact h'

def strength (x : H p) : F := (cell p c x a).1 * (cell p c x a).2
def hit (x : H p) := mix p c a (turn (strength p c a x)) x
def undoHit (x : H p) := unmix p c a (turn (strength p c a x)) x

theorem strength_mix (x : H p) (z : C) (hz : G z) :
        strength p c a (mix p c a z x) = strength p c a x := by
    unfold strength
    rw [mix_off p c a z hz _ a (center_ne_next a) (center_ne_next2 a)]

theorem strength_unmix (x : H p) (z : C) (hz : G z) :
        strength p c a (unmix p c a z x) = strength p c a x := by
    have h := strength_mix p c a (unmix p c a z x) z hz
    rw [mix_unmix p c a z hz] at h
    exact h.symm

theorem hit_inverse (x : H p) :
        undoHit p c a (hit p c a x) = x ∧ hit p c a (undoHit p c a x) = x := by
    unfold hit undoHit
    constructor
    · rw [strength_mix p c a _ _ (turn_unit _),unmix_mix p c a _ (turn_unit _)]
    · rw [strength_unmix p c a _ _ (turn_unit _),mix_unmix p c a _ (turn_unit _)]

theorem quiet (x : H p) (h : strength p c a x = 𝟘) : hit p c a x = x := by
    unfold hit
    rw [h,turn_zero]
    unfold mix rgate lgate
    rw [r174AmbientRotation_one,r174AmbientRotation_one]

theorem single (x : H p) (h : (cell p c x a).1 = 𝟘 ∨ (cell p c x a).2 = 𝟘) : hit p c a x = x := by
    apply quiet
    unfold strength
    rcases h with h | h
    · rw [h,zero_mul]
    · rw [h,mul_zero]

theorem direction_balance (x : H p) :
        D (rtag p c a (hit p c a x)) = D (rtag p c a x) ∧ D (ltag p c a (hit p c a x)) = D (ltag p c a x) := by
    have h := turn_unit (strength p c a x)
    change D _ = 𝟙 at h
    unfold hit
    rw [read_r p c a _ (turn_unit _),read_l p c a _ (turn_unit _),
        r173Rotation_norm_mul,r173Rotation_norm_mul,h,one_mul,one_mul]
    exact ⟨rfl,rfl⟩



theorem hit_energy (x : H p) : B p (hit p c a x) (hit p c a x) = B p x x :=
    mix_pair p c a _ (turn_unit _) x x

theorem hit_off (x : H p) (j : TreeZ) (h₁ : j ≠ next a) (h₂ : j ≠ next2 a) :
        cell p c (hit p c a x) j = cell p c x j :=
    mix_off p c a _ (turn_unit _) x j h₁ h₂

private def threeN : TreeN := s (s (s o))
private def threeZ : TreeZ := TreeZ.ofN threeN

def stride (j : TreeZ) : TreeZ := threeZ * j

private theorem triple_not_one (n : TreeN) : threeN*n ≠ TreeN.one := by
    cases n with
    | nil => exact (by decide +kernel)
    | cons d n =>
      cases d
      change threeN * s n ≠ _
      rw [TreeN.mul_succ]
      intro h
      exact nomatch h

private theorem triple_not_two (n : TreeN) : threeN*n ≠ TreeN.two := by
    cases n with
    | nil => exact (by decide +kernel)
    | cons d n =>
      cases d
      change threeN * s n ≠ _
      rw [TreeN.mul_succ]
      intro h
      exact nomatch h

private theorem neg_ofN_ne_ofN (n m : TreeN) (hm : m ≠ o) :
        -TreeZ.ofN n ≠ TreeZ.ofN m := by
    intro h
    have e := congrArg TreeZ.pos h
    cases n <;> cases m
    · exact hm rfl
    · exact nomatch e
    · exact hm rfl
    · exact nomatch e

private theorem stride_not_one (j : TreeZ) : stride j ≠ 𝟙 := by
    unfold stride threeZ
    cases TreeZ.sign j with
    | zero h => rw [h,mul_zero]; exact TreeZ.zero_ne_one
    | pos n h =>
      rw [h,← TreeZ.ofN_mul,← TreeZ.ofN_one]
      exact fun e => triple_not_one _ (TreeZ.ofN_injective e)
    | neg n h =>
      rw [h,mul_neg,← TreeZ.ofN_mul,← TreeZ.ofN_one]
      exact neg_ofN_ne_ofN _ _ (by decide +kernel)

private theorem stride_not_two (j : TreeZ) : stride j ≠ 𝟙+𝟙 := by
    unfold stride threeZ
    have he : (𝟙 : TreeZ)+𝟙 = TreeZ.ofN TreeN.two := rfl
    rw [he]
    cases TreeZ.sign j with
    | zero h => rw [h,mul_zero]; exact (by decide +kernel)
    | pos n h =>
      rw [h,← TreeZ.ofN_mul]
      exact fun e => triple_not_two _ (TreeZ.ofN_injective e)
    | neg n h =>
      rw [h,mul_neg,← TreeZ.ofN_mul]
      exact neg_ofN_ne_ofN _ _ (by decide +kernel)

private theorem stride_diff (i j : TreeZ) : stride (i+ -j) = stride i+ -(stride j) := by
    unfold stride
    rw [left_distrib,mul_neg]

theorem stride_ne_next (i j : TreeZ) : stride i ≠ next (stride j) := by
    intro h
    apply stride_not_one (i+ -j)
    rw [stride_diff,h,next,add_comm (stride j),add_assoc,add_neg_cancel,add_zero]

theorem stride_ne_next2 (i j : TreeZ) : stride i ≠ next2 (stride j) := by
    intro h
    apply stride_not_two (i+ -j)
    rw [stride_diff,h,next2,add_assoc (stride j),add_comm (stride j),add_assoc,add_neg_cancel,add_zero]

def hits (L : List TreeZ) (x : H p) : H p :=
    match L with
    | [] => x
    | i::js => hit p c (stride i) (hits js x)

def undoHits (L : List TreeZ) (x : H p) : H p :=
    match L with
    | [] => x
    | i::js => undoHits js (undoHit p c (stride i) x)

theorem hits_inverse (L : List TreeZ) (x : H p) :
        undoHits p c L (hits p c L x) = x ∧ hits p c L (undoHits p c L x) = x := by
    constructor
    · induction L with
      | nil => rfl
      | cons i js ih => rw [hits,undoHits,(hit_inverse p c (stride i) _).1,ih]
    · induction L generalizing x with
      | nil => rfl
      | cons i js ih => rw [hits,undoHits,ih,(hit_inverse p c (stride i) _).2]

theorem hits_energy (L : List TreeZ) (x : H p) : B p (hits p c L x) (hits p c L x) = B p x x := by
    induction L with
    | nil => rfl
    | cons i js ih => rw [hits,hit_energy,ih]

theorem hits_control (L : List TreeZ) (x : H p) (j : TreeZ) :
        cell p c (hits p c L x) (stride j) = cell p c x (stride j) := by
    induction L with
    | nil => rfl
    | cons i js ih => rw [hits,hit_off p c (stride i) _ (stride j) (stride_ne_next j i) (stride_ne_next2 j i),ih]

theorem hits_quiet (L : List TreeZ) (x : H p)
        (h : ∀ i, i ∈ L → strength p c (stride i) x = 𝟘) : hits p c L x = x := by
    induction L with
    | nil => rfl
    | cons i js ih =>
      rw [hits,ih (fun j hj => h j (List.mem_cons.mpr (.inr hj)))]
      exact quiet p c (stride i) x (h i (List.mem_cons.mpr (.inl rfl)))


open CNNA.TreeCellCoordinates
local notation "rad" => TreeZ.absN
local infix:50 " ≤ₚ " => TreeN.PathLE

def fly (w : TreeN) (x : H p) := orbit p c w U U x threeN
def unFly (w : TreeN) (x : H p) :=
    backWord p c w U U (backWord p c w U U (backWord p c w U U x))

theorem fly_inverse (w : TreeN) (x : H p) :
        unFly p c w (fly p c w x) = x ∧ fly p c w (unFly p c w x) = x := by
    have h := word_inverse p c w U U r173Rotation_one_unit r173Rotation_one_unit
    constructor
    · change backWord p c w U U (backWord p c w U U (backWord p c w U U
          (word p c w U U (word p c w U U (word p c w U U x))))) = x
      rw [(h _).1,(h _).1,(h _).1]
    · change word p c w U U (word p c w U U (word p c w U U
          (backWord p c w U U (backWord p c w U U (backWord p c w U U x))))) = x
      rw [(h _).2,(h _).2,(h _).2]

def step (w : TreeN) (L : List TreeZ) (x : H p) := fly p c w (hits p c L x)
def retreat (w : TreeN) (L : List TreeZ) (x : H p) := undoHits p c L (unFly p c w x)
def run (w : TreeN) (L : List TreeZ) (x : H p) : TreeN → H p
    | [] => x
    | _::n => step p c w L (run w L x n)

theorem step_inverse (w : TreeN) (L : List TreeZ) (x : H p) :
        retreat p c w L (step p c w L x) = x ∧ step p c w L (retreat p c w L x) = x := by
    unfold retreat step
    constructor
    · rw [(fly_inverse p c w _).1,(hits_inverse p c L _).1]
    · rw [(hits_inverse p c L _).2,(fly_inverse p c w _).2]

theorem step_energy (w : TreeN) (L : List TreeZ) (x : H p) :
        B p (step p c w L x) (step p c w L x) = B p x x := by
    unfold step fly
    rw [orbit_pair p c w U U r173Rotation_one_unit r173Rotation_one_unit,hits_energy]

theorem run_energy (w : TreeN) (L : List TreeZ) (x : H p) (n : TreeN) :
        B p (run p c w L x n) (run p c w L x n) = B p x x := by
    induction n with
    | nil => rfl
    | cons d n ih => cases d; rw [run,step_energy,ih]

theorem run_add (w : TreeN) (L : List TreeZ) (x : H p) (n m : TreeN) :
        run p c w L x (n+m) = run p c w L (run p c w L x n) m := by
    induction m with
    | nil => change run p c w L x (n+o) = run p c w L x n; rw [TreeN.add_zero]
    | cons d m ih =>
      cases d
      change run p c w L x (n+s m) = _
      rw [TreeN.add_succ]
      change step p c w L (run p c w L x (n+m)) = step p c w L (run p c w L (run p c w L x n) m)
      rw [ih]

private theorem threeZ_eq : threeZ = (𝟙 : TreeZ)+𝟙+𝟙 := rfl

theorem shift_read (w : TreeN) (x : H p) (j : TreeZ) (hw : rad j+threeN ≤ₚ w) :
        cell p c (fly p c w x) j =
            ((cell p c x (j+ -threeZ)).1,(cell p c x (j+threeZ)).2) := by
    rw [fly,cone p c w U U r173Rotation_one_unit r173Rotation_one_unit x threeN j hw]
    have push (f : Profile) (i : TreeZ) :
            evolve U U f i = ((f (i+ -𝟙)).1,(f (i+𝟙)).2) := by
        rw [no_clock,r173Rotation_mul_comm U,r173Rotation_mul_one,
            r173Rotation_mul_comm U,r173Rotation_mul_one]
    change evolve U U (evolve U U (evolve U U (cell p c x))) j = _
    simp only [push]
    rw [threeZ_eq,neg_add,neg_add,← add_assoc,← add_assoc,← add_assoc,← add_assoc]

theorem stride_prev (j : TreeZ) : stride (j+ -𝟙) = stride j + -threeZ := by
    unfold stride
    rw [left_distrib,mul_neg,mul_one]

theorem stride_next (j : TreeZ) : stride (j+𝟙) = stride j + threeZ := by
    unfold stride
    rw [left_distrib,mul_one]

private theorem radius_three_prev (j : TreeZ) : rad (j+ -threeZ) ≤ₚ rad j+threeN := by
    rw [threeZ_eq,neg_add,neg_add,← add_assoc,← add_assoc]
    have h₁ := radius_prev ((j+ -𝟙)+ -𝟙)
    have h₂ := succ_le_succ (radius_prev (j+ -𝟙))
    have h₃ := succ_le_succ (succ_le_succ (radius_prev j))
    have h := TreeN.le_trans h₁ (TreeN.le_trans h₂ h₃)
    rw [threeN,TreeN.add_succ,TreeN.add_succ,TreeN.add_succ,TreeN.add_zero]
    exact h

private theorem radius_three_next (j : TreeZ) : rad (j+threeZ) ≤ₚ rad j+threeN := by
    rw [threeZ_eq,← add_assoc,← add_assoc]
    have h₁ := radius_next ((j+𝟙)+𝟙)
    have h₂ := succ_le_succ (radius_next (j+𝟙))
    have h₃ := succ_le_succ (succ_le_succ (radius_next j))
    have h := TreeN.le_trans h₁ (TreeN.le_trans h₂ h₃)
    rw [threeN,TreeN.add_succ,TreeN.add_succ,TreeN.add_succ,TreeN.add_zero]
    exact h

private theorem radius_cone_prev {w n : TreeN} {j : TreeZ}
        (h : rad (stride j)+threeN * s n ≤ₚ w) :
        rad (stride (j+ -𝟙))+threeN*n ≤ₚ w := by
    rw [stride_prev]
    have e := TreeN.add_le_add_right (threeN*n) (radius_three_prev (stride j))
    rw [TreeN.add_assoc,← TreeN.mul_succ] at e
    exact TreeN.le_trans e h

private theorem radius_cone_next {w n : TreeN} {j : TreeZ}
        (h : rad (stride j)+threeN * s n ≤ₚ w) :
        rad (stride (j+𝟙))+threeN*n ≤ₚ w := by
    rw [stride_next]
    have e := TreeN.add_le_add_right (threeN*n) (radius_three_next (stride j))
    rw [TreeN.add_assoc,← TreeN.mul_succ] at e
    exact TreeN.le_trans e h

private theorem radius_cone_step {w n : TreeN} {j : TreeZ}
        (h : rad (stride j)+threeN * s n ≤ₚ w) : rad (stride j)+threeN ≤ₚ w := by
    rw [TreeN.mul_succ,← TreeN.add_assoc] at h
    exact TreeN.le_trans (TreeN.le_add _ _) h

theorem run_control (w : TreeN) (L : List TreeZ) (x : H p) (n : TreeN) (j : TreeZ)
        (hw : rad (stride j)+threeN*n ≤ₚ w) :
        cell p c (run p c w L x n) (stride j) =
        ((cell p c x (stride (j+ -(TreeZ.ofN n)))).1,
         (cell p c x (stride (j+TreeZ.ofN n))).2) := by
    induction n generalizing j with
    | nil =>
      change cell p c x (stride j) = ((cell p c x (stride (j+ -(TreeZ.ofN o)))).1, (cell p c x (stride (j+TreeZ.ofN o))).2)
      rw [TreeZ.ofN_zero,neg_zero,add_zero]
    | cons d n ih =>
      cases d
      change rad (stride j)+threeN * s n ≤ₚ w at hw
      rw [run,step,shift_read p c w _ _ (radius_cone_step hw),← stride_prev,← stride_next,
        hits_control,hits_control,ih (j+ -𝟙) (radius_cone_prev hw), ih (j+𝟙) (radius_cone_next hw)]
      dsimp only
      change _ = ((cell p c x (stride (j+ -(TreeZ.ofN (s n))))).1,
        (cell p c x (stride (j+TreeZ.ofN (s n)))).2)
      rw [← TreeN.one_add n,TreeZ.ofN_add,TreeZ.ofN_one,neg_add,add_assoc,add_assoc]

theorem trigger (w : TreeN) (L : List TreeZ) (x : H p) (n : TreeN) (j : TreeZ)
        (hw : rad (stride j)+threeN*n ≤ₚ w) :
        strength p c (stride j) (run p c w L x n) =
        (cell p c x (stride (j+ -(TreeZ.ofN n)))).1 *
        (cell p c x (stride (j+TreeZ.ofN n))).2 := by
    rw [strength,run_control p c w L x n j hw]


theorem stride_injective {i j : TreeZ} (h : stride i = stride j) : i=j :=
    TreeZ.mul_left_cancel (by decide +kernel : threeZ ≠ 𝟘) h

private theorem tag1_ne_tag1 {i j : TreeZ} (h : i ≠ j) : next (stride i) ≠ next (stride j) := by
    intro e
    exact h (stride_injective (CRing.add_right_cancel e))

private theorem tag2_ne_tag2 {i j : TreeZ} (h : i ≠ j) : next2 (stride i) ≠ next2 (stride j) := by
    intro e
    exact h (stride_injective (CRing.add_right_cancel (CRing.add_right_cancel e)))

private theorem tag1_ne_tag2 (i j : TreeZ) : next (stride i) ≠ next2 (stride j) := by
    intro e
    exact stride_ne_next i j (CRing.add_right_cancel e)

private theorem tag2_ne_tag1 (i j : TreeZ) : next2 (stride i) ≠ next (stride j) :=
    Ne.symm (tag1_ne_tag2 j i)

theorem hit_other1 (x : H p) {i j : TreeZ} (h : j ≠ i) :
        cell p c (hit p c (stride i) x) (next (stride j)) = cell p c x (next (stride j)) :=
    hit_off p c (stride i) x _ (tag1_ne_tag1 h) (tag1_ne_tag2 _ _)

theorem hit_other2 (x : H p) {i j : TreeZ} (h : j ≠ i) :
        cell p c (hit p c (stride i) x) (next2 (stride j)) = cell p c x (next2 (stride j)) :=
    hit_off p c (stride i) x _ (tag2_ne_tag1 _ _) (tag2_ne_tag2 h)

theorem hits_off (L : List TreeZ) (x : H p) (j : TreeZ) (h : j ∉ L) :
        rtag p c (stride j) (hits p c L x) = rtag p c (stride j) x ∧
        ltag p c (stride j) (hits p c L x) = ltag p c (stride j) x := by
    induction L with
    | nil => exact ⟨rfl,rfl⟩
    | cons i js ih =>
      have hn : j ≠ i := fun e => h (List.mem_cons.mpr (.inl e))
      obtain ⟨hr,hl⟩ := ih (fun e => h (List.mem_cons.mpr (.inr e)))
      unfold rtag at hr ⊢
      unfold ltag at hl ⊢
      rw [hits,hit_other1 p c _ hn, hit_other2 p c _ hn]
      exact ⟨hr,hl⟩

theorem hits_on (L : List TreeZ) (x : H p) (j : TreeZ) (hL : L.Nodup) (h : j ∈ L) :
        rtag p c (stride j) (hits p c L x) = M (turn (strength p c (stride j) x)) (rtag p c (stride j) x) ∧
        ltag p c (stride j) (hits p c L x) = M (turn (strength p c (stride j) x)) (ltag p c (stride j) x) := by
    induction L with
    | nil => exact False.elim (List.not_mem_nil h)
    | cons i js ih =>
      obtain ⟨hi,hjs⟩ := List.nodup_cons.mp hL
      by_cases hj : j=i
      · subst i
        rw [hits,hit,read_r p c (stride j) _ (turn_unit _),read_l p c (stride j) _ (turn_unit _)]
        have e : strength p c (stride j) (hits p c js x) = strength p c (stride j) x := by
            unfold strength
            rw [hits_control]
        obtain ⟨hr,hl⟩ := hits_off p c js x j hi
        rw [e,hr,hl]
        exact ⟨rfl,rfl⟩
      · obtain ⟨hr,hl⟩ := ih hjs ((List.mem_cons.mp h).resolve_left hj)
        unfold rtag at hr ⊢
        unfold ltag at hl ⊢
        rw [hits,hit_other1 p c _ hj,hit_other2 p c _ hj]
        exact ⟨hr,hl⟩

theorem hits_direction (L : List TreeZ) (x : H p) (j : TreeZ) (hL : L.Nodup) (h : j ∈ L) :
        D (rtag p c (stride j) (hits p c L x)) = D (rtag p c (stride j) x) ∧
        D (ltag p c (stride j) (hits p c L x)) = D (ltag p c (stride j) x) := by
    obtain ⟨hr,hl⟩ := hits_on p c L x j hL h
    have e := turn_unit (strength p c (stride j) x)
    change D _ = 𝟙 at e
    rw [hr,hl,r173Rotation_norm_mul,r173Rotation_norm_mul,e,one_mul,one_mul]
    exact ⟨rfl,rfl⟩

end CNNA.ContactTreeN
