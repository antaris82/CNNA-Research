import OmegaCell
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeSampling CNNA.SixArm CNNA.OmegaCell
namespace CNNA.Contact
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

variable (p : N) (c : Site)

def rgate (z : C) := A p (right p c 1) (right p c 2) z
def lgate (z : C) := A p (left p c 1) (left p c 2) z

theorem rframe : r170OrthonormalFrame p (right p c 1) (right p c 2) :=
    ⟨right_self p c 1,right_self p c 2,right_off p c (by decide)⟩

theorem lframe : r170OrthonormalFrame p (left p c 1) (left p c 2) :=
    ⟨left_self p c 1,left_self p c 2,left_off p c (by decide)⟩

def mix (z : C) (x : H p) := lgate p c z (rgate p c z x)
def unmix (z : C) (x : H p) := rgate p c (I z) (lgate p c (I z) x)

theorem mix_pair (z : C) (hz : G z) (x y : H p) :
        B p (mix p c z x) (mix p c z y) = B p x y := by
    unfold mix rgate lgate
    rw [r174AmbientRotation_pair p _ _ _ _ (lframe p c) z hz,
        r174AmbientRotation_pair p _ _ _ _ (rframe p c) z hz]

theorem unmix_mix (z : C) (hz : G z) (x : H p) :
        unmix p c z (mix p c z x) = x := by
    unfold unmix mix rgate lgate
    rw [r174AmbientRotation_inverse p _ _ _ (lframe p c) z hz,
        r174AmbientRotation_inverse p _ _ _ (rframe p c) z hz]

theorem mix_unmix (z : C) (hz : G z) (x : H p) :
        mix p c z (unmix p c z x) = x := by
    unfold unmix mix rgate lgate
    rw [r174AmbientRotation_comp p _ _ _ (rframe p c),r173Rotation_mul_inv z hz,
        r174AmbientRotation_one,r174AmbientRotation_comp p _ _ _ (lframe p c),
        r173Rotation_mul_inv z hz,r174AmbientRotation_one]

theorem fixed_right (z : C) (i : Int) (h₁ : i ≠ 1) (h₂ : i ≠ 2) :
        mix p c z (right p c i) = right p c i := by
    unfold mix rgate lgate
    rw [r174AmbientRotation_fixed_of_orthogonal p _ _ _ z (right_off p c h₁) (right_off p c h₂),
        r174AmbientRotation_fixed_of_orthogonal p _ _ _ z (rl p c i 1) (rl p c i 2)]

theorem fixed_left (z : C) (i : Int) (h₁ : i ≠ 1) (h₂ : i ≠ 2) :
        mix p c z (left p c i) = left p c i := by
    unfold mix rgate lgate
    rw [r174AmbientRotation_fixed_of_orthogonal p _ _ _ z (lr p c i 1) (lr p c i 2),
        r174AmbientRotation_fixed_of_orthogonal p _ _ _ z (left_off p c h₁) (left_off p c h₂)]

theorem mix_off (z : C) (hz : G z) (x : H p) (i : Int) (h₁ : i ≠ 1) (h₂ : i ≠ 2) :
        cell p c (mix p c z x) i = cell p c x i := by
    have hr := mix_pair p c z hz x (right p c i)
    have hl := mix_pair p c z hz x (left p c i)
    rw [fixed_right p c z i h₁ h₂] at hr
    rw [fixed_left p c z i h₁ h₂] at hl
    unfold cell probe
    rw [Int.add_zero,hr,hl]

def rtag (x : H p) : C := ((cell p c x 1).1,(cell p c x 2).1)
def ltag (x : H p) : C := ((cell p c x 1).2,(cell p c x 2).2)

theorem read_r (z : C) (hz : G z) (x : H p) :
        rtag p c (mix p c z x) = M z (rtag p c x) := by
    have h (i : Int) (y : H p) :
            B p (lgate p c z y) (right p c i) = B p y (right p c i) := by
        have h' := r174AmbientRotation_pair p _ _ y (right p c i) (lframe p c) z hz
        rw [r174AmbientRotation_fixed_of_orthogonal p _ _ _ z (rl p c i 1) (rl p c i 2)] at h'
        exact h'
    change (B p (lgate p c z (rgate p c z x)) (right p c 1),
        B p (lgate p c z (rgate p c z x)) (right p c 2)) = _
    rw [h,h]
    exact r174AmbientRotation_coord p _ _ x (rframe p c) z

theorem read_l (z : C) (hz : G z) (x : H p) :
        ltag p c (mix p c z x) = M z (ltag p c x) := by
    have h (i : Int) : B p (rgate p c z x) (left p c i) = B p x (left p c i) := by
        have h' := r174AmbientRotation_pair p _ _ x (left p c i) (rframe p c) z hz
        rw [r174AmbientRotation_fixed_of_orthogonal p _ _ _ z (lr p c i 1) (lr p c i 2)] at h'
        exact h'
    have h' := r174AmbientRotation_coord p _ _ (rgate p c z x) (lframe p c) z
    rw [h,h] at h'
    unfold ltag cell probe
    rw [Int.add_zero,Int.add_zero]
    exact h'

def strength (x : H p) : F := (cell p c x 0).1 * (cell p c x 0).2
def hit (x : H p) := mix p c (turn (strength p c x)) x
def undoHit (x : H p) := unmix p c (turn (strength p c x)) x

theorem strength_mix (x : H p) (z : C) (hz : G z) :
        strength p c (mix p c z x) = strength p c x := by
    unfold strength
    rw [mix_off p c z hz _ 0 (by decide) (by decide)]

theorem strength_unmix (x : H p) (z : C) (hz : G z) :
        strength p c (unmix p c z x) = strength p c x := by
    have h := strength_mix p c (unmix p c z x) z hz
    rw [mix_unmix p c z hz] at h
    exact h.symm

theorem hit_inverse (x : H p) :
        undoHit p c (hit p c x) = x ∧ hit p c (undoHit p c x) = x := by
    unfold hit undoHit
    constructor
    · rw [strength_mix p c _ _ (turn_unit _),unmix_mix p c _ (turn_unit _)]
    · rw [strength_unmix p c _ _ (turn_unit _),mix_unmix p c _ (turn_unit _)]

theorem quiet (x : H p) (h : strength p c x = 𝟘) : hit p c x = x := by
    unfold hit
    rw [h,turn_zero]
    unfold mix rgate lgate
    rw [r174AmbientRotation_one,r174AmbientRotation_one]

theorem single (x : H p) (h : (cell p c x 0).1 = 𝟘 ∨ (cell p c x 0).2 = 𝟘) : hit p c x = x := by
    apply quiet
    unfold strength
    rcases h with h | h
    · rw [h,zero_mul]
    · rw [h,mul_zero]

theorem direction_balance (x : H p) :
        D (rtag p c (hit p c x)) = D (rtag p c x) ∧ D (ltag p c (hit p c x)) = D (ltag p c x) := by
    have h := turn_unit (strength p c x)
    change D _ = 𝟙 at h
    unfold hit
    rw [read_r p c _ (turn_unit _),read_l p c _ (turn_unit _),
        r173Rotation_norm_mul,r173Rotation_norm_mul,h,one_mul,one_mul]
    exact ⟨rfl,rfl⟩

def fly (w : Nat) (x : H p) := orbit p c w U U x 3
def unFly (w : Nat) (x : H p) :=
    backWord p c w U U (backWord p c w U U (backWord p c w U U x))
def step (w : Nat) (x : H p) := fly p c w (hit p c x)
def retreat (w : Nat) (x : H p) := undoHit p c (unFly p c w x)
def run (w : Nat) (x : H p) : Nat → H p
    | 0 => x
    | n+1 => step p c w (run w x n)

theorem fly_inverse (w : Nat) (x : H p) :
        unFly p c w (fly p c w x) = x ∧ fly p c w (unFly p c w x) = x := by
    have h := word_inverse p c w U U r173Rotation_one_unit r173Rotation_one_unit
    unfold unFly fly
    constructor
    · simp only [orbit,fun y => (h y).1]
    · simp only [orbit,fun y => (h y).2]

theorem step_inverse (w : Nat) (x : H p) :
        retreat p c w (step p c w x) = x ∧ step p c w (retreat p c w x) = x := by
    unfold retreat step
    constructor
    · rw [(fly_inverse p c w _).1,(hit_inverse p c _).1]
    · rw [(hit_inverse p c _).2,(fly_inverse p c w _).2]

theorem step_energy (w : Nat) (x : H p) :
        B p (step p c w x) (step p c w x) = B p x x := by
    unfold step fly hit
    rw [orbit_pair p c w U U r173Rotation_one_unit r173Rotation_one_unit,
        mix_pair p c _ (turn_unit _)]

theorem run_energy (w : Nat) (x : H p) (n : Nat) :
        B p (run p c w x n) (run p c w x n) = B p x x := by
    induction n with
    | zero => rfl
    | succ n ih => rw [run,step_energy,ih]

theorem run_add (w : Nat) (x : H p) (n m : Nat) :
        run p c w x (n+m) = run p c w (run p c w x n) m := by
    induction m with
    | zero => rfl
    | succ m ih => rw [Nat.add_succ,run,ih,run]

def strip (a : F) (X : C) (i : Int) : F :=
    if i = 0 then a else if i = 1 then X.1 else if i = 2 then X.2 else 𝟘

def pairAt (a b : F) (X Y : C) (k : Int) : Profile :=
    fun i => (strip a X (i-k), strip b Y (i+k))

def state (J : Nat) (a b : F) (X Y : C) (t : Int) :=
    packet p c J (pairAt a b X Y (3*t))

theorem strip_away (a : F) (X : C) (i : Int) (h : i < 0 ∨ 2 < i) :
        strip a X i = 𝟘 := by
    unfold strip
    rw [ite_eq_right (show i ≠ 0 from by omega),ite_eq_right (show i ≠ 1 from by omega),
        ite_eq_right (show i ≠ 2 from by omega)]

def fits (J : Nat) (t : Int) : Prop := 3*t+2 ≤ J ∧ -3*t+2 ≤ J

theorem pair_supported (J : Nat) (a b : F) (X Y : C) (t : Int) (ht : fits J t) :
        supported J (pairAt a b X Y (3*t)) := by
    unfold fits at ht
    intro i hi
    unfold pairAt
    rw [strip_away a X _ (by omega),strip_away b Y _ (by omega)]
    rfl

theorem state_read (J : Nat) (a b : F) (X Y : C) (t : Int) (ht : fits J t) :
        cell p c (state p c J a b X Y t) = pairAt a b X Y (3*t) :=
    packet_read p c J _ (pair_supported J a b X Y t ht)

theorem pair_push (a b : F) (X Y : C) (k : Int) :
        evolve U U (pairAt a b X Y k) = pairAt a b X Y (k+1) := by
    funext j
    rw [no_clock,r173Rotation_mul_comm U,r173Rotation_mul_one,
        r173Rotation_mul_comm U,r173Rotation_mul_one]
    unfold pairAt
    dsimp only
    rw [show j-1-k = j-(k+1) from by omega,show j+1+k = j+(k+1) from by omega]

theorem pair_flight (a b : F) (X Y : C) (t : Int) :
        lattice U U (pairAt a b X Y (3*t)) 3 = pairAt a b X Y (3*(t+1)) := by
    simp only [lattice,pair_push]
    rw [show 3*t+1+1+1 = 3*(t+1) from by omega]

theorem free (J : Nat) (a b : F) (X Y : C) (t : Int) (ht : fits J t) :
        fly p c (J+3) (state p c J a b X Y t) = state p c (J+3) a b X Y (t+1) := by
    unfold fly state
    rw [packet_exact p c J 3 U U r173Rotation_one_unit r173Rotation_one_unit _
        (pair_supported J a b X Y t ht) 3 (Nat.le_refl _),pair_flight]

theorem no_encounter (J : Nat) (a b : F) (X Y : C) (t : Int) (ht : fits J t) (hn : t ≠ 0) :
        hit p c (state p c J a b X Y t) = state p c J a b X Y t := by
    apply single
    left
    rw [state_read p c J a b X Y t ht]
    exact strip_away _ _ _ (by omega)

theorem on_center (J : Nat) (a b : F) (X Y : C) (ht : fits J 0) :
        strength p c (state p c J a b X Y 0) = a*b ∧
        rtag p c (state p c J a b X Y 0) = X ∧
        ltag p c (state p c J a b X Y 0) = Y := by
    unfold strength rtag ltag
    rw [state_read p c J a b X Y 0 ht]
    exact ⟨rfl,rfl,rfl⟩

theorem mix_center (J : Nat) (a b : F) (X Y z : C) (hz : G z) (ht : fits J 0) :
        cell p c (mix p c z (state p c J a b X Y 0)) = pairAt a b (M z X) (M z Y) 0 := by
    obtain ⟨_,hr,hl⟩ := on_center p c J a b X Y ht
    have rr := read_r p c z hz (state p c J a b X Y 0)
    have ll := read_l p c z hz (state p c J a b X Y 0)
    rw [hr] at rr
    rw [hl] at ll
    funext j
    by_cases h₁ : j = 1
    · subst j
      have r := congrArg Prod.fst rr
      have l := congrArg Prod.fst ll
      exact Prod.ext r l
    by_cases h₂ : j = 2
    · subst j
      have r := congrArg Prod.snd rr
      have l := congrArg Prod.snd ll
      exact Prod.ext r l
    rw [mix_off p c z hz _ j h₁ h₂,state_read p c J a b X Y 0 ht]
    unfold pairAt strip
    simp only [Int.mul_zero,Int.sub_zero,Int.add_zero,ite_eq_right h₁,ite_eq_right h₂]

theorem fixed_null (x : H p) (h : ∀ i, cell p c x i = czero) (z : C) : mix p c z x = x := by
    have hh := h 1
    have ht := h 2
    unfold cell probe at hh ht
    rw [Int.add_zero] at hh ht
    unfold mix rgate lgate
    rw [r174AmbientRotation_fixed_of_orthogonal p _ _ _ z (congrArg Prod.fst hh)
        (congrArg Prod.fst ht),r174AmbientRotation_fixed_of_orthogonal p _ _ _ z
        (congrArg Prod.snd hh) (congrArg Prod.snd ht)]

theorem full_mix (J : Nat) (a b : F) (X Y z : C) (hz : G z) (ht : fits J 0) :
        mix p c z (state p c J a b X Y 0) = state p c J a b (M z X) (M z Y) 0 := by
    let x := state p c J a b X Y 0
    let y := state p c J a b (M z X) (M z Y) 0
    let e := omegaHaarCompletion_difference p (mix p c z x) y
    have he : cell p c (mix p c z x) = cell p c y :=
        (mix_center p c J a b X Y z hz ht).trans (state_read p c J a b _ _ 0 ht).symm
    have h₀ : ∀ i, cell p c e i = czero := diff_null p c _ _ he
    have hx := mix_pair p c z hz x e
    rw [fixed_null p c e h₀] at hx
    have hy : B p y e = 𝟘 := packet_null p c J _ e h₀
    have hd : B p e e = 𝟘 := by
        change B p (omegaHaarCompletion_difference p (mix p c z x) y) e = 𝟘
        rw [omegaHaarCompletion_pair_difference_left,hy,neg_zero,add_zero,hx]
        exact packet_null p c J _ e h₀
    apply (omegaHaarCompletion_difference_zero_iff p (mix p c z x) y).mp
    apply omegaHaarNamedEnergyCompletion_pinned_injective p
    exact ((omegaHaarCompletion_pair_self_zero p e).mp hd).trans
        (omegaHaarCompletion_zero_pinned p).symm

theorem collide (J : Nat) (a b : F) (X Y : C) (ht : fits J 0) :
        hit p c (state p c J a b X Y 0) =
            state p c J a b (M (turn (a*b)) X) (M (turn (a*b)) Y) 0 := by
    rw [hit,(on_center p c J a b X Y ht).1,full_mix p c J _ _ _ _ _ (turn_unit _) ht]

theorem fly_fixed (J : Nat) (a b : F) (X Y : C) (t : Int) (ht : fits J t) :
        fly p c (J+3) (state p c (J+3) a b X Y t) = state p c (J+3) a b X Y (t+1) := by
    have hu : fits (J+3) t := by unfold fits at *; constructor <;> omega
    have h : state p c (J+3) a b X Y t = state p c J a b X Y t :=
        same_packet p c (J+3) J _ (pair_supported J.succ.succ.succ a b X Y t hu)
            (pair_supported J a b X Y t ht)
    rw [h,free p c J a b X Y t ht]

theorem miss_step (J : Nat) (a b : F) (X Y : C) (t : Int) (ht : fits J t) (hn : t ≠ 0) :
        step p c (J+3) (state p c (J+3) a b X Y t) = state p c (J+3) a b X Y (t+1) := by
    have hu : fits (J+3) t := by unfold fits at *; constructor <;> omega
    rw [step,no_encounter p c (J+3) a b X Y t hu hn,fly_fixed p c J a b X Y t ht]

theorem hit_step (J : Nat) (a b : F) (X Y : C) (ht : fits J 0) :
        step p c (J+3) (state p c (J+3) a b X Y 0) =
        state p c (J+3) a b (M (turn (a*b)) X) (M (turn (a*b)) Y) 1 := by
    have hu : fits (J+3) 0 := by unfold fits at *; constructor <;> omega
    rw [step,collide p c (J+3) a b X Y hu,fly_fixed p c J a b _ _ 0 ht,Int.zero_add]

theorem incoming (J : Nat) (a b : F) (X Y : C) (m n : Nat)
        (hj : 3*m+2 ≤ J) (hn : n ≤ m) :
        run p c (J+3) (state p c (J+3) a b X Y (-(m : Int))) n =
        state p c (J+3) a b X Y ((n : Int)-m) := by
    induction n with
    | zero => rw [run,Int.natCast_zero,Int.zero_sub]
    | succ n ih =>
        rw [run,ih (by omega),miss_step p c J a b X Y _ (by unfold fits; constructor <;> omega) (by omega),
            show (n : Int)-m+1 = ((n+1 : Nat):Int)-m from by omega]

theorem outgoing (J : Nat) (a b : F) (X Y : C) (n : Nat) (hj : 3*n+2 ≤ J) :
        run p c (J+3) (state p c (J+3) a b X Y 0) (n+1) =
            state p c (J+3) a b (M (turn (a*b)) X) (M (turn (a*b)) Y) ((n : Int)+1) := by
    induction n with
    | zero =>
        rw [run,run,hit_step p c J a b X Y (by unfold fits; constructor <;> omega),Int.natCast_zero,Int.zero_add]
    | succ n ih =>
        rw [run,ih (by omega),miss_step p c J a b _ _ _ (by unfold fits; constructor <;> omega) (by omega)]
        rfl

theorem two_body (J : Nat) (a b : F) (X Y : C) (m n : Nat)
        (hi : 3*m+2 ≤ J) (ho : 3*n+2 ≤ J) :
        run p c (J+3) (state p c (J+3) a b X Y (-(m : Int))) (m+(n+1)) =
            state p c (J+3) a b (M (turn (a*b)) X) (M (turn (a*b)) Y) ((n : Int)+1) := by
    rw [run_add,incoming p c J a b X Y m m hi (Nat.le_refl m),Int.sub_self,
        outgoing p c J a b X Y n ho]

theorem shift_read (w : Nat) (x : H p) (j : Int)
        (lo : -(w : Int) + 3 ≤ j) (hi : j+3 ≤ w) :
        cell p c (fly p c w x) j =
            ((cell p c x (j-3)).1,(cell p c x (j+3)).2) := by
    rw [fly,cone p c w U U r173Rotation_one_unit r173Rotation_one_unit x 3 j (by omega) (by omega)]
    have push (f : Profile) (i : Int) :
            evolve U U f i = ((f (i-1)).1,(f (i+1)).2) := by
        rw [no_clock,r173Rotation_mul_comm U,r173Rotation_mul_one,
            r173Rotation_mul_comm U,r173Rotation_mul_one]
    simp only [lattice,push]
    rw [show j-1-1-1 = j-3 from by omega,show j+1+1+1 = j+3 from by omega]

theorem unchanged (x : H p) (j : Int) :
        cell p c (hit p c x) (3*j) = cell p c x (3*j) :=
    mix_off p c _ (turn_unit _) _ _ (by omega) (by omega)

theorem trigger (w : Nat) (x : H p) (n : Nat) (j : Int)
        (lo : -(w : Int) + 3*n ≤ 3*j) (hi : 3*j+3*n ≤ w) :
        cell p c (run p c w x n) (3*j) =
            ((cell p c x (3*(j-n))).1,(cell p c x (3*(j+n))).2) := by
    induction n generalizing j with
    | zero => rw [run,Int.natCast_zero,Int.sub_zero,Int.add_zero]
    | succ n ih =>
        rw [run,step,shift_read p c w _ (3*j) (by omega) (by omega),
            show 3*j-3 = 3*(j-1) from by omega,show 3*j+3 = 3*(j+1) from by omega,
            unchanged,unchanged,ih (j-1) (by omega) (by omega),ih (j+1) (by omega) (by omega)]
        dsimp only
        rw [show j-1-n = j-((n+1 : Nat):Int) from by omega,
            show j+1+n = j+((n+1 : Nat):Int) from by omega]

def coincidence (x : H p) (n : Nat) : F :=
    (cell p c x (-(3*(n : Int)))).1 * (cell p c x (3*n)).2

theorem drive (w : Nat) (x : H p) (n : Nat) (hn : 3*n ≤ w) :
        strength p c (run p c w x n) = coincidence p c x n := by
    have e := trigger p c w x n 0 (by omega) (by omega)
    rw [Int.mul_zero,Int.zero_sub,Int.zero_add,Int.mul_neg] at e
    unfold strength coincidence
    rw [e]

theorem miss_all (w : Nat) (x : H p) (n : Nat) (hw : 3*n ≤ w)
        (hm : ∀ i, i < n → coincidence p c x i = 𝟘) :
        run p c w x n = orbit p c w U U x (3*n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
        rw [run,step,quiet p c _ ((drive p c w x n (by omega)).trans (hm n (by omega))),
            ih (by omega) (fun i h => hm i (by omega)),show 3*(n+1) = 3*n+3 from by omega]
        rfl

def sq (x : F) := x*x
def EA (a : F) (X Y : C) := sq a + (sq X.1+sq Y.1)
def EB (b : F) (X Y : C) := sq b + (sq X.2+sq Y.2)
def JA (a : F) (X Y : C) := sq a + (sq X.1+ -sq Y.1)
def JB (b : F) (X Y : C) := -sq b + (sq X.2+ -sq Y.2)

theorem center_energy (J : Nat) (a b : F) (X Y : C) (ht : fits J 0) :
        B p (state p c J a b X Y 0) (state p c J a b X Y 0) =
        EA a X Y + EB b X Y := by
    have hu := pair_supported 2 a b X Y 0 (by unfold fits; constructor <;> omega)
    have h := same_packet p c J 2 _ (pair_supported J a b X Y 0 ht) hu
    unfold state
    rw [h,packet_pair p c 2 _ _ hu]
    change (X.2*X.2+Y.2*Y.2)+(X.1*X.1+Y.1*Y.1+
        (a*a+b*b+(𝟘*𝟘+𝟘*𝟘+(𝟘*𝟘+𝟘*𝟘+𝟘)))) = _
    unfold EA EB sq
    simp only [zero_mul,zero_add,add_zero,add_assoc,add_comm,add_left_comm]

theorem total_E (a b : F) (X Y z : C) (hz : G z) :
        EA a (M z X) (M z Y)+EB b (M z X) (M z Y) = EA a X Y + EB b X Y := by
    have h (x y : C) : EA a x y + EB b x y =
            (sq a + sq b) + (D x+D y) := by
        unfold EA EB sq r173RotationNorm
        simp only [add_assoc,add_left_comm]
    change D z = 𝟙 at hz
    rw [h,h,r173Rotation_norm_mul,r173Rotation_norm_mul,hz,one_mul,one_mul]

theorem total_J (a b : F) (X Y z : C) (hz : G z) :
        JA a (M z X) (M z Y)+JB b (M z X) (M z Y) = JA a X Y + JB b X Y := by
    have h (x y : C) : JA a x y + JB b x y =
            (sq a + -sq b) + (D x+ -D y) := by
        unfold JA JB sq r173RotationNorm
        simp only [neg_add,add_assoc,add_left_comm]
    change D z = 𝟙 at hz
    rw [h,h,r173Rotation_norm_mul,r173Rotation_norm_mul,hz,one_mul,one_mul]

def fromR (x : F) : C := (x,𝟘)
def fromL (y : F) : C := (𝟘,y)

theorem one_side (z : C) (hz : G z) (x : F) :
        sq (z.1*x) = sq x + -(sq z.2 * sq x) := by
    have h := congrArg (fun t => t * sq x) (show D z = 𝟙 from hz)
    change (z.1*z.1+z.2*z.2)*sq x = 𝟙*sq x at h
    rw [right_distrib,one_mul] at h
    unfold sq at *
    have e := congrArg (fun t => t + -(z.2*z.2*(x*x))) h
    rw [add_assoc,add_neg_cancel,add_zero] at e
    rw [mul_mul_mul_comm z.1,e]

theorem r_image (x : F) (z : C) : M z (fromR x) = (z.1*x,z.2*x) := by
    unfold fromR r173RotationMul
    dsimp only
    rw [mul_zero,mul_zero,neg_zero,add_zero,add_zero]

theorem l_image (y : F) (z : C) : M z (fromL y) = (-(z.2*y),z.1*y) := by
    unfold fromL r173RotationMul
    dsimp only
    rw [mul_zero,mul_zero,zero_add,zero_add]

def work (z : C) (x y : F) := sq z.2 * (sq y + -sq x)
def recoil (z : C) (x y : F) := sq z.2 * (sq x + sq y)

theorem exchange (a b x y : F) (z : C) (hz : G z) :
        EA a (M z (fromR x)) (M z (fromL y)) = EA a (fromR x) (fromL y) + work z x y ∧
        EB b (M z (fromR x)) (M z (fromL y)) = EB b (fromR x) (fromL y) + -work z x y ∧
        JA a (M z (fromR x)) (M z (fromL y)) = JA a (fromR x) (fromL y) + -recoil z x y ∧
        JB b (M z (fromR x)) (M z (fromL y)) = JB b (fromR x) (fromL y) + recoil z x y := by
    have d (k : F) : sq (z.2*k) = sq z.2 * sq k := mul_mul_mul_comm _ _ _ _
    have neg (k : F) : sq (-k) = sq k := neg_mul_neg _ _
    have z₀ : sq 𝟘 = 𝟘 := zero_mul _
    rw [r_image,l_image]
    unfold EA EB JA JB work recoil fromR fromL
    dsimp only
    simp only [one_side z hz,neg,d,z₀,left_distrib,mul_neg,neg_zero,neg_add,neg_neg,
        zero_add,add_assoc,add_comm,add_left_comm,and_self]

theorem pure_out (x y : F) : M (turn 𝟙) (fromR x) = fromL x ∧
        M (turn 𝟙) (fromL y) = fromR (-y) := by
    rw [turn_one,r_image,l_image]
    unfold quarter
    dsimp only
    rw [zero_mul,one_mul,one_mul,zero_mul]
    exact ⟨rfl,rfl⟩

theorem full_transfer (a b x y : F) (h : a*b = 𝟙) (m n J : Nat)
        (hi : 3*m+2 ≤ J) (ho : 3*n+2 ≤ J) :
        run p c (J+3) (state p c (J+3) a b (fromR x) (fromL y) (-(m : Int))) (m+(n+1)) =
            state p c (J+3) a b (fromL x) (fromR (-y)) ((n : Int)+1) := by
    rw [two_body p c J _ _ _ _ m n hi ho,h,(pure_out x y).1,(pure_out x y).2]

theorem constant_E (J : Nat) (a b : F) (X Y : C) (t : Int)
        (ht : fits J t) :
        B p (state p c (J+3) a b X Y (t+1)) (state p c (J+3) a b X Y (t+1)) =
            B p (state p c (J+3) a b X Y t) (state p c (J+3) a b X Y t) := by
    rw [← fly_fixed p c J a b X Y t ht,fly,
        orbit_pair p c (J+3) U U r173Rotation_one_unit r173Rotation_one_unit]

theorem state_energy (J : Nat) (a b : F) (X Y : C) (t : Int) (ht : fits J t) :
        B p (state p c (J+3) a b X Y t) (state p c (J+3) a b X Y t) =
        EA a X Y + EB b X Y := by
    have hc := center_energy p c (J+3) a b X Y (by unfold fits at *; constructor <;> omega)
    cases t with
    | ofNat n =>
        induction n with
        | zero => exact hc
        | succ n ih =>
            change fits J ((n: Int)+1) at ht
            have hn : fits J (Int.ofNat n) := by change fits J (n : Int); unfold fits at *; constructor <;> omega
            exact (constant_E p c J a b X Y _ hn).trans (ih hn)
    | negSucc n =>
        induction n with
        | zero =>
            have h := constant_E p c J a b X Y _ ht
            rw [show Int.negSucc 0 + 1 = 0 from by decide] at h
            exact h.symm.trans hc
        | succ n ih =>
            have h := constant_E p c J a b X Y _ ht
            rw [show Int.negSucc (n+1) + 1 = Int.negSucc n from by omega] at h
            exact h.symm.trans (ih (by unfold fits at *; constructor <;> omega))

def rightA (a : F) (X : C) := sq a + sq X.1
def leftA (Y : C) := sq Y.1
def rest2 (a : F) (X Y : C) := sq (EA a X Y) + -sq (JA a X Y)
def width (a : F) (X Y : C) (t : F) :=
    EA a X Y * (rightA a X * sq t + leftA Y * sq t) +
        -sq (rightA a X * t + leftA Y * (-t))

theorem marker_mass (a : F) (X Y : C) :
        rest2 a X Y = ((rightA a X + rightA a X) * (leftA Y + leftA Y)) := by
    let V := PE.var o
    let W := PE.var (s o)
    let Z := PE.var (s (s o))
    let P := V+(W+Z)
    let Q := V+(W+ -Z)
    let R := V+W
    exact polyCheck_sound (lookup [sq a,sq X.1,sq Y.1]) (show polyCheck
        ((P*P)+ -(Q*Q)) ((R+R)*(Z+Z)) = true from by decide +kernel)

theorem marker_width (a : F) (X Y : C) (t : F) :
        width a X Y t = rest2 a X Y * sq t := by
    have h : EA a X Y = rightA a X + leftA Y := (add_assoc _ _ _).symm
    rw [width,h,marker_mass]
    let V := PE.var o
    let W := PE.var (s o)
    let Z := PE.var (s (s o))
    let K := V*Z+W*(-Z)
    exact polyCheck_sound (lookup [rightA a X,leftA Y,t]) (show polyCheck
        ((V+W)*(V*(Z*Z)+W*(Z*Z))+ -(K*K)) (((V+V)*(W+W))*(Z*Z)) = true from by decide +kernel)

theorem incident_mass (a x y : F) : rest2 a (fromR x) (fromL y) = 𝟘 := by
    rw [marker_mass]
    change _ * (𝟘 * (𝟘:F) + 𝟘*𝟘) = 𝟘
    rw [zero_mul,zero_add,mul_zero]

theorem twice_pos {k : F} (h : 𝟘 < k) : 𝟘 < k+k := by
    have e := TreeR.add_lt_add_right k h
    rw [zero_add] at e
    exact TreeR.lt_trans h e

theorem reach_pos {k : F} (h : 𝟘 < k) : 𝟘 < (turn k).2 := by
    have hh := TreeR.add_le_add_right 𝟙 (c109_mul_self_nonneg k)
    rw [zero_add,add_comm (k*k)] at hh
    have hd : 𝟘 < denominator k := TreeR.lt_of_lt_of_le TreeR.zero_lt_one hh
    have hr : 𝟘 < recip k := c109_pos_of_mul_pos hd (by rw [mul_comm,recip_spec]; exact TreeR.zero_lt_one)
    exact TreeR.mul_pos (twice_pos h) hr

theorem created_mass (a b x y : F) (ha : 𝟘 < a) (hb : 𝟘 < b) (hy : 𝟘 < y) :
        𝟘 < rest2 a (M (turn (a*b)) (fromR x)) (M (turn (a*b)) (fromL y)) := by
    have h : 𝟘 < (turn (a*b)).2*y := TreeR.mul_pos (reach_pos (TreeR.mul_pos ha hb)) hy
    rw [marker_mass,r_image,l_image]
    have aux (u : F) : 𝟘 < sq a + sq u := by
        have h₀ := TreeR.add_le_add_right (sq a) (c109_mul_self_nonneg u)
        rw [zero_add,add_comm (u*u)] at h₀
        exact TreeR.lt_of_lt_of_le (TreeR.mul_pos ha ha) h₀
    apply TreeR.mul_pos
    · exact twice_pos (aux _)
    · apply twice_pos
      unfold leftA sq
      dsimp only
      rw [neg_mul_neg]
      exact TreeR.mul_pos h h

local notation "plus" => omegaHaarCompletion_add

theorem joint_change (x : H p) (h : strength p c x = 𝟙) (hx : rtag p c x = U) :
        hit p c x ≠ x := by
    intro e
    have r := congrArg (rtag p c) e
    rw [hit,read_r p c _ (turn_unit _),h,turn_one,hx,r173Rotation_mul_one] at r
    have he : (𝟘:F) = 𝟙 := congrArg Prod.fst r
    have hk : (𝟘:F) < 𝟙 := TreeR.zero_lt_one
    rw [he] at hk
    exact TreeR.lt_irrefl _ hk

theorem nonadditive :
        ∃ x y : H p, hit p c x = x ∧ hit p c y = y ∧
            hit p c (plus p x y) ≠ plus p (hit p c x) (hit p c y) := by
    let x := state p c 2 𝟙 𝟘 U czero 0
    let y := state p c 2 𝟘 𝟙 czero quarter 0
    have h : fits 2 0 := by unfold fits; constructor <;> omega
    have hx : hit p c x = x := by
        apply quiet
        rw [show strength p c x = 𝟙*𝟘 from (on_center p c 2 _ _ _ _ h).1,one_mul]
    have hy : hit p c y = y := by
        apply quiet
        rw [show strength p c y = 𝟘*𝟙 from (on_center p c 2 _ _ _ _ h).1,zero_mul]
    have h₀ : strength p c (plus p x y) = 𝟙 := by
        unfold strength x y
        rw [read_add,state_read p c 2 _ _ _ _ 0 h,state_read p c 2 _ _ _ _ 0 h]
        change (𝟙+𝟘)*(𝟘+(𝟙:F)) = 𝟙
        rw [add_zero,zero_add,one_mul]
    have hr : rtag p c (plus p x y) = U := by
        unfold rtag x y
        rw [read_add,read_add,state_read p c 2 _ _ _ _ 0 h,state_read p c 2 _ _ _ _ 0 h]
        change ((𝟙:F)+𝟘, (𝟘:F)+𝟘) = U
        rw [add_zero,zero_add]
        rfl
    refine ⟨x,y,hx,hy,?_⟩
    rw [hx,hy]
    exact joint_change p c _ h₀ hr

theorem single_no_linear_effect (op : H p → H p)
        (additive : ∀ x y, op (plus p x y) = plus p (op x) (op y))
        (x y : H p) (hx : op x = x) (hy : op y = y) :
        op (plus p x y) = plus p x y := by
    rw [additive,hx,hy]

def streams (x : H p) (j : Int) : C × C :=
    (((cell p c x (3*j+1)).1,(cell p c x (3*j+2)).1),
     ((cell p c x (-(3*j)+1)).2,(cell p c x (-(3*j)+2)).2))

def spin (z : C) (t : C × C) := (M z t.1,M z t.2)

theorem port (x : H p) : streams p c x 0 = (rtag p c x,ltag p c x) := by
    unfold streams
    rw [Int.mul_zero,Int.neg_zero,Int.zero_add,Int.zero_add]
    rfl

theorem pass (x : H p) (j : Int) (hj : j ≠ 0) :
        streams p c (hit p c x) j = streams p c x j := by
    unfold streams hit
    rw [mix_off p c _ (turn_unit _) _ (3*j+1) (by omega) (by omega),
        mix_off p c _ (turn_unit _) _ (3*j+2) (by omega) (by omega),
        mix_off p c _ (turn_unit _) _ (-(3*j)+1) (by omega) (by omega),
        mix_off p c _ (turn_unit _) _ (-(3*j)+2) (by omega) (by omega)]

def room (w : Nat) (j : Int) : Prop := 3*j+5 ≤ w ∧ -(3*j)+5 ≤ w

theorem flight (w : Nat) (x : H p) (j : Int) (hj : room w j) :
        streams p c (fly p c w x) j = streams p c x (j-1) := by
    unfold room at hj
    unfold streams
    rw [shift_read p c w _ (3*j+1) (by omega) (by omega),
        shift_read p c w _ (3*j+2) (by omega) (by omega),
        shift_read p c w _ (-(3*j)+1) (by omega) (by omega),
        shift_read p c w _ (-(3*j)+2) (by omega) (by omega)]
    dsimp only
    rw [show 3*j+1-3=3*(j-1)+1 from by omega,
        show 3*j+2-3=3*(j-1)+2 from by omega,
        show -(3*j)+1+3= -(3*(j-1))+1 from by omega,
        show -(3*j)+2+3= -(3*(j-1))+2 from by omega]

theorem passthrough (w : Nat) (x : H p) (j : Int) (hj : room w j) (hn : j ≠ 1) :
        streams p c (step p c w x) j = streams p c x (j-1) := by
    rw [step,flight p c w _ j hj,pass p c x _ (by omega)]

theorem incident_stream (w : Nat) (x : H p) (n : Nat) (j : Int)
        (hj : j ≤ 0) (hw : -3*j+3*n+5 ≤ w) :
        streams p c (run p c w x n) j = streams p c x (j-n) := by
    induction n generalizing j with
    | zero => rw [run,Int.natCast_zero,Int.sub_zero]
    | succ n ih =>
        rw [run,passthrough p c w _ j (by unfold room; constructor <;> omega) (by omega),
            ih (j-1) (by omega) (by omega),
            show j-1-n = j-((n+1 : Nat):Int) from by omega]

theorem departing_stream (w : Nat) (x : H p) (n : Nat) (hw : 3*(n+1)+5 ≤ w) :
        streams p c (run p c w x (n+1)) ((n:Int)+1) =
            spin (turn (strength p c x)) (streams p c x 0) := by
    induction n with
    | zero =>
        rw [run,run,step,flight p c w _ _ (by unfold room; constructor <;> omega),
            show (↑(0:Nat):Int)+1-1=0 from by omega,port,port,hit,
            read_r p c _ (turn_unit _),read_l p c _ (turn_unit _)]
        rfl
    | succ n ih =>
        rw [run,passthrough p c w _ _ (by unfold room; constructor <;> omega) (by omega),
            show (↑(n+1:Nat):Int)+1-1 = (n:Int)+1 from by omega,ih (by omega)]

theorem stream_scattering (w : Nat) (x : H p) (m n : Nat)
        (hi : 3*m+5 ≤ w) (ho : 3*(n+1)+5 ≤ w) :
        streams p c (run p c w x (m+(n+1))) ((n:Int)+1) =
            spin (turn (coincidence p c x m)) (streams p c x (-(m:Int))) := by
    rw [run_add,departing_stream p c w _ n ho,drive p c w _ m (by omega),
        incident_stream p c w x m 0 (by omega) (by omega),Int.zero_sub]

theorem phase_flip (k : F) : turn (-k) = I (turn k) := by
    have h := recip_spec (-k)
    rw [denominator,neg_mul_neg] at h
    have i : recip (-k) = recip k := TreeR.inv_unique h (recip_spec k)
    unfold turn r173RotationInv
    dsimp only
    rw [i,neg_mul_neg,← neg_add,neg_mul]

theorem sign_blind (k x y : F) :
        work (turn (-k)) x y = work (turn k) x y ∧
        recoil (turn (-k)) x y = recoil (turn k) x y := by
    rw [phase_flip]
    unfold work recoil sq r173RotationInv
    dsimp only
    rw [neg_mul_neg]
    exact ⟨rfl,rfl⟩

theorem reflected_factor (k v : F) (hk : k*v = 𝟙) :
        (turn k).2 = (turn v).2 ∧ (turn k).1 = -(turn v).1 := by
    have kk : k*k*(v*v) = 𝟙 := by rw [mul_mul_mul_comm k k v,hk,one_mul]
    have de : denominator k * (v*v) = denominator v := by
        unfold denominator
        rw [right_distrib,kk,one_mul,add_comm]
    have i : recip k = v*v*recip v :=
        TreeR.inv_unique (recip_spec k) (by rw [← mul_assoc,de,recip_spec])
    unfold turn
    dsimp only
    rw [i,← mul_assoc (k+k),← mul_assoc (𝟙+ -(k*k)),right_distrib k k,
        ← mul_assoc k v,hk,one_mul,right_distrib 𝟙 (- (k*k)),one_mul,neg_mul,kk]
    constructor
    · rfl
    · rw [← neg_mul,neg_add,neg_neg,add_comm]

theorem split_fraction (k : F) : sq (turn k).2 + sq (turn k).1 = 𝟙 := by
    rw [add_comm]
    exact turn_unit k

theorem width_growth (a b x y t : F) (ha : 𝟘 < a) (hb : 𝟘 < b) (hy : 𝟘 < y) (ht : 𝟘 < t) :
        𝟘 < width a (M (turn (a*b)) (fromR x)) (M (turn (a*b)) (fromL y)) t := by
    rw [marker_width]
    exact TreeR.mul_pos (created_mass a b x y ha hb hy) (TreeR.mul_pos ht ht)


theorem drive_sine (k : F) : (turn k).2 * denominator k = k+k := by
    change (k+k) * recip k * denominator k = k+k
    rw [mul_assoc,mul_comm (recip k),recip_spec,mul_one]

theorem budget_identity (a b : F) :
        sq (turn (a*b)).2 + (sq (a*b*(turn (a*b)).2) +
         (sq (a + -((turn (a*b)).2*b)) + sq ((turn (a*b)).1*b))) = sq a + sq b := by
    let x := PE.var o
    let y := PE.var (s o)
    let u := PE.var (s (s o))
    let v := PE.var (s (s (s o)))
    let z := turn (a*b)
    let r := x+ -(v*y)
    let k := x*y
    have e : sq z.2+(sq (a*b*z.2)+(sq (a+ -(z.2*b))+sq (z.1*b))) =
            (sq a+D z*sq b)+(z.2*denominator (a*b)+ -(a*b+a*b))*z.2 :=
        polyCheck_sound (lookup [a,b,z.1,z.2]) (show polyCheck
            (v*v+(k*v*(k*v)+(r*r+u*y*(u*y))))
            ((x*x+(u*u+v*v)*(y*y))+(v*(PE.one+k*k)+ -(k+k))*v) = true from by decide +kernel)
    have h : D z = 𝟙 := turn_unit _
    have hv : z.2 * denominator (a*b) = a*b+a*b := drive_sine _
    rw [h,hv,one_mul,add_neg_cancel,zero_mul,add_zero] at e
    exact e

theorem drive_budget (a b : F) :
        sq (turn (a*b)).2 ≤ sq a + sq b := by
    have h : 𝟘 ≤ sq (a*b*(turn (a*b)).2) +
            (sq (a + -((turn (a*b)).2*b)) + sq ((turn (a*b)).1*b)) :=
        c109_add_nonneg (c109_mul_self_nonneg _)
            (c109_add_nonneg (c109_mul_self_nonneg _) (c109_mul_self_nonneg _))
    have hh := TreeR.add_le_add_right (sq (turn (a*b)).2) h
    rw [zero_add,add_comm _ (sq (turn (a*b)).2),budget_identity] at hh
    exact hh

end CNNA.Contact
