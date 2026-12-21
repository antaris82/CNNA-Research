import SixArm
import JointStep

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent CNNA.SixArm
namespace CNNA.OmegaCell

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

def label : Int → Nat
    | .ofNat n => 2*n
    | .negSucc n => 2*n+1

def address (j : Int) : TreeN := List.replicate (label j) UnitChild.only

theorem address_inj {i j : Int} (h : address i = address j) : i = j := by
    have e := congrArg List.length h
    simp only [address,List.length_replicate] at e
    cases i <;> cases j <;> simp only [label] at e <;> first | omega | congr 1 <;> omega

variable (p : N) (c : Site)
local notation "g" => c.g.first

def right (j : Int) : H p := mode p g c.k (address j)
def left (j : Int) : H p := mode p g c.l (address j)

theorem right_self (j : Int) : B p (right p c j) (right p c j) = 𝟙 :=
    (ff_buffer_arm_gram p c.g.first.node c.g.first.arity c.k).1 _

theorem left_self (j : Int) : B p (left p c j) (left p c j) = 𝟙 :=
    (ff_buffer_arm_gram p c.g.first.node c.g.first.arity c.l).1 _

theorem right_off {i j : Int} (h : i ≠ j) : B p (right p c i) (right p c j) = 𝟘 :=
    (ff_buffer_arm_gram p c.g.first.node c.g.first.arity c.k).2 _ _ (fun e => h (address_inj e))

theorem left_off {i j : Int} (h : i ≠ j) : B p (left p c i) (left p c j) = 𝟘 :=
    (ff_buffer_arm_gram p c.g.first.node c.g.first.arity c.l).2 _ _ (fun e => h (address_inj e))

theorem rl (i j : Int) : B p (right p c i) (left p c j) = 𝟘 :=
    ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.k c.l (fun e => c.sep (congrArg Child.idx e)) _ _

theorem lr (i j : Int) : B p (left p c i) (right p c j) = 𝟘 :=
    (omegaHaarCompletion_pair_comm _ _ _).trans (rl p c _ _)

theorem frame (i j : Int) : r170OrthonormalFrame p (right p c i) (left p c j) :=
    ⟨right_self p c i,left_self p c j,lr p c j i⟩

def probe (d : Int) (x : H p) (j : Int) : C := (B p x (right p c j),B p x (left p c (j+d)))
def gate (d : Int) (z : C) (j : Int) : H p → H p := A p (right p c j) (left p c (j+d)) z

theorem gate_pair (d : Int) (z : C) (hz : G z) (j : Int) (x y : H p) :
        B p (gate p c d z j x) (gate p c d z j y) = B p x y :=
    r174AmbientRotation_pair p _ _ x y (frame p c j (j+d)) z hz

theorem gate_same (d : Int) (z : C) (j : Int) (x : H p) :
        probe p c d (gate p c d z j x) j = M z (probe p c d x j) :=
    r174AmbientRotation_coord p _ _ x (frame p c j (j+d)) z

theorem gate_off (d : Int) (z : C) (hz : G z) {i j : Int} (h : i ≠ j) (x : H p) :
        probe p c d (gate p c d z j x) i = probe p c d x i := by
    have hr := gate_pair p c d z hz j x (right p c i)
    have hl := gate_pair p c d z hz j x (left p c (i+d))
    unfold gate at hr hl
    rw [r174AmbientRotation_fixed_of_orthogonal p _ _ _ z (right_off p c h) (rl p c i (j+d))] at hr
    rw [r174AmbientRotation_fixed_of_orthogonal p _ _ _ z (lr p c (i+d) j)
        (left_off p c (show i+d ≠ j+d from by omega))] at hl
    exact Prod.ext hr hl

def layer (d : Int) (z : C) : List Int → H p → H p
    | [], x => x
    | j::js, x => gate p c d z j (layer d z js x)

theorem layer_pair (d : Int) (z : C) (hz : G z) (L : List Int) (x y : H p) :
        B p (layer p c d z L x) (layer p c d z L y) = B p x y := by
    induction L with
    | nil => rfl
    | cons j js ih => rw [layer,layer,gate_pair p c d z hz,ih]

theorem layer_off (d : Int) (z : C) (hz : G z) (L : List Int) (x : H p) (i : Int) (hi : i ∉ L) :
        probe p c d (layer p c d z L x) i = probe p c d x i := by
    induction L with
    | nil => rfl
    | cons j js ih =>
        rw [layer,gate_off p c d z hz (show i ≠ j from fun e => hi (List.mem_cons.mpr (.inl e)))]
        exact ih (fun e => hi (List.mem_cons.mpr (.inr e)))

theorem layer_on (d : Int) (z : C) (hz : G z) (L : List Int) (hL : L.Nodup) (x : H p) (i : Int)
        (hi : i ∈ L) : probe p c d (layer p c d z L x) i = M z (probe p c d x i) := by
    induction L with
    | nil => exact False.elim (List.not_mem_nil hi)
    | cons j js ih =>
        obtain ⟨h₁,h₂⟩ := List.nodup_cons.mp hL
        rw [layer]
        by_cases ij : i = j
        · subst j
          rw [gate_same,layer_off p c d z hz js x i h₁]
        · rw [gate_off p c d z hz ij]
          exact ih h₂ ((List.mem_cons.mp hi).resolve_left ij)

def unlayer (d : Int) (z : C) : List Int → H p → H p
    | [], x => x
    | j::js, x => unlayer d z js (gate p c d (I z) j x)

theorem undo (d : Int) (z : C) (hz : G z) (L : List Int) (x : H p) :
        unlayer p c d z L (layer p c d z L x) = x := by
    induction L with
    | nil => rfl
    | cons j js ih =>
        rw [layer,unlayer]
        have h (y : H p) : gate p c d (I z) j (gate p c d z j y) = y :=
            r174AmbientRotation_inverse p _ _ _ (frame p c j (j+d)) z hz
        rw [h,ih]

theorem redo (d : Int) (z : C) (hz : G z) (L : List Int) (x : H p) :
        layer p c d z L (unlayer p c d z L x) = x := by
    induction L generalizing x with
    | nil => rfl
    | cons j js ih =>
        rw [layer,unlayer,ih]
        unfold gate
        rw [r174AmbientRotation_comp p _ _ x (frame p c j (j+d)),r173Rotation_mul_inv z hz,
            r174AmbientRotation_one]

def prefixN : Nat → List Nat
    | 0 => []
    | n+1 => n::prefixN n

theorem mem_prefix {i n : Nat} : i ∈ prefixN n ↔ i < n := by
    induction n with
    | zero =>
        constructor
        · intro e; exact False.elim (List.not_mem_nil e)
        · intro e; exact False.elim (Nat.not_lt_zero i e)
    | succ n ih =>
        rw [prefixN,List.mem_cons,ih,Nat.lt_succ_iff_lt_or_eq,or_comm]

theorem nodup_prefix (n : Nat) : (prefixN n).Nodup := by
    induction n with
    | zero => exact List.Pairwise.nil
    | succ n ih =>
        rw [prefixN,List.nodup_cons]
        exact ⟨fun h => Nat.lt_irrefl n (mem_prefix.mp h),ih⟩

def window (w : Nat) : List Int := (prefixN (2*w+1)).map (fun i : Nat => (i : Int) - w)

theorem nodup (w : Nat) : (window w).Nodup := by
    unfold window List.Nodup
    rw [List.pairwise_map]
    apply List.Pairwise.imp _ (nodup_prefix _)
    intro i j h
    change (i : Int) - w ≠ (j : Int) - w
    omega

theorem member {j : Int} {w : Nat} (lo : -(w : Int) ≤ j) (hi : j ≤ (w : Int)) :
        j ∈ window w := by
    apply List.mem_map.mpr
    refine ⟨(j+w).toNat,mem_prefix.mpr ?_,?_⟩ <;> omega

def quarter : C := (𝟘,𝟙)
theorem quarter_unit : G quarter := by
    change (𝟘 : F)*𝟘+𝟙*𝟙 = 𝟙
    rw [zero_mul,zero_add,one_mul]

def coin (b : TreeN) : C := I (JointStep.rotor b)
theorem coin_unit (b : TreeN) : G (coin b) :=
    r173Rotation_inv_unit _ (JointStep.rotor_unit b)

def firstTurn (z : C) := M quarter z
def lastTurn (v : C) := M v (I quarter)

theorem first_unit {z : C} (hz : G z) : G (firstTurn z) :=
    r173Rotation_mul_unit _ _ quarter_unit hz

theorem last_unit {v : C} (hv : G v) : G (lastTurn v) :=
    r173Rotation_mul_unit _ _ hv (r173Rotation_inv_unit _ quarter_unit)

theorem right_fst (z x : C) : (M (firstTurn z) x).1 = -(M z x).2 := by
    rw [firstTurn,r173Rotation_mul_assoc]
    change 𝟘*(M z x).1+ -(𝟙*(M z x).2) = _
    rw [zero_mul,one_mul,zero_add]

theorem left_snd (z x : C) : (M (firstTurn z) x).2 = (M z x).1 := by
    rw [firstTurn,r173Rotation_mul_assoc]
    change 𝟙*(M z x).1+𝟘*(M z x).2 = _
    rw [zero_mul,one_mul,add_zero]

theorem last_read (v : C) (x y : F) : M (lastTurn v) (-y,x) = M v (x,y) := by
    rw [lastTurn,r173Rotation_mul_assoc]
    apply congrArg (M v)
    change (𝟘* -y+ -(-𝟙*x), -𝟙* -y+𝟘*x) = _
    rw [zero_mul,zero_mul,zero_add,neg_mul,one_mul,neg_neg,neg_mul,one_mul,neg_neg,add_zero]

def cell (x : H p) (j : Int) : C := probe p c 0 x j
def firstLayer (w : Nat) (z : C) : H p → H p :=
    layer p c 0 (firstTurn z) (window w)
def word (w : Nat) (z v : C) (x : H p) : H p :=
    layer p c (-1) (lastTurn v) (window w) (firstLayer p c w z x)
def backWord (w : Nat) (z v : C) (x : H p) : H p :=
    unlayer p c 0 (firstTurn z) (window w) (unlayer p c (-1) (lastTurn v) (window w) x)

theorem word_pair (w : Nat) (z v : C) (hz : G z) (hv : G v) (x y : H p) :
        B p (word p c w z v x) (word p c w z v y) = B p x y := by
    unfold word firstLayer
    rw [layer_pair p c _ _ (last_unit hv),layer_pair p c _ _ (first_unit hz)]

theorem word_inverse (w : Nat) (z v : C) (hz : G z) (hv : G v) (x : H p) :
        backWord p c w z v (word p c w z v x) = x ∧ word p c w z v (backWord p c w z v x) = x := by
    unfold word backWord firstLayer
    constructor
    · rw [undo p c _ _ (last_unit hv),undo p c _ _ (first_unit hz)]
    · rw [redo p c _ _ (first_unit hz),redo p c _ _ (last_unit hv)]

abbrev Profile := Int → C

def channels (z v : C) (f : Profile) (j : Int) : C :=
    M v ((M z (f (j-1))).1,(M z (f j)).2)

def evolve (z v : C) (f : Profile) (j : Int) : C :=
    ((channels z v f j).1,(channels z v f (j+1)).2)

theorem no_clock (z : C) (f : Profile) (j : Int) :
        evolve z U f j = ((M z (f (j-1))).1,(M z (f (j+1))).2) := by
    have hh (t : C) : M U t = t := by rw [r173Rotation_mul_comm,r173Rotation_mul_one]
    rw [evolve,channels,channels,hh,hh]

theorem bond (w : Nat) (z v : C) (hz : G z) (hv : G v) (x : H p) (j : Int)
        (hj : j ∈ window w) (hm : j-1 ∈ window w) :
        probe p c (-1) (word p c w z v x) j = channels z v (cell p c x) j := by
    rw [word,layer_on p c _ _ (last_unit hv) _ (nodup w) _ _ hj]
    have first (i : Int) (hi : i ∈ window w) :
            cell p c (firstLayer p c w z x) i = M (firstTurn z) (cell p c x i) :=
        layer_on p c _ _ (first_unit hz) _ (nodup w) _ _ hi
    have h : probe p c (-1) (firstLayer p c w z x) j =
            ((cell p c (firstLayer p c w z x) j).1,
             (cell p c (firstLayer p c w z x) (j-1)).2) := by
        unfold cell probe
        dsimp only
        rw [Int.add_zero,show j + -1 = j-1 from by omega]
    rw [h,first j hj,first (j-1) hm,right_fst,left_snd,last_read]
    rfl

theorem interior (w : Nat) (z v : C) (hz : G z) (hv : G v) (x : H p) (j : Int)
        (lo : -(w : Int) < j) (hi : j < (w : Int)) :
        cell p c (word p c w z v x) j = evolve z v (cell p c x) j := by
    have atJ := bond p c w z v hz hv x j (member (by omega) (by omega))
        (member (by omega) (by omega))
    have atS := bond p c w z v hz hv x (j+1) (member (by omega) (by omega))
        (member (by omega) (by omega))
    apply Prod.ext
    · have h := congrArg Prod.fst atJ
      exact h
    · have h := congrArg Prod.snd atS
      change B p (word p c w z v x) (left p c (j+1+ -1)) = _ at h
      rw [show j+1+ -1 = j+0 from by omega] at h
      exact h

def orbit (w : Nat) (z v : C) (x : H p) : Nat → H p
    | 0 => x
    | n+1 => word p c w z v (orbit w z v x n)

def lattice (z v : C) (f : Profile) : Nat → Profile
    | 0 => f
    | n+1 => evolve z v (lattice z v f n)

theorem local_step (z v : C) (f h : Profile) (j : Int)
        (hm : f (j-1) = h (j-1)) (hj : f j = h j) (hs : f (j+1) = h (j+1)) :
        evolve z v f j = evolve z v h j := by
    unfold evolve channels
    rw [show j+1-1 = j from by omega,hm,hj,hs]

theorem cone (w : Nat) (z v : C) (hz : G z) (hv : G v) (x : H p) (n : Nat) (j : Int)
        (lo : -(w : Int) + n ≤ j) (hi : j + n ≤ (w : Int)) :
        cell p c (orbit p c w z v x n) j = lattice z v (cell p c x) n j := by
    induction n generalizing j with
    | zero => rfl
    | succ n ih =>
        rw [orbit,lattice,interior p c w z v hz hv _ _ (by omega) (by omega)]
        exact local_step z v _ _ j (ih (j-1) (by omega) (by omega)) (ih j (by omega) (by omega))
            (ih (j+1) (by omega) (by omega))

theorem common_window (J T : Nat) (z v : C) (hz : G z) (hv : G v) (x : H p)
        (n : Nat) (hn : n ≤ T) (j : Int) (lo : -(J : Int) ≤ j) (hi : j ≤ (J : Int)) :
        cell p c (orbit p c (J+T) z v x n) j = lattice z v (cell p c x) n j :=
    cone p c _ z v hz hv x n j (by omega) (by omega)

theorem native_step (J T : Nat) (b : TreeN) (x : H p)
        (n : Nat) (hn : n < T) (j : Int) (lo : -(J : Int) ≤ j) (hi : j ≤ (J : Int)) :
        cell p c (orbit p c (J+T) (coin b) U x (n+1)) j =
            ((M (coin b) (lattice (coin b) U (cell p c x) n (j-1))).1,
             (M (coin b) (lattice (coin b) U (cell p c x) n (j+1))).2) := by
    rw [common_window p c J T _ _ (coin_unit b) r173Rotation_one_unit x _ hn j lo hi,lattice,no_clock]

theorem orbit_pair (w : Nat) (z v : C) (hz : G z) (hv : G v) (x y : H p) (n : Nat) :
        B p (orbit p c w z v x n) (orbit p c w z v y n) = B p x y := by
    induction n with
    | zero => rfl
    | succ n ih => rw [orbit,orbit,word_pair p c w z v hz hv,ih]

open CNNA.PaperFNativeSampling

def supported (J : Nat) (f : Profile) : Prop :=
    ∀ j : Int, j < -(J : Int) ∨ (J : Int) < j → f j = czero

theorem finite_speed (z v : C) (f : Profile) (J : Nat) (hf : supported J f) :
        supported (J+1) (evolve z v f) := by
    intro j h
    unfold evolve channels
    rw [hf (j-1) (by omega),hf j (by omega),hf (j+1-1) (by omega),hf (j+1) (by omega),
        cmul_zero]
    change ((M v czero).1,(M v czero).2) = czero
    rw [cmul_zero]

theorem mem_or_out (i : Int) (L : List Int) : i ∈ L ∨ i ∉ L := by
    induction L with
    | nil => exact .inr List.not_mem_nil
    | cons j js ih =>
        by_cases ij : i = j
        · exact .inl (List.mem_cons.mpr (.inl ij))
        · cases ih with
          | inl h => exact .inl (List.mem_cons.mpr (.inr h))
          | inr h => exact .inr (fun e => h ((List.mem_cons.mp e).resolve_left ij))

theorem bond_blank (w : Nat) (z v : C) (hz : G z) (hv : G v) (x : H p) (j : Int)
        (hj : cell p c x j = czero) (hm : cell p c x (j-1) = czero) :
        probe p c (-1) (word p c w z v x) j = channels z v (cell p c x) j := by
    have first (i : Int) (hi : cell p c x i = czero) :
            cell p c (firstLayer p c w z x) i = czero := by
        rcases mem_or_out i (window w) with he|he
        · have e := layer_on p c 0 _ (first_unit hz) _ (nodup w) x i he
          change cell p c (firstLayer p c w z x) i = M (firstTurn z) (cell p c x i) at e
          rw [e,hi,cmul_zero]
        · exact (layer_off p c 0 _ (first_unit hz) _ x i he).trans hi
    have hh : probe p c (-1) (firstLayer p c w z x) j = czero := by
        apply Prod.ext
        · have e := congrArg Prod.fst (first j hj)
          exact e
        · have e := congrArg Prod.snd (first (j-1) hm)
          change B p (firstLayer p c w z x) (left p c (j-1+0)) = _ at e
          rw [show j-1+0 = j+ -1 from by omega] at e
          exact e
    rw [word,channels,hj,hm,cmul_zero]
    change _ = M v czero
    rw [cmul_zero]
    rcases mem_or_out j (window w) with he|he
    · rw [layer_on p c _ _ (last_unit hv) _ (nodup w) _ _ he,hh,cmul_zero]
    · rw [layer_off p c _ _ (last_unit hv) _ _ _ he,hh]

theorem whole_bond (w J : Nat) (hw : J < w) (z v : C) (hz : G z) (hv : G v) (x : H p)
        (hs : supported J (cell p c x)) (j : Int) :
        probe p c (-1) (word p c w z v x) j = channels z v (cell p c x) j := by
    by_cases lo : -(w : Int) < j
    · by_cases hi : j ≤ (w : Int)
      · exact bond p c w z v hz hv x j (member (by omega) hi) (member (by omega) (by omega))
      · exact bond_blank p c w z v hz hv x j (hs j (.inr (by omega))) (hs (j-1) (.inr (by omega)))
    · exact bond_blank p c w z v hz hv x j (hs j (.inl (by omega))) (hs (j-1) (.inl (by omega)))

theorem whole_step (w J : Nat) (hw : J < w) (z v : C) (hz : G z) (hv : G v) (x : H p)
        (hs : supported J (cell p c x)) :
        cell p c (word p c w z v x) = evolve z v (cell p c x) := by
    funext j
    have h := whole_bond p c w J hw z v hz hv x hs
    apply Prod.ext
    · have r := congrArg Prod.fst (h j)
      exact r
    · have l := congrArg Prod.snd (h (j+1))
      change B p (word p c w z v x) (left p c (j+1+ -1)) = _ at l
      rw [show j+1+ -1 = j+0 from by omega] at l
      exact l

theorem whole_orbit (J T : Nat) (z v : C) (hz : G z) (hv : G v) (x : H p)
        (hs : supported J (cell p c x)) (n : Nat) (hn : n ≤ T) :
        cell p c (orbit p c (J+T) z v x n) = lattice z v (cell p c x) n ∧
        supported (J+n) (cell p c (orbit p c (J+T) z v x n)) := by
    induction n with
    | zero => exact ⟨rfl,hs⟩
    | succ n ih =>
        obtain ⟨he,hf⟩ := ih (by omega)
        rw [orbit,whole_step p c _ _ (by omega) z v hz hv _ hf]
        exact ⟨congrArg (evolve z v) he,finite_speed _ _ _ _ hf⟩

local notation "Z" => omegaHaarCompletion_zero
local notation "plus" => omegaHaarCompletion_add

def atom (j : Int) (z : C) : H p := r169Frame p (right p c j) (left p c j) z.1 z.2

def inject (f : Profile) : List Int → H p
    | [] => Z p
    | j::js => plus p (atom p c j (f j)) (inject f js)

def packet (J : Nat) (f : Profile) := inject p c f (window J)

theorem read_zero (i : Int) : cell p c (Z p) i = czero :=
    Prod.ext (omegaHaarCompletion_pair_zero_left _ _) (omegaHaarCompletion_pair_zero_left _ _)

theorem read_add (x y : H p) (j : Int) :
        cell p c (plus p x y) j = cadd (cell p c x j) (cell p c y j) :=
    Prod.ext (omegaHaarCompletion_pair_add_left _ _ _ _) (omegaHaarCompletion_pair_add_left _ _ _ _)

theorem atom_same (j : Int) (z : C) : cell p c (atom p c j z) j = z := by
    obtain ⟨h₁,h₂⟩ := r174Frame_coord p _ _ (frame p c j j) z.1 z.2
    unfold cell probe
    rw [Int.add_zero]
    exact Prod.ext h₁ h₂

theorem atom_off (j : Int) (z : C) (i : Int) (h : i ≠ j) : cell p c (atom p c j z) i = czero := by
    unfold cell probe atom r169Frame
    rw [Int.add_zero]
    simp only [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,right_off p c h.symm,
        left_off p c h.symm,rl,lr,mul_zero,zero_add]
    rfl

theorem add_zero_c (z : C) : cadd z czero = z := by
    change (z.1+𝟘,z.2+𝟘) = z
    rw [add_zero,add_zero]

theorem zero_add_c (z : C) : cadd czero z = z := by
    change (𝟘+z.1,𝟘+z.2) = z
    rw [zero_add,zero_add]

theorem inject_away (f : Profile) (L : List Int) (i : Int) (hi : i ∉ L) :
        cell p c (inject p c f L) i = czero := by
    induction L with
    | nil => exact read_zero p c i
    | cons j js ih =>
        rw [inject,read_add,atom_off _ _ _ _ _ (show i ≠ j from fun e => hi (List.mem_cons.mpr (.inl e))),
            zero_add_c]
        exact ih (fun h => hi (List.mem_cons.mpr (.inr h)))

theorem inject_seen (f : Profile) (L : List Int) (hL : L.Nodup) (i : Int) (hi : i ∈ L) :
        cell p c (inject p c f L) i = f i := by
    induction L with
    | nil => exact False.elim (List.not_mem_nil hi)
    | cons j js ih =>
        obtain ⟨h₁,h₂⟩ := List.nodup_cons.mp hL
        rw [inject,read_add]
        by_cases ij : i = j
        · subst j
          rw [atom_same,inject_away _ _ _ _ _ h₁,add_zero_c]
        · rw [atom_off _ _ _ _ _ ij,zero_add_c]
          exact ih h₂ ((List.mem_cons.mp hi).resolve_left ij)

theorem packet_read (J : Nat) (f : Profile) (hf : supported J f) :
        cell p c (packet p c J f) = f := by
    funext j
    rcases mem_or_out j (window J) with hj|hj
    · exact inject_seen p c f _ (nodup J) j hj
    · rw [packet,inject_away p c f _ j hj]
      by_cases lo : -(J : Int) ≤ j
      · have hi : ¬ j ≤ (J : Int) := fun h => hj (member lo h)
        exact (hf j (.inr (by omega))).symm
      · exact (hf j (.inl (by omega))).symm

def pairing (f h : Profile) : List Int → F
    | [] => 𝟘
    | j::js => (f j).1*(h j).1+(f j).2*(h j).2+pairing f h js

theorem inject_test (f : Profile) (L : List Int) (x : H p) :
        B p (inject p c f L) x = pairing f (cell p c x) L := by
    induction L with
    | nil => exact omegaHaarCompletion_pair_zero_left _ _
    | cons j js ih =>
        rw [inject,omegaHaarCompletion_pair_add_left,ih,pairing]
        unfold atom r169Frame
        rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
            omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_comm p _ x,
            omegaHaarCompletion_pair_comm p (left p c j) x]
        unfold cell probe
        rw [Int.add_zero]

theorem packet_pair (J : Nat) (f h : Profile) (hh : supported J h) :
        B p (packet p c J f) (packet p c J h) = pairing f h (window J) := by
    have e := inject_test p c f (window J) (packet p c J h)
    rw [packet_read p c J h hh] at e
    exact e

theorem packet_orbit (J T : Nat) (z v : C) (hz : G z) (hv : G v) (f : Profile)
        (hf : supported J f) (n : Nat) (hn : n ≤ T) :
        cell p c (orbit p c (J+T) z v (packet p c J f) n) = lattice z v f n ∧
        supported (J+n) (lattice z v f n) := by
    have hr := packet_read p c J f hf
    have h : supported J (cell p c (packet p c J f)) := by rwa [hr]
    obtain ⟨he,hf'⟩ := whole_orbit p c J T z v hz hv _ h n hn
    rw [hr] at he
    rw [he] at hf'
    exact ⟨he,hf'⟩

local notation "subV" => omegaHaarCompletion_difference

theorem layer_fixed (d : Int) (z : C) (L : List Int) (x : H p) (h : ∀ i, cell p c x i = czero) :
        layer p c d z L x = x := by
    induction L with
    | nil => rfl
    | cons j js ih =>
        rw [layer,ih]
        have hr := congrArg Prod.fst (h j)
        have hl := congrArg Prod.snd (h (j+d))
        change B p x (left p c (j+d+0)) = 𝟘 at hl
        rw [Int.add_zero] at hl
        exact r174AmbientRotation_fixed_of_orthogonal p _ _ x z hr hl

theorem orbit_fixed (w n : Nat) (z v : C) (x : H p) (h : ∀ i, cell p c x i = czero) :
        orbit p c w z v x n = x := by
    induction n with
    | zero => rfl
    | succ n ih =>
        rw [orbit,ih,word,firstLayer,layer_fixed p c _ _ _ x h,layer_fixed p c _ _ _ x h]

theorem packet_null (J : Nat) (f : Profile) (x : H p) (h : ∀ i, cell p c x i = czero) :
        B p (packet p c J f) x = 𝟘 := by
    rw [packet,inject_test]
    generalize window J = L
    induction L with
    | nil => rfl
    | cons j js ih =>
        rw [pairing,h j,ih]
        change (f j).1*𝟘+(f j).2*𝟘+𝟘 = 𝟘
        rw [mul_zero,mul_zero,zero_add,zero_add]

theorem diff_null (x y : H p) (h : cell p c x = cell p c y) (i : Int) :
        cell p c (subV p x y) i = czero := by
    have hu := congrFun h i
    have hx := congrArg Prod.fst hu
    have hy := congrArg Prod.snd hu
    change B p x (right p c i) = B p y (right p c i) at hx
    change B p x (left p c (i+0)) = B p y (left p c (i+0)) at hy
    unfold cell probe
    rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_left,
        hx,hy,add_neg_cancel,add_neg_cancel]
    rfl

theorem packet_exact (J T : Nat) (z v : C) (hz : G z) (hv : G v) (f : Profile)
        (hf : supported J f) (n : Nat) (hn : n ≤ T) :
        orbit p c (J+T) z v (packet p c J f) n = packet p c (J+n) (lattice z v f n) := by
    let x := orbit p c (J+T) z v (packet p c J f) n
    let y := packet p c (J+n) (lattice z v f n)
    let e := subV p x y
    obtain ⟨he,hf'⟩ := packet_orbit p c J T z v hz hv f hf n hn
    have hh : cell p c x = cell p c y := he.trans (packet_read p c _ _ hf').symm
    have h₀ : ∀ i, cell p c e i = czero := diff_null p c x y hh
    have hx := orbit_pair p c (J+T) z v hz hv (packet p c J f) e n
    rw [orbit_fixed p c _ _ _ _ e h₀,packet_null p c _ _ e h₀] at hx
    have hy : B p y e = 𝟘 := packet_null p c _ _ e h₀
    have hd : B p e e = 𝟘 := by
        change B p (subV p x y) e = 𝟘
        rw [omegaHaarCompletion_pair_difference_left,hy,neg_zero,add_zero]
        exact hx
    apply (omegaHaarCompletion_difference_zero_iff p x y).mp
    apply omegaHaarNamedEnergyCompletion_pinned_injective p
    exact ((omegaHaarCompletion_pair_self_zero p e).mp hd).trans
        (omegaHaarCompletion_zero_pinned p).symm

include p c in
theorem profile_isometry (J T : Nat) (z v : C) (hz : G z) (hv : G v) (f h : Profile)
        (hf : supported J f) (hh : supported J h) (n : Nat) (hn : n ≤ T) :
        pairing (lattice z v f n) (lattice z v h n) (window (J+n)) = pairing f h (window J) := by
    have hp := orbit_pair p c (J+T) z v hz hv (packet p c J f) (packet p c J h) n
    rw [packet_exact p c J T z v hz hv f hf n hn,packet_exact p c J T z v hz hv h hh n hn,
        packet_pair p c _ _ _ (packet_orbit p c J T z v hz hv h hh n hn).2,
        packet_pair p c _ _ _ hh] at hp
    exact hp

theorem same_packet (J K : Nat) (f : Profile) (hj : supported J f) (hk : supported K f) :
        packet p c J f = packet p c K f := by
    let x := packet p c J f
    let y := packet p c K f
    let e := subV p x y
    have hh : cell p c x = cell p c y :=
        (packet_read p c J f hj).trans (packet_read p c K f hk).symm
    have h₀ : ∀ i, cell p c e i = czero := diff_null p c x y hh
    have hd : B p e e = 𝟘 := by
        change B p (subV p x y) e = 𝟘
        rw [omegaHaarCompletion_pair_difference_left]
        have hx : B p x e = 𝟘 := packet_null p c _ _ e h₀
        have hy : B p y e = 𝟘 := packet_null p c _ _ e h₀
        rw [hx,hy,neg_zero,add_zero]
    apply (omegaHaarCompletion_difference_zero_iff p x y).mp
    apply omegaHaarNamedEnergyCompletion_pinned_injective p
    exact ((omegaHaarCompletion_pair_self_zero p e).mp hd).trans
        (omegaHaarCompletion_zero_pinned p).symm

theorem coherent (J K T S : Nat) (z v : C) (hz : G z) (hv : G v) (f : Profile)
        (hj : supported J f) (hk : supported K f) (n : Nat) (ht : n ≤ T) (hs : n ≤ S) :
        orbit p c (J+T) z v (packet p c J f) n = orbit p c (K+S) z v (packet p c K f) n := by
    rw [packet_exact p c J T z v hz hv f hj n ht,packet_exact p c K S z v hz hv f hk n hs]
    exact same_packet p c _ _ _ (packet_orbit p c J T z v hz hv f hj n ht).2
        (packet_orbit p c K S z v hz hv f hk n hs).2

theorem error_energy (w : Nat) (z v : C) (hz : G z) (hv : G v) (x y : H p) (n : Nat) :
        omegaHaarCompletion_energy p (subV p (orbit p c w z v x n) (orbit p c w z v y n)) =
        omegaHaarCompletion_energy p (subV p x y) := by
    rw [← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self]
    simp only [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
        orbit_pair p c w z v hz hv]

end CNNA.OmegaCell
