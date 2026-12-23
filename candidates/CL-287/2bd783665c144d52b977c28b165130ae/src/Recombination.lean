import MirrorReadout

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFO6Concurrent CNNA.PaperFNativeSampling
open CNNA.TwinMirror CNNA.MirrorReadout
namespace CNNA.Recombination

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "M" => r173RotationMul
local notation "D" => r173RotationNorm
local notation "I" => r173RotationInv
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "A" => r174AmbientRotation

def age {n : TreeN} : Slot n → TreeN
    | .bank => o
    | .pulse _ j _ => s j

def l₁ {n : TreeN} : Slot n → Child (r248Arity width)
    | .bank => ce
    | .pulse _ _ _ => ca
def l₂ {n : TreeN} : Slot n → Child (r248Arity width)
    | .bank => cf
    | .pulse _ _ _ => cc
def r₁ {n : TreeN} : Slot n → Child (r248Arity width)
    | .bank => ck
    | .pulse _ _ _ => cg
def r₂ {n : TreeN} : Slot n → Child (r248Arity width)
    | .bank => cl
    | .pulse _ _ _ => ci

variable (p : N)
def probe {n : TreeN} (j : Slot n) (k : Child (r248Arity width)) : H p :=
    mode p leftSite.g.first k (age j)

theorem probe_self {n : TreeN} (j : Slot n) (k : Child (r248Arity width)) :
        B p (probe p j k) (probe p j k) = 𝟙 :=
    (ff_buffer_arm_gram p leftSite.g.first.node width k).1 (age j)

theorem probe_off {n : TreeN} (j : Slot n) {k l : Child (r248Arity width)} (h : k ≠ l) :
        B p (probe p j k) (probe p j l) = 𝟘 :=
    ff_buffer_arms_orthogonal p leftSite.g.first.node width k l h (age j) (age j)

theorem frame {n : TreeN} (j : Slot n) {k l : Child (r248Arity width)} (h : k ≠ l) :
        r170OrthonormalFrame p (probe p j k) (probe p j l) :=
    ⟨probe_self p j k,probe_self p j l,probe_off p j (Ne.symm h)⟩

theorem ldiff {n : TreeN} (j : Slot n) : l₁ j ≠ l₂ j := by
    cases j with
    | bank => exact (by decide +kernel : ce ≠ cf)
    | pulse k j e => exact (by decide +kernel : ca ≠ cc)
theorem rdiff {n : TreeN} (j : Slot n) : r₁ j ≠ r₂ j := by
    cases j with
    | bank => exact (by decide +kernel : ck ≠ cl)
    | pulse k j e => exact (by decide +kernel : cg ≠ ci)
theorem lr₁ {n : TreeN} (j : Slot n) : l₁ j ≠ r₁ j := by
    cases j with
    | bank => exact (by decide +kernel : ce ≠ ck)
    | pulse k j e => exact (by decide +kernel : ca ≠ cg)
theorem lr₂ {n : TreeN} (j : Slot n) : l₁ j ≠ r₂ j := by
    cases j with
    | bank => exact (by decide +kernel : ce ≠ cl)
    | pulse k j e => exact (by decide +kernel : ca ≠ ci)
theorem lr₃ {n : TreeN} (j : Slot n) : l₂ j ≠ r₁ j := by
    cases j with
    | bank => exact (by decide +kernel : cf ≠ ck)
    | pulse k j e => exact (by decide +kernel : cc ≠ cg)
theorem lr₄ {n : TreeN} (j : Slot n) : l₂ j ≠ r₂ j := by
    cases j with
    | bank => exact (by decide +kernel : cf ≠ cl)
    | pulse k j e => exact (by decide +kernel : cc ≠ ci)

def coord {n : TreeN} (j : Slot n) (k : Child (r248Arity width)) (x : H p) :=
    B p x (probe p j k)

def left {n : TreeN} (j : Slot n) (x : H p) : C := (coord p j (l₁ j) x, coord p j (l₂ j) x)
def right {n : TreeN} (j : Slot n) (x : H p) : C := (coord p j (r₁ j) x, coord p j (r₂ j) x)

theorem left_read {n : TreeN} (j : Slot n) (x : H p) :
        left p j x = readSlot (SixArm.read p leftSite x) j := by
    cases j <;> exact Prod.ext (omegaHaarCompletion_pair_comm _ _ _) (omegaHaarCompletion_pair_comm _ _ _)
theorem right_read {n : TreeN} (j : Slot n) (x : H p) :
        right p j x = readSlot (SixArm.read p rightSite x) j := by
    cases j <;> exact Prod.ext (omegaHaarCompletion_pair_comm _ _ _) (omegaHaarCompletion_pair_comm _ _ _)

def gate {n : TreeN} (j : Slot n) (k l : Child (r248Arity width)) (q : C) (x : H p) :=
    A p (probe p j k) (probe p j l) q x

theorem gate_read {n : TreeN} (j : Slot n) {k l : Child (r248Arity width)} (h : k ≠ l)
        (q : C) (x : H p) :
        (coord p j k (gate p j k l q x),coord p j l (gate p j k l q x)) =
           M q (coord p j k x,coord p j l x) :=
    r174AmbientRotation_coord p _ _ x (frame p j h) q

theorem gate_off {n : TreeN} (j : Slot n) {k l e : Child (r248Arity width)}
        (h : k ≠ l) (hk : e ≠ k) (hl : e ≠ l) (q : C) (hq : r173RotationUnit q) (x : H p) :
        coord p j e (gate p j k l q x) = coord p j e x := by
    have hh := r174AmbientRotation_pair p _ _ x (probe p j e) (frame p j h) q hq
    rw [r174AmbientRotation_fixed_of_orthogonal p _ _ _ q (probe_off p j hk) (probe_off p j hl)] at hh
    exact hh

def half : F := r84C_sqrtR c109Half
theorem half_sq : half*half = c109Half := r84C_sqrtR_square _ (TreeR.le_of_lt c109_half_pos)
def mixer : C := (half,-half)
theorem mixer_unit : r173RotationUnit mixer := by
    change half*half+(-half)*(-half) = 𝟙
    rw [r67C_id7,half_sq,c109_half_double]

def plusOut (u v : C) : C := (half*(u.1+v.1),half*(u.2+v.2))
def minusOut (u v : C) : C := (half*(v.1+ -u.1),half*(v.2+ -u.2))

def recombine {n : TreeN} (j : Slot n) (q : C) (x : H p) :=
    gate p j (l₂ j) (r₂ j) mixer
        (gate p j (l₁ j) (r₁ j) mixer (gate p j (l₁ j) (l₂ j) q x))

theorem mixer_read (u v : F) :
        M mixer (u,v) = (half*(u+v),half*(v+ -u)) := by
    unfold r173RotationMul mixer
    dsimp only
    rw [neg_mul,neg_neg,left_distrib,left_distrib,mul_neg,neg_mul half u,add_comm (-(half*u))]

theorem recombine_read {n : TreeN} (j : Slot n) (q : C) (hq : r173RotationUnit q) (x : H p) :
        left p j (recombine p j q x) = plusOut (M q (left p j x)) (right p j x) ∧
        right p j (recombine p j q x) = minusOut (M q (left p j x)) (right p j x) := by
    let y := gate p j (l₁ j) (l₂ j) q x
    let v := gate p j (l₁ j) (r₁ j) mixer y
    have hL : left p j y = M q (left p j x) := gate_read p j (ldiff j) q x
    have hR : right p j y = right p j x := Prod.ext
        (gate_off p j (ldiff j) (Ne.symm (lr₁ j)) (Ne.symm (lr₃ j)) q hq x)
        (gate_off p j (ldiff j) (Ne.symm (lr₂ j)) (Ne.symm (lr₄ j)) q hq x)
    have h₁ := gate_read p j (lr₁ j) mixer y
    rw [mixer_read] at h₁
    have h₂ := gate_read p j (lr₄ j) mixer v
    rw [mixer_read,
        gate_off p j (lr₁ j) (Ne.symm (ldiff j)) (lr₃ j) mixer mixer_unit y,
        gate_off p j (lr₁ j) (Ne.symm (lr₂ j)) (Ne.symm (rdiff j)) mixer mixer_unit y] at h₂
    have ha := congrArg Prod.fst h₁
    have hb := congrArg Prod.snd h₁
    have hc := congrArg Prod.fst h₂
    have hd := congrArg Prod.snd h₂
    have h₃ := gate_off p j (lr₄ j) (ldiff j) (lr₂ j) mixer mixer_unit v
    have h₄ := gate_off p j (lr₄ j) (Ne.symm (lr₃ j)) (rdiff j) mixer mixer_unit v
    unfold recombine
    change left p j (gate p j (l₂ j) (r₂ j) mixer v) = _ ∧ right p j (gate p j (l₂ j) (r₂ j) mixer v) = _
    rw [← hL,← hR]
    exact ⟨Prod.ext (h₃.trans ha) hc,Prod.ext (h₄.trans hb) hd⟩

theorem recombine_pair {n : TreeN} (j : Slot n) (q : C) (hq : r173RotationUnit q) (x y : H p) :
        B p (recombine p j q x) (recombine p j q y) = B p x y := by
    unfold recombine gate
    rw [r174AmbientRotation_pair p _ _ _ _ (frame p j (lr₄ j)) mixer mixer_unit,
        r174AmbientRotation_pair p _ _ _ _ (frame p j (lr₁ j)) mixer mixer_unit,
        r174AmbientRotation_pair p _ _ _ _ (frame p j (ldiff j)) q hq]


theorem probe_cross {n : TreeN} (j i : Slot n) (k l : Child (r248Arity width))
        (h : age j ≠ age i) : B p (probe p j k) (probe p i l) = 𝟘 := by
    by_cases hkl : k = l
    · subst l
      exact (ff_buffer_arm_gram p leftSite.g.first.node width k).2 (age j) (age i) h
    · exact ff_buffer_arms_orthogonal p leftSite.g.first.node width k l hkl (age j) (age i)

theorem gate_cross {n : TreeN} (j i : Slot n) (e : Child (r248Arity width))
        {k l : Child (r248Arity width)} (h : k ≠ l) (hd : age j ≠ age i)
        (q : C) (hq : r173RotationUnit q) (x : H p) :
        coord p j e (gate p i k l q x) = coord p j e x := by
    have hh := r174AmbientRotation_pair p _ _ x (probe p j e) (frame p i h) q hq
    rw [r174AmbientRotation_fixed_of_orthogonal p _ _ _ q
        (probe_cross p j i e k hd) (probe_cross p j i e l hd)] at hh
    exact hh

theorem recombine_cross {n : TreeN} (j i : Slot n) (hd : age j ≠ age i)
        (q : C) (hq : r173RotationUnit q) (x : H p) :
        left p j (recombine p i q x) = left p j x ∧ right p j (recombine p i q x) = right p j x := by
    have h (e : Child (r248Arity width)) : coord p j e (recombine p i q x) = coord p j e x := by
        unfold recombine
        rw [gate_cross p j i e (lr₄ i) hd mixer mixer_unit,
            gate_cross p j i e (lr₁ i) hd mixer mixer_unit,gate_cross p j i e (ldiff i) hd q hq]
    exact ⟨Prod.ext (h (l₁ j)) (h (l₂ j)),Prod.ext (h (r₁ j)) (h (r₂ j))⟩

def maskGate {n : TreeN} (q : C) (x : H p) : List (Slot n) → H p
    | [] => x
    | j::js => recombine p j q (maskGate q x js)

theorem mask_pair {n : TreeN} (q : C) (hq : r173RotationUnit q) (x y : H p) (L : List (Slot n)) :
        B p (maskGate p q x L) (maskGate p q y L) = B p x y := by
    induction L with
    | nil => rfl
    | cons j js ih => rw [maskGate,maskGate,recombine_pair p j q hq,ih]

theorem mask_off {n : TreeN} (q : C) (hq : r173RotationUnit q) (x : H p)
        (j : Slot n) (L : List (Slot n)) (hd : ∀ i, i ∈ L → age j ≠ age i) :
        left p j (maskGate p q x L) = left p j x ∧ right p j (maskGate p q x L) = right p j x := by
    induction L with
    | nil => exact ⟨rfl,rfl⟩
    | cons i is ih =>
        have h := recombine_cross p j i (hd i (List.mem_cons.mpr (.inl rfl))) q hq (maskGate p q x is)
        obtain ⟨hl,hr⟩ := ih (fun k hk => hd k (List.mem_cons.mpr (.inr hk)))
        exact ⟨h.1.trans hl,h.2.trans hr⟩

theorem mask_on {n : TreeN} (q : C) (hq : r173RotationUnit q) (x : H p)
        (j : Slot n) (L : List (Slot n)) (hd : L.Pairwise (fun i k => age i ≠ age k)) (hj : j ∈ L) :
        left p j (maskGate p q x L) = plusOut (M q (left p j x)) (right p j x) ∧
        right p j (maskGate p q x L) = minusOut (M q (left p j x)) (right p j x) := by
    induction L with
    | nil => exact False.elim (List.not_mem_nil hj)
    | cons i is ih =>
        obtain ⟨h₁,h₂⟩ := List.pairwise_cons.mp hd
        rcases List.mem_cons.mp hj with he|hm
        · subst i
          have h := recombine_read p j q hq (maskGate p q x is)
          obtain ⟨hl,hr⟩ := mask_off p q hq x j is h₁
          rw [hl,hr] at h
          exact h
        · have h := recombine_cross p j i (Ne.symm (h₁ j hm)) q hq (maskGate p q x is)
          obtain ⟨hl,hr⟩ := ih h₂ hm
          exact ⟨h.1.trans hl,h.2.trans hr⟩

end CNNA.Recombination

