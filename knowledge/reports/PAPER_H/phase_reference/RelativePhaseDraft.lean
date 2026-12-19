import RiseWriteDraft

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.RelativePhase
open JoinedStar JoinedMean SharedTicks StarCompression StarResonance OtherRoot WordBound StarOverlap

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "I" => Child (r248Arity o)
local notation "F" => TreeR QStar

variable (p : N) (i : I)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "B" => omegaHaarCompletion_pair p
local notation "A" => omegaHaarCompletion_add p
local notation "G" => omegaHaarCompletion_neg p
local notation "Z" => omegaHaarCompletion_zero p
local notation "P" => omegaHaarCompletion_reminimize
local notation "D" => r249Base
local notation "L" => omegaHaarCompletion_rebase
local notation "U" => W0 p
local notation "V" => W1 p i
local notation "C" => ThirdWrite.write p i
local notation "z₀" => z p i
local notation "w" => tip p i old

def peer : Child (r248Arity TreeN.one) :=
    ⟨TreeN.one,TreeN.PathLT.succ_lt _ _ (TreeN.zero_lt_succ _)⟩

def ref := mode p i peer

local notation "s" => tip p i peer
local notation "r" => ref p i

theorem ref_unit : B r r = 𝟙 := mode_unit p i peer

theorem base_ref : P p (D s o) r = r :=
    mode_fixed p i peer _ OmegaSelectedWordReach.origin

theorem outside_cut (n : TreeN) (x : H) (hx : P p (D s o) x = x) :
    P p (D w n) x = Z := by
    have hd : R251EdgeDisjoint (D w n) (D s o) :=
      p3gp_sibling_disjoint (v p i) n o o TreeN.one TreeN.zero_ne_one
    rw [← hx,omegaHaarCompletion_reminimize_disjoint_zero p _ _ _ hd]

theorem outside (n : TreeN) : P p (D w n) r = Z :=
    outside_cut p i n r (base_ref p i)

theorem orthogonal : B z₀ r = 𝟘 := by
    have hz : P p (D w o) z₀ = z₀ :=
      mode_fixed p i old _ OmegaSelectedWordReach.origin
    rw [← hz,omegaHaarCompletion_reminimize_selfAdjoint,outside,
      omegaHaarCompletion_pair_zero_right]

theorem ancestor (u : N) (n m : TreeN) (hm : TreeN.PathLE n m)
    (hne : u ≠ s) (hpath : OmegaSelectedWordReach o u (r248Arity n) s)
    (x : H) (hx : P p (D s o) x = x) :
    move p u n m x = x := by
    have hp : P p (D s n) x = x := by
      exact (congrArg (P p (D s n)) hx).symm.trans
        ((omegaHaarCompletion_reminimize_nested_up p (D s o) (D s n) ⟨TreeN.zero_le n,OmegaSelectedWordReach.origin⟩ x).trans hx)
    have hg : P u (D s n) (L p u x) = L p u x := by
      rw [← omegaHaarCompletion_reminimize_rebase,hp]
    rw [move,common_fixed u s n m hm hne hpath _ hg,
        omegaHaarCompletion_rebase_comp,omegaHaarCompletion_rebase_id]

theorem upper_fixed (n m : TreeN) (hm : TreeN.PathLE n m)
    (x : H) (hx : P p (D s o) x = x) :
    move p p n m x = x := by
    let j : I := ⟨TreeN.one,TreeN.PathLT.succ_lt _ _ (TreeN.zero_lt_succ _)⟩
    let f := liftChild o n (TreeN.zero_le n)
    apply ancestor p i p n m hm _ _ x hx
    · intro he
      have hh := omega_no_forward_cycle o p [TreeN.one,i.idx] he.symm
      cases hh
    · exact (omegaSelectedWordReach_iff_image _ _ _ _).mpr ⟨[f j,f i],rfl⟩

theorem middle_fixed (n m : TreeN) (hm : TreeN.PathLE n m)
    (x : H) (hx : P p (D s o) x = x) :
    move p (v p i) n m x = x := by
    let j : I := ⟨TreeN.one,TreeN.PathLT.succ_lt _ _ (TreeN.zero_lt_succ _)⟩
    let f := liftChild o n (TreeN.zero_le n)
    apply ancestor p i (v p i) n m hm _ _ x hx
    · intro he
      have hh := omega_no_forward_cycle o (v p i) [TreeN.one] he.symm
      cases hh
    · exact (omegaSelectedWordReach_iff_image _ _ _ _).mpr ⟨[f j],rfl⟩

theorem passive_two (u : N) (n m : TreeN) (x : OmegaHaarNamedEnergyCompletion u)
    (hd : P u (D u n) x = omegaHaarCompletion_zero u)
    (he : star u n m x = omegaHaarCompletion_zero u) : turn u n m x = x := by
    apply omegaHaarCompletion_pair_ext u
    intro y
    change omegaHaarCompletion_pair u y (omegaHaarCompletion_reflection u (D u n)
      (childMirror u n m x)) = _
    rw [omegaHaarCompletion_pair_reflection_right,← omegaHaarCompletion_reminimize_selfAdjoint,
      child_read,he,omegaHaarCompletion_pair_zero_right,mul_zero,zero_add,
      omegaHaarCompletion_reminimize_selfAdjoint,hd,omegaHaarCompletion_pair_zero_right,
      neg_zero,mul_zero,zero_add,child_read,he,omegaHaarCompletion_pair_zero_right,
      mul_zero,zero_add,neg_neg]

theorem lower_fixed (n m : TreeN) (hm : TreeN.PathLE n m)
    (u : H) (hu : P p (D s o) u = u) :
    move p w n m u = u := by
    let x := L p w u
    have hd : ∀ l, P w (D w l) x = omegaHaarCompletion_zero w := by
      intro l
      rw [show x = L p w u from rfl,← omegaHaarCompletion_reminimize_rebase,outside_cut p i l u hu]
      apply (omegaHaarCompletion_pair_definite _ _).mp
      rw [r252_rebase_pair,omegaHaarCompletion_pair_zero_left]
    have he : star w n m x = omegaHaarCompletion_zero w := by
      apply omegaHaarCompletion_pair_ext w
      intro y
      have hs := RowBudget.support w n m hm (Child.enum (r248Arity n)) y
      change P w (D w m) (star w n m y) = star w n m y at hs
      rw [← star_pair,← hs,omegaHaarCompletion_reminimize_selfAdjoint,hd,
        omegaHaarCompletion_pair_zero_right,omegaHaarCompletion_pair_zero_right]
    rw [move,passive_two w n m _ (hd n) he,omegaHaarCompletion_rebase_comp,
      omegaHaarCompletion_rebase_id]

theorem protected_cut (l : WordBound.Schedule)
    (h : admissible o l ∧ ∀ j, InL j l → RiseWrite.allowed p i j.1)
    (x : H) (hx : P p (D s o) x = x) :
    WordBound.run p l x = x := by
    induction l with
    | nil => rfl
    | cons j l ih =>
      have hh := h.1 j (Or.inl rfl)
      rw [WordBound.run,ih ⟨fun a ha => h.1 a (Or.inr ha),fun a ha => h.2 a (Or.inr ha)⟩]
      rcases h.2 j (Or.inl rfl) with he | he | he
      · rw [he]; exact lower_fixed p i _ _ hh.2 x hx
      · rw [he]; exact middle_fixed p i _ _ hh.2 x hx
      · rw [he]; exact upper_fixed p i _ _ hh.2 x hx

theorem reference_fixed (l : WordBound.Schedule)
    (h : admissible o l ∧ ∀ j, InL j l → RiseWrite.allowed p i j.1) :
    WordBound.run p l r = r :=
    protected_cut p i l h r (base_ref p i)

theorem complete_read (l : WordBound.Schedule)
    (h : admissible o l ∧ ∀ j, InL j l → RiseWrite.allowed p i j.1) (x : H) :
    P p (D s o) (WordBound.run p l x) = P p (D s o) x := by
    apply omegaHaarCompletion_pair_ext p
    intro y
    have hh := run_pair p l (P p (D s o) y) x
    rw [protected_cut p i l h _ (omegaHaarCompletion_reminimize_idem p _ _)] at hh
    rw [← omegaHaarCompletion_reminimize_selfAdjoint,← omegaHaarCompletion_reminimize_selfAdjoint]
    exact hh

theorem conserved_amplitude (l : WordBound.Schedule)
    (h : admissible o l ∧ ∀ j, InL j l → RiseWrite.allowed p i j.1) (x : H) :
    B r (WordBound.run p l x) = B r x := by
    have hh := run_pair p l r x
    rw [reference_fixed p i l h] at hh
    exact hh

theorem no_birth (l : WordBound.Schedule)
    (h : admissible o l ∧ ∀ j, InL j l → RiseWrite.allowed p i j.1) (x : H)
    (hzero : B r x = 𝟘) : B r (WordBound.run p l x) = 𝟘 := by
    rw [conserved_amplitude p i l h,hzero]

theorem fixed : U r = r ∧ V r = r ∧ C r = r := by
    exact ⟨by
      change turn p o TreeN.one r = r
      have h := upper_fixed p i o TreeN.one (TreeN.zero_le _) r (base_ref p i)
      rw [move,omegaHaarCompletion_rebase_id,omegaHaarCompletion_rebase_id] at h
      exact h,
      middle_fixed p i TreeN.one StarSampling.seven (TreeN.le_of_lt SharedTicks.one_seven) r (base_ref p i),
      lower_fixed p i o o (TreeN.le_refl _) r (base_ref p i)⟩

def relative (x : H) := B r x * B z₀ x

theorem sign_invariant (x : H) : relative p i (G x) = relative p i x := by
    rw [relative,relative,omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_neg_right,
      neg_mul,mul_neg,neg_neg]

theorem covariant (x : H) : relative p i (U x) = relative p i x ∧
    relative p i (V x) = relative p i x ∧
    relative p i (C x) = -relative p i x := by
    obtain ⟨hu,hv,hc⟩ := fixed p i
    have hp := StrictChoice.upper_pair p r x
    have hq := StrictChoice.lower_pair p i r x
    have hr := ThirdWrite.write_pair p i r x
    have hh := ThirdWrite.ref_safe p i x
    rw [hu] at hp
    rw [hv] at hq
    rw [hc] at hr
    exact ⟨by rw [relative,hp,hh.1]; rfl,
      by rw [relative,hq,hh.2.1]; rfl,
      by rw [relative,hr,hh.2.2,mul_neg]; rfl⟩

def readPlus := A r z₀
def readMinus := A r (G z₀)

theorem plus_read : relative p i (readPlus p i) = 𝟙 := by
    have hh : B r z₀ = 𝟘 := (omegaHaarCompletion_pair_comm _ _ _).trans (orthogonal p i)
    rw [relative,readPlus,omegaHaarCompletion_pair_add_right,ref_unit,hh,add_zero,
      omegaHaarCompletion_pair_add_right,orthogonal,z_unit,zero_add,mul_one]

theorem minus_read : relative p i (readMinus p i) = -𝟙 := by
    have hh : B r z₀ = 𝟘 := (omegaHaarCompletion_pair_comm _ _ _).trans (orthogonal p i)
    rw [relative,readMinus,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_neg_right,
      ref_unit,hh,neg_zero,add_zero,omegaHaarCompletion_pair_add_right,
      omegaHaarCompletion_pair_neg_right,orthogonal,z_unit,zero_add,one_mul]

theorem writes : C (readPlus p i) = readMinus p i := by
    rw [readPlus,ThirdWrite.write_add,(fixed p i).2.2,ThirdWrite.write_ref]
    rfl

theorem erases : C (readMinus p i) = readPlus p i := by
    rw [readMinus,ThirdWrite.write_add,(fixed p i).2.2,ThirdWrite.write_neg,ThirdWrite.write_ref]
    apply congrArg (A r)
    apply omegaHaarCompletion_pair_ext p
    intro y
    rw [omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_neg_right,neg_neg]

theorem distinct : readPlus p i ≠ readMinus p i := by
    intro h
    have hh := congrArg (relative p i) h
    rw [plus_read,minus_read] at hh
    have hv := TreeR.add_lt_add_right (𝟙 : F) TreeR.zero_lt_one
    rw [zero_add] at hv
    have hz : (𝟙 : F) + 𝟙 = 𝟘 := by
      calc (𝟙 : F) + 𝟙 = 𝟙 + -𝟙 := congrArg (fun a : F => 𝟙 + a) hh
       _ = 𝟘 := add_neg_cancel _
    rw [hz] at hv
    exact TreeR.lt_irrefl _ (TreeR.lt_trans TreeR.zero_lt_one hv)

theorem fixed_pair : U (readPlus p i) = readPlus p i ∧
    V (readPlus p i) = readPlus p i ∧ U (readMinus p i) = readMinus p i ∧
    V (readMinus p i) = readMinus p i := by
    have hu := (fixed p i).1
    have hv := (fixed p i).2.1
    have hz := z_stays p i
    have hw : V z₀ = z₀ := second_stays p i old
    have ha (x y : H) : V (A x y) = A (V x) (V y) := by
      unfold W1
      rw [omegaHaarCompletion_rebase_add,turn_add,omegaHaarCompletion_rebase_add]
    have hn (x : H) : V (G x) = G (V x) := by
      unfold W1
      rw [omegaHaarCompletion_rebase_neg,turn_neg,omegaHaarCompletion_rebase_neg]
    constructor
    · change turn p o TreeN.one (A r z₀) = A r z₀
      rw [turn_add,show turn p o TreeN.one r = r from hu,show turn p o TreeN.one z₀ = z₀ from hz]
    constructor
    · rw [readPlus,ha,hv,hw]
    constructor
    · change turn p o TreeN.one (A r (G z₀)) = A r (G z₀)
      rw [turn_add,show turn p o TreeN.one r = r from hu,turn_neg,show turn p o TreeN.one z₀ = z₀ from hz]
    · rw [readMinus,ha,hn,hv,hw]

theorem gram :
    B (readPlus p i) (readPlus p i) = omegaRealTwo ∧
    B (readMinus p i) (readMinus p i) = omegaRealTwo ∧
    B (readPlus p i) (readMinus p i) = 𝟘 := by
    have hh : B r z₀ = 𝟘 := (omegaHaarCompletion_pair_comm _ _ _).trans (orthogonal p i)
    constructor
    · rw [readPlus,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_add_right,ref_unit,hh,orthogonal,z_unit,add_zero,zero_add,
        ← omegaRealTwo_mul_eq_add,mul_one]
    constructor
    · rw [readMinus,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_neg_right,
        omegaHaarCompletion_pair_neg_left,omegaHaarCompletion_pair_neg_left,
        omegaHaarCompletion_pair_neg_right,ref_unit,hh,orthogonal,z_unit,neg_zero,
        neg_neg,add_zero,zero_add,← omegaRealTwo_mul_eq_add,mul_one]
    · rw [readPlus,readMinus,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_neg_right,
        omegaHaarCompletion_pair_neg_right,ref_unit,hh,orthogonal,z_unit,
        neg_zero,add_zero,zero_add,add_neg_cancel]

def intensity (a x : H) : F := B a x * B a x

theorem prepared_exclusive :
    intensity p (readPlus p i) (readPlus p i) = omegaRealTwo * omegaRealTwo ∧
    intensity p (readMinus p i) (readPlus p i) = 𝟘 ∧
    intensity p (readPlus p i) (readMinus p i) = 𝟘 ∧
    intensity p (readMinus p i) (readMinus p i) = omegaRealTwo * omegaRealTwo := by
    obtain ⟨hp,hm,hc⟩ := gram p i
    have hd : B (readMinus p i) (readPlus p i) = 𝟘 :=
      (omegaHaarCompletion_pair_comm _ _ _).trans hc
    exact ⟨by rw [intensity,hp],by rw [intensity,hd,zero_mul],
      by rw [intensity,hc,zero_mul],by rw [intensity,hm]⟩

theorem ambiguous :
    intensity p (readPlus p i) r = 𝟙 ∧ intensity p (readMinus p i) r = 𝟙 := by
    constructor
    · rw [intensity,readPlus,omegaHaarCompletion_pair_add_left,ref_unit,orthogonal,add_zero,one_mul]
    · rw [intensity,readMinus,omegaHaarCompletion_pair_add_left,
        omegaHaarCompletion_pair_neg_left,ref_unit,orthogonal,neg_zero,add_zero,one_mul]

theorem same_reference :
    P p (D s o) (readPlus p i) = r ∧ P p (D s o) (readMinus p i) = r := by
    have hz : P p (D w o) z₀ = z₀ :=
      mode_fixed p i old _ OmegaSelectedWordReach.origin
    have hd : R251EdgeDisjoint (D s o) (D w o) :=
      p3gp_sibling_disjoint (v p i) o o TreeN.one o (fun h => TreeN.zero_ne_one h.symm)
    have hh : P p (D s o) z₀ = Z := by
      rw [← hz,omegaHaarCompletion_reminimize_disjoint_zero p _ _ _ hd]
    constructor
    · rw [readPlus,omegaHaarCompletion_reminimize_add,base_ref,hh,
        omegaHaarCompletion_add_zero]
    · rw [readMinus,omegaHaarCompletion_reminimize_add,base_ref,
        omegaHaarCompletion_reminimize_neg,hh]
      apply omegaHaarCompletion_pair_ext p
      intro y
      rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_neg_right,
        omegaHaarCompletion_pair_zero_right,neg_zero,add_zero]

inductive Letter where
    | upper
    | middle
    | writer

def act : Letter → H → H
    | .upper => U
    | .middle => V
    | .writer => C

def history : List Letter → H → H
    | [], x => x
    | a :: l, x => act p i a (history l x)

def writesParity : List Letter → Bool
    | [] => false
    | .upper :: l => writesParity l
    | .middle :: l => writesParity l
    | .writer :: l => !(writesParity l)

theorem read_history (l : List Letter) (x : H) :
    relative p i (history p i l x) =
      if writesParity l then -relative p i x else relative p i x := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      have hh := covariant p i (history p i l x)
      cases h : writesParity l <;> cases a
      · change relative p i (U (history p i l x)) = if writesParity l then _ else _
        rw [hh.1,ih]
      · change relative p i (V (history p i l x)) = if writesParity l then _ else _
        rw [hh.2.1,ih]
      · change relative p i (C (history p i l x)) = if !(writesParity l) then _ else _
        rw [hh.2.2,ih,h]
        rfl
      · change relative p i (U (history p i l x)) = if writesParity l then _ else _
        rw [hh.1,ih]
      · change relative p i (V (history p i l x)) = if writesParity l then _ else _
        rw [hh.2.1,ih]
      · change relative p i (C (history p i l x)) = if !(writesParity l) then _ else _
        rw [hh.2.2,ih,h]
        exact neg_neg _

end LocalStar.Rootless.RelativePhase
