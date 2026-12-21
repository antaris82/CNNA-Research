import Phase3_0117.PlaneConnectivity
import Phase3_0175.GenesisExteriorOutlet
import Phase3_0172.GenesisBilateralBuffer

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless

namespace CNNA.AncestorSynthesis

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
local notation "E" => r181ResponseEval

variable (p v : N) (b : TreeN) (c : Child (r248Arity b))

def weight : F := TreeR.ofQ (inv (r249P b))

def ancestor (n : TreeN) : V p :=
    p3cxEtaAt p ⟨v,b⟩ (ffBufferWord b c n).tail

def buffer (n : TreeN) : V p :=
    ffBufferMode p v b (ffBufferWord b c n)

local notation "u" => ancestor p v b c
local notation "w" => buffer p v b c
local notation "k" => weight b

theorem overlap (n : TreeN) : B p (u (s n)) (u n) ≠ 𝟘 := by
    cases n with
    | nil => exact p3do_eta_parent_overlap_at p ⟨v,b⟩ (ffBufferWord b c o).head c []
    | cons h n =>
        cases h
        exact p3do_eta_parent_overlap_at p ⟨v,b⟩ (ffBufferWord b c o).head
          (ffBufferWord b c o).head (ffBufferWord b c n).tail

theorem overlap_value (n : TreeN) : B p (u (s n)) (u n) = k * B p (u n) (u n) := by
    change B p (p3cxEtaAt p ⟨v,b⟩ ((ffBufferWord b c n).head :: (ffBufferWord b c n).tail))
        (p3cxEtaAt p ⟨v,b⟩ (ffBufferWord b c n).tail) = _
    unfold ancestor weight
    rw [p3cx_eta_at_pair,p3cx_eta_at_pair,p3cw_eta_parent_pair,r249_eta_norm,TreeR.ofQ_mul]

theorem expand (n : TreeN) : u (s n) = A p (S p k (u n)) (w n) := by
    change p3cxEtaAt p ⟨v,b⟩ ((ffBufferWord b c n).head :: (ffBufferWord b c n).tail) = _
    unfold p3cxEtaAt
    rw [r249_eta_cons,omegaHaarCompletion_rebase_add,omegaHaarCompletion_rebase_scale]
    rfl

theorem subtract (n : TreeN) : w n = D p (u (s n)) (S p k (u n)) := by
    apply omegaHaarCompletion_pair_ext p
    intro x
    rw [expand,omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
        add_comm _ (B p x (w n)),add_assoc,add_neg_cancel,add_zero]

theorem read (n : TreeN) (x : V p) :
    B p (w n) x = B p (u (s n)) x + -(k * B p (u n) x) := by
    rw [subtract,omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_scale_left]

theorem orthogonal (n : TreeN) : B p (w n) (u n) = 𝟘 := by
    rw [read,overlap_value,add_neg_cancel]

theorem read_equal (n : TreeN) (x y : V p)
    (h₁ : B p (u n) x = B p (u n) y)
    (h₂ : B p (u (s n)) x = B p (u (s n)) y) :
    B p (w n) x = B p (w n) y := by
    rw [read,read,h₁,h₂]

theorem equality_test (n : TreeN) (x y : V p) :
    (B p (u n) x = B p (u n) y ∧ B p (u (s n)) x = B p (u (s n)) y) ↔
    (B p (u n) x = B p (u n) y ∧ B p (w n) x = B p (w n) y) := by
    constructor
    · exact fun h => ⟨h.1,read_equal p v b c n x y h.1 h.2⟩
    · rintro ⟨h₁,h₂⟩
      refine ⟨h₁,?_⟩
      rw [expand,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_left,
          omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_left,h₁,h₂]

theorem root_silent (e : Child (r248Arity b)) (m : TreeN) :
    B p (u o) (buffer p v b e m) = 𝟘 := by
    change B p (omegaHaarCompletion_rebase v p (r249Eta v b [c]))
        (omegaHaarCompletion_rebase v p (r249Eval v b (ffBufferWord b e m).tail
            (ffBufferWord b e m).head)) = _
    rw [r252_rebase_pair,p3cw_eta_root]
    apply r249_block_pair_distinct
    · exact r249_amp_balanced _ _
    · exact r249_amp_balanced _ _
    · cases m <;> exact fun h => nomatch h

theorem arm_silent (e : Child (r248Arity b)) (h : c ≠ e) (n m : TreeN) :
    B p (u n) (buffer p v b e m) = 𝟘 := by
    induction n with
    | nil => exact root_silent p v b c e m
    | cons h₀ n ih =>
        cases h₀
        change B p (u (s n)) _ = _
        rw [expand,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,ih,
            mul_zero,zero_add]
        exact ff_buffer_arms_orthogonal p v b c e h n m

theorem self_read (n : TreeN) : B p (u (s n)) (w n) = 𝟙 := by
    rw [expand,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
        omegaHaarCompletion_pair_comm _ (u n) _,orthogonal,mul_zero,zero_add]
    exact (ff_buffer_arm_gram p v b c).1 n

theorem innovation_read (n : TreeN) : B p (u (s n)) (w (s n)) = 𝟘 :=
    (omegaHaarCompletion_pair_comm _ _ _).trans (orthogonal p v b c _)

def linked (r x : V p) : Prop :=
    ∃ T : R181ResponseExpr, ∀ z, E p T z = p3jrDyad p x r z

theorem buffer_link (n : TreeN) (e : Child (r248Arity b)) (m : TreeN) :
    linked p (w n) (buffer p v b e m) :=
    ⟨p3jbBlockDyad p ⟨v,b⟩ (ffBufferWord b e m) (ffBufferWord b c n),
        p3jb_block_dyad p ⟨v,b⟩ (ffBufferWord b e m) (ffBufferWord b c n)⟩

theorem link_scale {r x : V p} (a : F) (hx : linked p r x) : linked p r (S p a x) := by
    obtain ⟨T,hT⟩ := hx
    refine ⟨.scale a T,fun z => ?_⟩
    change S p a (E p T z) = _
    rw [hT,p3jrDyad,p3jrDyad,omegaHaarCompletion_scale_mul,omegaHaarCompletion_scale_mul,mul_comm]

theorem link_add {r x y : V p} (hx : linked p r x) (hy : linked p r y) :
    linked p r (A p x y) := by
    obtain ⟨T,hT⟩ := hx
    obtain ⟨U,hU⟩ := hy
    refine ⟨.sum T U,fun z => ?_⟩
    change A p (E p T z) (E p U z) = _
    rw [hT,hU]
    apply omegaHaarCompletion_pair_ext p
    intro a
    simp only [p3jrDyad,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        left_distrib]

theorem dyad {r x y : V p} (hr : B p r r = 𝟙) (hx : linked p r x) (hy : linked p r y) :
    linked p y x := by
    obtain ⟨T,hT⟩ := hx
    obtain ⟨U,hU⟩ := hy
    refine ⟨.product T (r181ResponseStar U),fun z => ?_⟩
    change E p T (E p (r181ResponseStar U) z) = _
    rw [p3jr_star_dyad p U y r hU,hT]
    unfold p3jrDyad
    rw [omegaHaarCompletion_pair_scale_right,hr,mul_one]

theorem rank_expr {r x : V p} (a : F) (hr : B p r r = 𝟙) (hx : linked p r x) :
    ∃ T : R181ResponseExpr, ∀ z, E p T z = ffOutletRankReflection p a x z := by
    obtain ⟨T,hT⟩ := dyad p hr hx hx
    refine ⟨.sum .unit (.scale (-a) T),fun z => ?_⟩
    change A p z (S p (-a) (E p T z)) = _
    rw [hT]
    apply omegaHaarCompletion_pair_ext p
    intro y
    rw [ffOutletRankReflection,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_add_right,p3jrDyad,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,neg_mul,mul_assoc]

end CNNA.AncestorSynthesis
