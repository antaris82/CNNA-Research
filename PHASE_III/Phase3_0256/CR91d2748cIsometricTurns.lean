import Phase3_0256.CR91d2748cMirrorEstimate
import Phase3_0256.CR91d2748cMirrorWord
import Phase3_0256.CR91d2748cTurnMirrors
import Phase3_0255.CR20b40093MixedAnchors

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent (Ports)
open CNNA.MarkCoupling CNNA.FiniteTurns
open CNNA.MirrorWord (Word)

namespace CNNA.IsometricTurns

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "K" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "Q" => r73HaarSqDist
local notation "M" => ffOutletRankReflection
local notation "C" => r173RotationCoord
local notation "bar" => r173RotationInv
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable (p : N)

def Synth (f : V p → V p) : Prop := ∀ k, ∃ g, Word p g ∧
    ∀ x, Q p (f x) (g x) ≤ tol k*E p x

theorem identity : Synth p id := by
    intro k
    refine ⟨_,.identity,fun x => ?_⟩
    rw [MarkGap.sq,add_neg_cancel]
    exact (nonneg_iff _).2 (rnonneg_mul ((nonneg_iff _).1 (tol_nonneg k))
        ((nonneg_iff _).1 (omegaHaarCompletion_energy_nonneg p x)))

theorem mirror (u : V p) (a : K) (h : a*B p u u=𝟙+𝟙) : Synth p (M p a u) := by
    intro k
    obtain ⟨v,b,hm,hb,he⟩ := MirrorEstimate.approx p u a h k
    exact ⟨_,.mirror hm hb,he⟩

theorem compose {f g : V p → V p} (hf : Synth p f) (hg : Synth p g)
    (hi : MarkDynamics.isom p g) : Synth p (fun x => g (f x)) := by
    intro k
    obtain ⟨u,hu,eu⟩ := hf (s (s k))
    obtain ⟨v,hv,ev⟩ := hg (s (s k))
    refine ⟨_,.compose hu hv,fun x => ?_⟩
    have e := ev (u x)
    rw [← omegaHaarCompletion_pair_self,MirrorWord.pair p hu,
        omegaHaarCompletion_pair_self] at e
    apply two_errors _ _ _ _ k (p3j_sqdist_triangle_bound p _ (g (u x)) _) _ e
    rw [MarkDynamics.distance p g hi]
    exact eu x

theorem rotation (u v : V p) (h : r170OrthonormalFrame p u v)
    (q : C) (hq : r173RotationUnit q) : Synth p (r174AmbientRotation p u v q) := by
    obtain ⟨x,y,a,b,hx,hy,e⟩ := TurnMirrors.factor p u v h q hq
    rw [funext e]
    exact compose p (mirror p x a hx) (mirror p y b hy)
        (fun z w => ff_outlet_rank_pair p b y z w hy)

theorem contact {f : V p → V p} (hf : Word p f) (x : V p)
    {allow : OmegaHaarAnchorIndex → Prop} (h : MixedAnchors.Block p allow x (f x)) : f x = x := by
    obtain ⟨l,hl⟩ := MirrorWord.common p hf
    exact MixedAnchors.finite_rigid p h ⟨l,hl x⟩

theorem bounded {f : V p → V p} (hf : Word p f) (x : V p)
    (b : TreeN) (h : MixedAnchors.Approx p b x (f x)) : f x = x := by
    obtain ⟨l,hl⟩ := MirrorWord.common p hf
    exact MixedAnchors.approx_rigid p b h ⟨l,hl x⟩

variable (c : Ports) (b : TreeN) (t : K) (weak : Bool)
local notation "r" => (cl104A b * cl104A b)
local notation "R" => turn p c b t weak

theorem sweep_word (ht : (𝟙+r)*t=𝟙) (q : C) (hq : r173RotationUnit q)
    (j m : TreeN) : Synth p (sweep p c b t weak q j m) := by
    induction m with
    | nil => exact identity p
    | cons hd m ih =>
      have h := FiniteTurns.frame p c b t weak ht m j
      exact compose p (f := sweep p c b t weak q j m) (g := spin p c b t weak q m j) ih (rotation p _ _ h q hq)
        (fun x y => r174AmbientRotation_pair p _ _ x y h q hq)

theorem realize (ht : (𝟙+r)*t=𝟙) (q : C) (hq : r173RotationUnit q) (n : TreeN) :
    Synth p (R q n) := sweep_word p c b t weak ht q hq n (s (n+n))

theorem both (ht : (𝟙+r)*t=𝟙) (q : C) (hq : r173RotationUnit q) (n k : TreeN) :
    ∃ f g, Word p f ∧ Word p g ∧ (∀ x, g (f x) = x) ∧ (∀ x, f (g x) = x) ∧
       (∀ x, Q p (R q n x) (f x) ≤ tol k*E p x) ∧
       (∀ x, Q p (R (bar q) n x) (g x) ≤ tol k*E p x) := by
    obtain ⟨f,hf,ef⟩ := realize p c b t weak ht q hq n k
    obtain ⟨g,hg,hgf,hfg⟩ := MirrorWord.inverse p hf
    refine ⟨f,g,hf,hg,hgf,hfg,ef,fun x => ?_⟩
    have h := ef (g x)
    rw [hfg,← omegaHaarCompletion_pair_self,MirrorWord.pair p hg,
        omegaHaarCompletion_pair_self] at h
    rw [p3g_sqdist_symm,← FiniteTurns.inverse p c b t weak ht q hq n (g x),
        MarkDynamics.distance p _ (FiniteTurns.pair p c b t weak ht _ (r173Rotation_inv_unit q hq) n)]
    exact h

end CNNA.IsometricTurns
