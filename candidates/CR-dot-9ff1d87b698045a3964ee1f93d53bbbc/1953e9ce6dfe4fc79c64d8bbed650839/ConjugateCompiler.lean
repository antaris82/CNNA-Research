import RebasedMarker

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.ConjugateCompiler

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "Edge" => OmegaOrientedEdge TreeN.zero
local notation "Cut" => OmegaHaarAnchorIndex
local notation "F" => TreeR QStar
local notation "d" => r86C_haarDist
local notation "B" => omegaHaarCompletion_pair
local notation "cap" => MarkerModulus.precision
local notation "run" => PrimitiveConjugateMark.run
local notation "flip" => FiniteMarkerPackets.edgeFlip
local notation "rev" => p3dnReverseWord
local notation "s" => TreeN.succ

structure Mark where
    edge : Edge
    conjugator : List Cut

def ideal (p : N) (g : Mark) (x : H p) : H p :=
    run p g.conjugator (flip p g.edge (run p (rev g.conjugator) x))

def actual (g : Mark) (w : List Cut) : List Cut :=
    appL g.conjugator (appL w (rev g.conjugator))

theorem factor_error (p : N) (g : Mark) (w : List Cut) (x : H p) :
    d p (run p (actual g w) x) (ideal p g x) =
      d p (run p w (run p (rev g.conjugator) x))
        (flip p g.edge (run p (rev g.conjugator) x)) := by
    unfold actual ideal
    rw [PrimitiveConjugateMark.run_append,PrimitiveConjugateMark.run_append,PrimitiveConjugateMark.run_dist]

theorem compile_factor (p : N) (g : Mark) (L : List (H p)) (k : TreeN) :
    ∃ w : List Cut, ∀ x, InL x L → d p (run p w x) (ideal p g x) ≤ cap k := by
    obtain ⟨w,hw⟩ := RebasedMarker.arbitrary_edge p g.edge
      (mapL (run p (rev g.conjugator)) L) k
    refine ⟨actual g w,fun x hx => ?_⟩
    rw [factor_error]
    exact hw _ (inL_mapL _ hx)

def program (p : N) : List Mark → H p → H p
    | [], x => x
    | g::gs, x => ideal p g (program p gs x)

theorem compile_program (p : N) (G : List Mark) (L : List (H p)) (k : TreeN) :
    ∃ w : List Cut, ∀ x, InL x L → d p (run p w x) (program p G x) ≤ cap k := by
    induction G generalizing k with
    | nil =>
      refine ⟨[],fun x _ => ?_⟩
      change d p x x ≤ cap k
      rw [(r86C_haarDist_zero_iff p x x).mpr rfl]
      exact TreeR.ofQ_le_ofQ (eps_nonneg k)
    | cons g gs ih =>
      obtain ⟨v,hv⟩ := ih (s k)
      obtain ⟨w,hw⟩ := compile_factor p g (mapL (program p gs) L) (s k)
      refine ⟨appL w v,fun x hx => ?_⟩
      rw [PrimitiveConjugateMark.run_append]
      change d p (run p w (run p v x)) (ideal p g (program p gs x)) ≤ cap k
      apply TreeR.le_trans (r87C_haarDist_triangle p _ (run p w (program p gs x)) _)
      rw [← FiniteMarker.cap_double k, PrimitiveConjugateMark.run_dist]
      exact TreeR.add_le_add (hv x hx) (hw _ (inL_mapL _ hx))

theorem run_difference (p : N) (w : List Cut) (x y : H p) :
    run p w (omegaHaarCompletion_difference p x y) =
      omegaHaarCompletion_difference p (run p w x) (run p w y) := by
    unfold omegaHaarCompletion_difference
    change run p w (omegaHaarCompletion_add p x (omegaHaarCompletion_neg p y)) = _
    unfold PrimitiveConjugateMark.run
    rw [r181ResponseEval_add, ← PrimitiveConjugateMark.scale_neg p y,
      r181ResponseEval_scale, PrimitiveConjugateMark.scale_neg]

theorem ideal_rank (p : N) (g : Mark) (x : H p) :
    ideal p g x = ffOutletRankReflection p omegaRealTwo
      (run p g.conjugator (r163EdgeUnit p g.edge)) x := by
    unfold ideal
    rw [StrongMarker.flip_rank]
    unfold ffOutletRankReflection
    rw [run_difference,PrimitiveConjugateMark.run_reverse_right]
    change omegaHaarCompletion_difference p x
      (r181ResponseEval p (p3dkPrimitiveWordExpr g.conjugator)
        (omegaHaarCompletion_scale p
          (omegaRealTwo * B p (r163EdgeUnit p g.edge) (run p (rev g.conjugator) x))
          (r163EdgeUnit p g.edge))) = _
    rw [r181ResponseEval_scale]
    have h := p3dk_primitive_word_pair p g.conjugator
      (r163EdgeUnit p g.edge) (run p (rev g.conjugator) x)
    change B p (run p g.conjugator (r163EdgeUnit p g.edge))
      (run p g.conjugator (run p (rev g.conjugator) x)) = _ at h
    rw [PrimitiveConjugateMark.run_reverse_right] at h
    rw [← h]
    rfl

end LocalStar.Rootless.ConjugateCompiler
