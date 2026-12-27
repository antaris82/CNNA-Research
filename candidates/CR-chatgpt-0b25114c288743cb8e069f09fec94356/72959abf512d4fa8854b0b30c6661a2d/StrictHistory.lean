import PreferenceMargin

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open LocalStar.Rootless.JoinedMean LocalStar.Rootless.JoinedStar
open CNNA.RadiativeStability (read_positive read_negative)
open CNNA.SignedResponseRead
open CNNA.SixArm (Site)
open CNNA.InfiniteBlocks (trim)

namespace CNNA.PreferenceMargin

local notation "o" => TreeN.zero
local notation "F" => TreeR QStar
variable (p : OmegaNode o) (i : Child (r248Arity o))
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "B" => omegaHaarCompletion_pair p
local notation "run" => Alternate.execute p i
local notation "U" => W0 p
local notation "V" => W1 p i
local notation "J" => ConflictDynamics.cost p i
local notation "g" => value p i
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

def margin (x y : H) := bound p x y + bound p x y

theorem word_error (x y : H) (w : List Bool) :
    SComplex.absR (g (run x w) + -g (run y w)) ≤ margin p x y := by
    have h := error p i (run x w) (run y w)
    have ht := bound_iso p (fun z => run z w) (WordTransport.word_pair p i w) x y
    rw [ht] at h
    exact h

def valid (x : H) (e : F) : List Bool → Prop
    | [] => True
    | false::w => valid x e w ∧ e < g (run x w)
    | true::w => valid x e w ∧ g (run x w) + e < 𝟘

theorem rule (x : H) (w : List Bool) :
    (valid p i x 𝟘 (false::w) ↔ valid p i x 𝟘 w ∧ J (U (run x w)) < J (V (run x w))) ∧
    (valid p i x 𝟘 (true::w) ↔ valid p i x 𝟘 w ∧ J (V (run x w)) < J (U (run x w))) := by
    rw [valid,valid,add_zero,value,prefer_parent,prefer_child]
    exact ⟨Iff.rfl,Iff.rfl⟩

theorem transport (x y : H) (w : List Bool) (h : valid p i x (margin p x y) w) :
    valid p i y 𝟘 w := by
    induction w with
    | nil => exact True.intro
    | cons b w ih =>
        have ht := word_error p i x y w
        cases b
        · rw [valid] at h ⊢
          refine ⟨ih h.1,read_positive _ _ _ 𝟘 ht ?_⟩
          rw [zero_add]
          exact h.2
        · rw [valid] at h ⊢
          rw [add_zero,← neg_zero]
          apply And.intro (ih h.1)
          apply read_negative _ _ _ 𝟘 ht
          rw [neg_zero]
          exact h.2

theorem unique (x : H) (w v : List Bool) (hw : valid p i x 𝟘 w) (hv : valid p i x 𝟘 v)
    (hlen : w.length = v.length) : w = v := by
    induction w generalizing v with
    | nil =>
        cases v with
        | nil => rfl
        | cons a t => exact False.elim (Nat.noConfusion hlen)
    | cons b w ih =>
        cases v with
        | nil => exact False.elim (Nat.noConfusion hlen)
        | cons a t =>
            have ht : w.length = t.length := Nat.succ.inj hlen
            cases b <;> cases a <;> simp only [valid] at hw hv
            · rw [ih t hw.1 hv.1 ht]
            · rw [add_zero] at hv
              rw [ih t hw.1 hv.1 ht] at hw
              exact False.elim (TreeR.lt_irrefl _ (TreeR.lt_trans hw.2 hv.2))
            · rw [add_zero] at hw
              rw [ih t hw.1 hv.1 ht] at hw
              exact False.elim (TreeR.lt_irrefl _ (TreeR.lt_trans hv.2 hw.2))
            · rw [ih t hw.1 hv.1 ht]

theorem cut_history (x : H) (c : Site) (d : TreeN) (w : List Bool)
    (hw : valid p i x (margin p x (trim p c x d)) w) :
    valid p i (trim p c x d) 𝟘 w ∧
      ∀ v, valid p i (trim p c x d) 𝟘 v → w.length = v.length → w = v := by
    have h := transport p i x (trim p c x d) w hw
    exact ⟨h,fun v hv => unique p i _ w v h hv⟩

theorem need_margin :
    ∃ x : H, 𝟘 < J x ∧ ¬ valid p i x 𝟘 [false] ∧ ¬ valid p i x 𝟘 [true] := by
    obtain ⟨x,_,hp,hu,hv⟩ := ProspectiveConflict.positive_tie p i
    refine ⟨x,hp,?_,?_⟩
    · intro h
      have g₁ : J (U x) < J (V x) := ((rule p i x []).1.mp h).2
      rw [hu,hv] at g₁
      exact TreeR.lt_irrefl _ g₁
    · intro h
      have g₁ : J (V x) < J (U x) := ((rule p i x []).2.mp h).2
      rw [hu,hv] at g₁
      exact TreeR.lt_irrefl _ g₁

end CNNA.PreferenceMargin
