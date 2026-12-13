import Phase3_0154.ExteriorComputablePhases

open CSR CRing TField TreeR ListOps
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "W" => R248Word TreeN.zero

private theorem park_parent_match {α : Type} (x : α) (w station : List α)
    (h : ∃ t, x :: w = appL t station) (hLen : LocalStar.countL w = LocalStar.countL station) :
    w = station := by
    obtain ⟨t,ht⟩ := h
    have hl := congrArg LocalStar.countL ht
    rw [LocalStar.countL_appL,← hLen] at hl
    change TreeN.one + LocalStar.countL w = LocalStar.countL t + LocalStar.countL w at hl
    have hone := TreeN.add_right_cancel hl
    cases t with
    | nil => cases hone
    | cons a t =>
        change TreeN.succ TreeN.zero = TreeN.succ (LocalStar.countL t) at hone
        have hz : LocalStar.countL t = TreeN.zero := by injection hone with _ h; exact h.symm
        cases t with
        | nil => exact (List.cons.inj ht).2
        | cons b t => cases hz

theorem ff_park_distinct_parent_quiet {α : Type} (x : α) (w station : List α)
    (hLen : LocalStar.countL w = LocalStar.countL station) (hne : w ≠ station) :
    ffIncomparable (x :: w) station := by
    constructor
    · exact fun h => hne (park_parent_match x w station h hLen)
    · intro h
      obtain ⟨t,ht⟩ := h
      have hl := congrArg LocalStar.countL ht
      rw [LocalStar.countL_appL,← hLen,TreeN.add_comm (LocalStar.countL t)] at hl
      change LocalStar.countL w = TreeN.succ (LocalStar.countL w) + LocalStar.countL t at hl
      have hp := TreeN.lt_of_lt_of_le (TreeN.lt_succ_self (LocalStar.countL w)) (TreeN.le_add _ (LocalStar.countL t))
      exact (TreeN.ne_of_lt hp) hl

theorem ff_park_path_quiet {α : Type} (x y : α) (w v station : List α)
    (hLen : LocalStar.countL w = LocalStar.countL v) (hne : w ≠ v)
    (h : ∃ t, y :: v = appL t station) (hsize : TreeN.PathLE (LocalStar.countL station) (LocalStar.countL v)) :
    ffIncomparable (x :: w) station ∨ TreeN.PathLE (LocalStar.countL station + TreeN.two) (LocalStar.countL (x :: w)) := by
    rcases TreeN.eq_or_lt_of_le hsize with he | ht
    · have hp := park_parent_match y v station h he.symm
      subst station
      exact Or.inl (ff_park_distinct_parent_quiet x w v hLen hne)
    · apply Or.inr
      have hs := TreeN.succ_le_of_lt ht
      change TreeN.PathLE (LocalStar.countL station + TreeN.two) (TreeN.succ (LocalStar.countL w))
      rw [hLen,TreeN.add_succ,TreeN.add_one]
      exact TreeN.PathLE.succ_le _ _ hs

theorem ff_park_path_spectator (p o : N) (a b : W) (x y : Child (r248Arity TreeN.zero))
    (hop : FFHop) (hLen : LocalStar.countL a = LocalStar.countL b) (hne : a ≠ b)
    (h : ∃ t, y :: b = appL t hop.station) (hsize : TreeN.PathLE (LocalStar.countL hop.station) (LocalStar.countL b)) :
    ∃ sign, p3exRunCuts p (hop.cuts o) (ffModeAt p o (x :: a)) =
        ffSigned p sign (ffModeAt p o (x :: a)) :=
    ff_stage_spectator p o hop (x :: a) (ff_park_path_quiet x y a b hop.station hLen hne h hsize)

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_park_distinct_parent_quiet
#print axioms LocalStar.Rootless.ff_park_path_quiet
#print axioms LocalStar.Rootless.ff_park_path_spectator
