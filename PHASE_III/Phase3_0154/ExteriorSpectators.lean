import Phase3_0154.ExteriorSeamedRelay

open CSR CRing TField TreeR ListOps
namespace LocalStar.Rootless
open Energy FTree Ground

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_rebase
local notation "R" => omegaHaarCompletion_reflection
local notation "P" => omegaHaarCompletion_reminimize
local notation "G" => omegaHaarCompletion_neg
local notation "Z" => omegaHaarCompletion_zero
local notation "W" => R248Word TreeN.zero
local notation "e" => p3daBinaryMode
local notation "c₀" => p3daBinaryChild
local notation "c₁" => cnnaBinaryOne

def ffModeAt (p o : N) (w : W) : H p := B o p (e o w)

def ffStrictAbove {α : Type} (w v : List α) : Prop :=
    ∃ s : List α, ∃ c : α, v = appL (appL s [c]) w

def ffIncomparable {α : Type} (w v : List α) : Prop :=
    (¬ ∃ s : List α, w = appL s v) ∧ (¬ ∃ s : List α, v = appL s w)

theorem ff_no_ancestor_reflect (o : N) (b d : TreeN) (hd : TreeN.PathLE b d)
    (w π : R248Word b) (A : TreeN → QStar)
    (hA : FinSum.sumC (r248Arity b) (fun j => A j.idx) = 𝟘)
    (hn : ¬ffStrictAbove w π) :
    R o (r249Deep o b d π) (r249Block o b w A) = r249Block o b w A ∨
    R o (r249Deep o b d π) (r249Block o b w A) = G o (r249Block o b w A) := by
    rcases r249_trichotomy o b π w with h | h | h
    · obtain ⟨u,hu⟩ := h
      rw [hu]
      exact Or.inl (r234_reflection_fixed o _ _ (r249_block_below_fixed o b d hd π u A hA))
    · exact (hn h).elim
    · exact Or.inr (r234_reflection_zero_mode o _ _ (r249_block_disjoint_zero o b d π w A hA h))

theorem ff_depth_no_ancestor {α : Type} (w π : List α) (h : TreeN.PathLE (LocalStar.countL π) (LocalStar.countL w)) :
    ¬ffStrictAbove w π := by
    intro hh
    obtain ⟨s,c,hc⟩ := hh
    have he : LocalStar.countL π = LocalStar.countL w + TreeN.succ (LocalStar.countL s) := by
        rw [hc,LocalStar.countL_appL,LocalStar.countL_appL]
        change (LocalStar.countL s + TreeN.one) + LocalStar.countL w = _
        rw [TreeN.add_comm (LocalStar.countL s + TreeN.one) (LocalStar.countL w),TreeN.add_one]
    rw [he] at h
    exact TreeN.not_lt_of_le h (TreeN.lt_add_succ _ _)

theorem ff_incomparable_no_ancestor (o : N) (w v s : W) (h : ffIncomparable w v) :
    ¬ffStrictAbove w (appL s v) := by
    intro hh
    obtain ⟨t,c,ht⟩ := hh
    have hu := (omegaSelectedCone_iff_suffix TreeN.zero o w (appL s v)).mpr ⟨appL t [c],ht⟩
    have hv := (omegaSelectedCone_iff_suffix TreeN.zero o v (appL s v)).mpr ⟨s,rfl⟩
    rcases omegaSelectedCone_overlap_comparable TreeN.zero o w v _ hu hv with hc | hc
    · exact h.1 hc
    · exact h.2 hc

def ffLocalPath : CNNAExterior.Letter → W
    | .base => []
    | .childL => [c₀]
    | .childR => [c₁]
    | .outerL => [c₀,c₀]
    | .outerR => [c₀,c₁]

def ffLocalArity : CNNAExterior.Letter → TreeN
    | .outerL => TreeN.two
    | .outerR => TreeN.two
    | _ => TreeN.zero

theorem ff_local_depth (v w : W) (g : CNNAExterior.Letter)
    (h : TreeN.PathLE (LocalStar.countL v + TreeN.two) (LocalStar.countL w)) :
    TreeN.PathLE (LocalStar.countL (appL (ffLocalPath g) v)) (LocalStar.countL w) := by
    rw [LocalStar.countL_appL]
    have hg : TreeN.PathLE (LocalStar.countL (ffLocalPath g)) TreeN.two := by cases g <;> decide +kernel
    apply TreeN.le_trans (TreeN.add_le_add_right (LocalStar.countL v) hg)
    rw [TreeN.add_comm TreeN.two (LocalStar.countL v)]
    exact h

theorem ff_cut_reanchor (o : N) (v : W) (g : CNNAExterior.Letter) :
    p3exCut (omegaSelectedWordNode TreeN.zero o v) g =
      r249Deep o TreeN.zero (ffLocalArity g) (appL (ffLocalPath g) v) := by
    cases g <;> rfl

theorem ff_letter_spectator (p o : N) (v w : W) (g : CNNAExterior.Letter)
    (hs : ffIncomparable w v ∨ TreeN.PathLE (LocalStar.countL v + TreeN.two) (LocalStar.countL w)) :
    ∃ s : Bool,
      R p (p3exCut (omegaSelectedWordNode TreeN.zero o v) g) (ffModeAt p o w) =
        ffSigned p s (ffModeAt p o w) := by
    let π := appL (ffLocalPath g) v
    let d := ffLocalArity g
    have hn : ¬ffStrictAbove w π := by
      rcases hs with hi | hh
      · exact ff_incomparable_no_ancestor o w v (ffLocalPath g) hi
      · exact ff_depth_no_ancestor w π (ff_local_depth v w g hh)
    have hr : R p (p3exCut (omegaSelectedWordNode TreeN.zero o v) g) (ffModeAt p o w) =
        B o p (R o (r249Deep o TreeN.zero d π) (e o w)) := by
      exact (congrArg (fun a => R p a (ffModeAt p o w)) (ff_cut_reanchor o v g)).trans
        (omegaHaarCompletion_reflection_rebase o p (r249Deep o TreeN.zero d π) (e o w)).symm
    rcases ff_no_ancestor_reflect o TreeN.zero d (TreeN.zero_le _) w π
        (r249Amplitude TreeN.zero c₀) (r249_amp_balanced _ _) hn with h | h
    · change R o (r249Deep o TreeN.zero d π) (e o w) = e o w at h
      exact ⟨false,hr.trans (congrArg (B o p) h)⟩
    · change R o (r249Deep o TreeN.zero d π) (e o w) = G o (e o w) at h
      exact ⟨true,hr.trans ((congrArg (B o p) h).trans (omegaHaarCompletion_rebase_neg o p (e o w)))⟩

theorem ff_signed_word (p : N) (cuts : List OmegaHaarAnchorIndex) (x : H p)
    (h : ∀ a, a ∈ cuts → ∃ b : Bool, R p a x = ffSigned p b x) :
    ∃ b : Bool, p3exRunCuts p cuts x = ffSigned p b x := by
    induction cuts with
    | nil => exact ⟨false,rfl⟩
    | cons a cuts ih =>
        obtain ⟨b,hb⟩ := h a (List.mem_cons_self ..)
        obtain ⟨c,hc⟩ := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
        refine ⟨Bool.xor b c,?_⟩
        calc
          _ = p3exRunCuts p cuts (R p a x) := rfl
          _ = p3exRunCuts p cuts (ffSigned p b x) := congrArg (p3exRunCuts p cuts) hb
          _ = ffSigned p b (p3exRunCuts p cuts x) := ffRunSign p cuts b x
          _ = ffSigned p b (ffSigned p c x) := congrArg (ffSigned p b) hc
          _ = _ := ffSignCompose p b c x

theorem ff_word_spectator (p o : N) (v w : W) (gs : List CNNAExterior.Letter)
    (hs : ffIncomparable w v ∨ TreeN.PathLE (LocalStar.countL v + TreeN.two) (LocalStar.countL w)) :
    ∃ s : Bool,
      p3exRunCuts p (gs.map (p3exCut (omegaSelectedWordNode TreeN.zero o v))) (ffModeAt p o w) =
        ffSigned p s (ffModeAt p o w) := by
    apply ff_signed_word
    intro a ha
    obtain ⟨g,_,hg⟩ := List.mem_map.mp ha
    subst a
    exact ff_letter_spectator p o v w g hs

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_cut_reanchor
#print axioms LocalStar.Rootless.ff_depth_no_ancestor
#print axioms LocalStar.Rootless.ff_incomparable_no_ancestor
#print axioms LocalStar.Rootless.ff_letter_spectator
#print axioms LocalStar.Rootless.ff_local_depth
#print axioms LocalStar.Rootless.ff_no_ancestor_reflect
#print axioms LocalStar.Rootless.ff_signed_word
#print axioms LocalStar.Rootless.ff_word_spectator
