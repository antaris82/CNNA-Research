import Phase3_0154.ExteriorPackets
import Phase3_0050.EdgeProfiles

open CSR CRing TField TreeR ListOps
namespace LocalStar.Rootless
open Energy FTree Ground

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "C" => r164EdgeCoord

def ffExtraScale (b d : TreeN) : QStar :=
    (natCast (TreeN.succ b) * inv (natCast (r248Arity b))) * inv (natCast (r248Arity d))

theorem ff_extra_scale_ne_zero (b d : TreeN) : ffExtraScale b d ≠ 𝟘 := by
    unfold ffExtraScale
    apply TField.mul_ne_zero'
    · apply TField.mul_ne_zero'
      · exact TField.natCast_succ_ne_zero b
      · exact TOField.inv_ne_zero (TField.natCast_succ_ne_zero (TreeN.succ b))
    · exact TOField.inv_ne_zero (TField.natCast_succ_ne_zero (TreeN.succ d))

def ffExtraEdge (o : N) (b : TreeN) (π : R248Word b) (c : TreeN) : OmegaOrientedEdge TreeN.zero :=
    (omegaSelectedWordNode TreeN.zero o π,c)

theorem ff_fixed_omitted_coord (o : N) (a : OmegaHaarAnchorIndex) (X : H o)
    (hX : P o a X=X) (e : OmegaOrientedEdge TreeN.zero)
    (he : ∀ n, ¬ InL e (omegaSectorEdgeCut TreeN.zero a.root (TreeN.succ (TreeN.succ a.b)) n)) :
    C o X e = 𝟘 := by
    rw [← hX,r164EdgeCoord_drop]
    exact omegaHaarCompletion_reminimize_omittedEdge_zero o a X e he

theorem ff_every_cut_omits_large_label (a : OmegaHaarAnchorIndex)
    (e : OmegaOrientedEdge TreeN.zero) (he : ¬ TreeN.PathLT e.2 (r248Arity a.b)) (n : TreeN) :
    ¬ InL e (omegaSectorEdgeCut TreeN.zero a.root (r248Arity a.b) n) := by
    intro hn
    obtain ⟨_,j,_,hj⟩ := omegaSectorEdgeCut_member TreeN.zero a.root _ n e hn
    exact he ((congrArg Prod.snd hj) ▸ j.lt)

theorem ff_extra_binary_side_dark (o : N) (b : TreeN) (X : H o)
    (hX : P o (r249Base o b) X=X) (e : OmegaOrientedEdge TreeN.zero)
    (he : ¬ TreeN.PathLT e.2 (r248Arity b)) : C o X e=𝟘 :=
    ff_fixed_omitted_coord o (r249Base o b) X hX e
      (ff_every_cut_omits_large_label (r249Base o b) e he)

theorem ff_profile_own_extra_coord (o : N) (b d : TreeN) (hd : TreeN.PathLE b d)
    (w : Child (r248Arity b)) (ρ : R248Word b) (c : Child (r248Arity d))
    (hc : ¬ TreeN.PathLT c.idx (r248Arity b)) :
    C o (r249Profile o b d hd (w::ρ)) (ffExtraEdge o b (w::ρ) c.idx) =
        TreeR.ofQ (ffExtraScale b d) := by
    let π := w::ρ
    let t := ffExtraEdge o b π c.idx
    have hh := p3az_root_extra_edge o b d hd π c hc
    rw [p3d_actual_projection_profile o b d hd] at hh
    change C o (S o (TreeR.ofQ (r249NormSq b (Word.depth π))) (r249Profile o b d hd π)) t =
      TreeR.ofQ (r249NormSq b (Word.depth π)*ffExtraScale b d) at hh
    rw [r164EdgeCoord,omegaHaarCompletion_pair_scale_left,TreeR.ofQ_mul] at hh
    have hv := congrArg (fun z => r249CK b π * z) hh
    rw [← mul_assoc,← mul_assoc (r249CK b π),r249C_kappa,one_mul,one_mul] at hv
    exact hv

theorem ff_profile_other_extra_coord (o : N) (b d : TreeN) (hd : TreeN.PathLE b d)
    (π ρ : R248Word b) (c : TreeN) (h : ¬ ∃ s, π = appL s ρ) :
    C o (r249Profile o b d hd ρ) (ffExtraEdge o b π c) = 𝟘 := by
    apply ff_fixed_omitted_coord o (r249Deep o b d ρ) _ (r249_profile_fixed o b d hd ρ)
    intro n hn
    have hx := r227_cut_parent_in_cone _ _ n _ hn
    exact h ((omegaSelectedCone_iff_suffix TreeN.zero o ρ π).mp hx)

def ffReadExtra (o : N) (b d : TreeN) (π : R248Word b) (c : TreeN) (X : H o) : TreeR QStar :=
    TreeR.ofQ (inv (ffExtraScale b d)) * C o X (ffExtraEdge o b π c)

theorem ff_read_extra_add (o : N) (b d : TreeN) (π : R248Word b) (c : TreeN) (X Y : H o) :
    ffReadExtra o b d π c (A o X Y) =
      ffReadExtra o b d π c X + ffReadExtra o b d π c Y := by
    rw [ffReadExtra,ffReadExtra,ffReadExtra,r164EdgeCoord,
      omegaHaarCompletion_pair_add_left,left_distrib]
    rfl

theorem ff_read_extra_scale (o : N) (b d : TreeN) (π : R248Word b) (c : TreeN)
    (a : TreeR QStar) (X : H o) :
    ffReadExtra o b d π c (S o a X) = a * ffReadExtra o b d π c X := by
    rw [ffReadExtra,ffReadExtra,r164EdgeCoord,omegaHaarCompletion_pair_scale_left,mul_left_comm]
    rfl

theorem ff_read_extra_fixed_zero (o : N) (b d : TreeN) (π : R248Word b)
    (c : Child (r248Arity d)) (hc : ¬ TreeN.PathLT c.idx (r248Arity b)) (X : H o)
    (hX : P o (r249Base o b) X=X) :
    ffReadExtra o b d π c.idx X = 𝟘 := by
    rw [ffReadExtra,ff_extra_binary_side_dark o b X hX _ hc,mul_zero]

theorem ff_read_extra_own (o : N) (b d : TreeN) (hd : TreeN.PathLE b d)
    (w : Child (r248Arity b)) (ρ : R248Word b) (c : Child (r248Arity d))
    (hc : ¬ TreeN.PathLT c.idx (r248Arity b)) :
    ffReadExtra o b d (w::ρ) c.idx (r249Profile o b d hd (w::ρ)) = 𝟙 := by
    rw [ffReadExtra,ff_profile_own_extra_coord o b d hd w ρ c hc,← TreeR.ofQ_mul,
      inv_mul_cancel' (ff_extra_scale_ne_zero b d),TreeR.ofQ_one]

theorem ff_read_extra_other (o : N) (b d : TreeN) (hd : TreeN.PathLE b d)
    (π ρ : R248Word b) (c : TreeN) (h : ¬ ∃ s, π = appL s ρ) :
    ffReadExtra o b d π c (r249Profile o b d hd ρ) = 𝟘 := by
    rw [ffReadExtra,ff_profile_other_extra_coord o b d hd π ρ c h,mul_zero]

theorem ff_edge_coord_rebase (p o : N) (X : H o) (e : OmegaOrientedEdge TreeN.zero) :
    C p (omegaHaarCompletion_rebase o p X) e = C o X e := by
    rw [r164EdgeCoord_drop,r164EdgeCoord_drop,omegaHaarCompletion_rebase_pinned,
      omegaPinnedRealRebase_edgeDrop]

theorem ff_read_combination_dark (o : N) (b d : TreeN) (hd : TreeN.PathLE b d)
    (π : R248Word b) (c : TreeN) (rows : List (R248Word b × TreeR QStar))
    (h : ∀ t, t ∈ rows → ¬ ∃ s, π = appL s t.1) :
    ffReadExtra o b d π c (ffCombination o rows (r249Profile o b d hd)) = 𝟘 := by
    induction rows with
    | nil =>
        rw [ffCombination,ffReadExtra,r164EdgeCoord,omegaHaarCompletion_pair_zero_left,mul_zero]
    | cons t ts ih =>
        rw [ffCombination,ff_read_extra_add,ff_read_extra_scale,
          ff_read_extra_other o b d hd π t.1 c (h t (List.mem_cons_self ..)),mul_zero,zero_add]
        exact ih (fun z hz => h z (List.mem_cons_of_mem _ hz))

theorem ff_read_combination_head (o : N) (b d : TreeN) (hd : TreeN.PathLE b d)
    (w : Child (r248Arity b)) (ρ : R248Word b) (c : Child (r248Arity d))
    (hc : ¬ TreeN.PathLT c.idx (r248Arity b)) (a : TreeR QStar)
    (rows : List (R248Word b × TreeR QStar))
    (h : ∀ t, t ∈ rows → ¬ ∃ s, w::ρ = appL s t.1) :
    ffReadExtra o b d (w::ρ) c.idx
        (ffCombination o (((w::ρ),a)::rows) (r249Profile o b d hd)) = a := by
    rw [ffCombination,ff_read_extra_add,ff_read_extra_scale,
      ff_read_extra_own o b d hd w ρ c hc,mul_one,
      ff_read_combination_dark o b d hd (w::ρ) c.idx rows h,add_zero]

theorem ff_profile_rows_independent_mod_sector (o : N) (b d : TreeN) (hd : TreeN.PathLE b d)
    (c : Child (r248Arity d)) (hc : ¬ TreeN.PathLT c.idx (r248Arity b))
    (rows : List (R248Word b × TreeR QStar))
    (hn : ∀ t, t ∈ rows → t.1 ≠ [])
    (hs : rows.Pairwise (fun i j => ¬ ∃ s, i.1 = appL s j.1))
    (hfix : let x := ffCombination o rows (r249Profile o b d hd)
      P o (r249Base o b) x=x) :
    ∀ t, t ∈ rows → t.2 = 𝟘 := by
    induction rows with
    | nil => exact fun _ h => (List.not_mem_nil h).elim
    | cons t ts ih =>
        obtain ⟨w,a⟩ := t
        cases w with
        | nil => exact (hn ([],a) (List.mem_cons_self ..) rfl).elim
        | cons u us =>
            obtain ⟨ha,hb⟩ := List.pairwise_cons.mp hs
            have hz := ff_read_combination_head o b d hd u us c hc a ts ha
            have hzero := ff_read_extra_fixed_zero o b d (u::us) c hc _ hfix
            have hcoeff : a=𝟘 := hz.symm.trans hzero
            have htail := hfix
            dsimp only [ffCombination] at htail
            rw [hcoeff,omegaHaarCompletion_scale_zero,omegaHaarCompletion_zero_add] at htail
            intro z hzmem
            rcases List.mem_cons.mp hzmem with h | h
            · exact (congrArg Prod.snd h).trans hcoeff
            · exact ih (fun q hq => hn q (List.mem_cons_of_mem _ hq)) hb htail z h

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_edge_coord_rebase
#print axioms LocalStar.Rootless.ff_every_cut_omits_large_label
#print axioms LocalStar.Rootless.ff_extra_binary_side_dark
#print axioms LocalStar.Rootless.ff_extra_scale_ne_zero
#print axioms LocalStar.Rootless.ff_fixed_omitted_coord
#print axioms LocalStar.Rootless.ff_profile_other_extra_coord
#print axioms LocalStar.Rootless.ff_profile_own_extra_coord
#print axioms LocalStar.Rootless.ff_profile_rows_independent_mod_sector
#print axioms LocalStar.Rootless.ff_read_combination_dark
#print axioms LocalStar.Rootless.ff_read_combination_head
#print axioms LocalStar.Rootless.ff_read_extra_add
#print axioms LocalStar.Rootless.ff_read_extra_fixed_zero
#print axioms LocalStar.Rootless.ff_read_extra_other
#print axioms LocalStar.Rootless.ff_read_extra_own
#print axioms LocalStar.Rootless.ff_read_extra_scale
