import Phase3_0154.ExteriorEdgeDecoding

open CSR CRing TField TreeR ListOps
namespace LocalStar.Rootless
open Energy FTree Ground

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero

structure FFMixedProfileRow (b : TreeN) where
    partner : TreeN
    bigger : TreeN.PathLT b partner
    head : Child (r248Arity b)
    tail : R248Word b
    coeff : TreeR QStar

def FFMixedProfileRow.word {b : TreeN} (r : FFMixedProfileRow b) : R248Word b :=
    r.head :: r.tail

def FFMixedProfileRow.marker {b : TreeN} (r : FFMixedProfileRow b) :
    Child (r248Arity r.partner) :=
    ⟨TreeN.succ r.partner, TreeN.lt_succ_self _⟩

theorem ff_mixed_marker_omitted {b : TreeN} (r : FFMixedProfileRow b)
    (d : TreeN) (hd : TreeN.PathLT d r.partner) :
    ¬ TreeN.PathLT r.marker.idx (r248Arity d) := by
    intro h
    change TreeN.PathLT (TreeN.succ r.partner) (TreeN.succ (TreeN.succ d)) at h
    have hab := TreeN.le_of_lt_succ h
    have hx : TreeN.PathLT (TreeN.succ d) (TreeN.succ r.partner) :=
        TreeN.PathLT.succ_lt _ _ hd
    exact (TreeN.lt_irrefl _) (TreeN.lt_of_lt_of_le hx hab)

def FFMixedProfileRow.profile (o : N) {b : TreeN} (r : FFMixedProfileRow b) : H o :=
    r249Profile o b r.partner (TreeN.le_of_lt r.bigger) r.word

def FFMixedProfileRow.read (o : N) {b : TreeN} (r : FFMixedProfileRow b)
    (x : H o) : TreeR QStar :=
    ffReadExtra o b r.partner r.word r.marker.idx x

def FFMixedProfileRow.before {b : TreeN} (r s : FFMixedProfileRow b) : Prop :=
    TreeN.PathLT s.partner r.partner ∨ ¬ ∃ t, r.word = appL t s.word

theorem ff_mixed_read_own (o : N) {b : TreeN} (r : FFMixedProfileRow b) :
    r.read o (r.profile o) = 𝟙 :=
    ff_read_extra_own o b r.partner (TreeN.le_of_lt r.bigger) r.head r.tail r.marker
        (ff_mixed_marker_omitted r b r.bigger)

theorem ff_mixed_read_base (o : N) {b : TreeN} (r : FFMixedProfileRow b)
    (x : H o) (hx : P o (r249Base o b) x = x) : r.read o x = 𝟘 :=
    ff_read_extra_fixed_zero o b r.partner r.word r.marker
        (ff_mixed_marker_omitted r b r.bigger) x hx

theorem ff_mixed_read_other (o : N) {b : TreeN} (r s : FFMixedProfileRow b)
    (h : r.before s) : r.read o (s.profile o) = 𝟘 := by
    rcases h with h | h
    · have hzero := ff_fixed_omitted_coord o (r249Deep o b s.partner s.word) (s.profile o)
          (r249_profile_fixed o b s.partner (TreeN.le_of_lt s.bigger) s.word)
          (ffExtraEdge o b r.word r.marker.idx)
          (ff_every_cut_omits_large_label _ _ (ff_mixed_marker_omitted r s.partner h))
      rw [FFMixedProfileRow.read,ffReadExtra,hzero,mul_zero]
    · rw [FFMixedProfileRow.read,ffReadExtra,FFMixedProfileRow.profile,
          ff_profile_other_extra_coord o b s.partner (TreeN.le_of_lt s.bigger)
              r.word s.word r.marker.idx h,mul_zero]

def ffMixedCombination (o : N) {b : TreeN} : List (FFMixedProfileRow b) → H o
    | [] => Z o
    | r :: rs => A o (S o r.coeff (r.profile o)) (ffMixedCombination o rs)

theorem ff_mixed_read_add (o : N) {b : TreeN} (r : FFMixedProfileRow b)
    (x y : H o) : r.read o (A o x y) = r.read o x + r.read o y :=
    ff_read_extra_add o b r.partner r.word r.marker.idx x y

theorem ff_mixed_read_scale (o : N) {b : TreeN} (r : FFMixedProfileRow b)
    (a : TreeR QStar) (x : H o) : r.read o (S o a x) = a * r.read o x :=
    ff_read_extra_scale o b r.partner r.word r.marker.idx a x

theorem ff_mixed_read_tail (o : N) {b : TreeN} (r : FFMixedProfileRow b)
    (rs : List (FFMixedProfileRow b)) (h : ∀ s, s ∈ rs → r.before s) :
    r.read o (ffMixedCombination o rs) = 𝟘 := by
    induction rs with
    | nil =>
        rw [ffMixedCombination,FFMixedProfileRow.read,ffReadExtra,r164EdgeCoord,
            omegaHaarCompletion_pair_zero_left,mul_zero]
    | cons s ts ih =>
        rw [ffMixedCombination,ff_mixed_read_add,ff_mixed_read_scale,
            ff_mixed_read_other o r s (h s (List.mem_cons_self ..)),mul_zero,zero_add]
        exact ih (fun z hz => h z (List.mem_cons_of_mem _ hz))

theorem ff_mixed_read_head (o : N) {b : TreeN} (r : FFMixedProfileRow b)
    (rs : List (FFMixedProfileRow b)) (h : ∀ s, s ∈ rs → r.before s) :
    r.read o (ffMixedCombination o (r::rs)) = r.coeff := by
    rw [ffMixedCombination,ff_mixed_read_add,ff_mixed_read_scale,
        ff_mixed_read_own,mul_one,ff_mixed_read_tail o r rs h,add_zero]

theorem ff_mixed_independent_mod_sector (o : N) {b : TreeN}
    (rs : List (FFMixedProfileRow b)) (hs : rs.Pairwise FFMixedProfileRow.before)
    (x : H o) (hx : P o (r249Base o b) x = x)
    (hfix : let y := A o x (ffMixedCombination o rs)
        P o (r249Base o b) y = y) :
    ∀ r, r ∈ rs → r.coeff = 𝟘 := by
    induction rs with
    | nil => exact fun _ h => (List.not_mem_nil h).elim
    | cons r rs ih =>
        obtain ⟨ha,hb⟩ := List.pairwise_cons.mp hs
        have hread := ff_mixed_read_base o r _ hfix
        rw [ff_mixed_read_add,ff_mixed_read_base o r x hx,zero_add,
            ff_mixed_read_head o r rs ha] at hread
        have htail := hfix
        dsimp only [ffMixedCombination] at htail
        rw [hread,omegaHaarCompletion_scale_zero,omegaHaarCompletion_zero_add] at htail
        intro s hm
        rcases List.mem_cons.mp hm with hm | hm
        · exact (congrArg FFMixedProfileRow.coeff hm).trans hread
        · exact ih hb htail s hm

theorem ff_mixed_combination_zero (o : N) {b : TreeN}
    (rs : List (FFMixedProfileRow b)) (hz : ∀ r, r ∈ rs → r.coeff = 𝟘) :
    ffMixedCombination o rs = Z o := by
    induction rs with
    | nil => rfl
    | cons r rs ih =>
        rw [ffMixedCombination,hz r (List.mem_cons_self ..),omegaHaarCompletion_scale_zero,
            omegaHaarCompletion_zero_add]
        exact ih (fun s hm => hz s (List.mem_cons_of_mem _ hm))

theorem ff_mixed_return_iff (o : N) {b : TreeN} (rs : List (FFMixedProfileRow b))
    (hs : rs.Pairwise FFMixedProfileRow.before) (x : H o)
    (hx : P o (r249Base o b) x = x) :
    (let y := A o x (ffMixedCombination o rs);
        P o (r249Base o b) y = y) ↔ ∀ r, r ∈ rs → r.coeff = 𝟘 := by
    constructor
    · exact ff_mixed_independent_mod_sector o rs hs x hx
    · intro hz
      dsimp only
      rw [ff_mixed_combination_zero o rs hz,omegaHaarCompletion_add_zero]
      exact hx

theorem ff_mixed_same_anchor_return (o : N) {b d f : TreeN}
    (hd : TreeN.PathLT b d) (hf : TreeN.PathLT b f) (hdf : TreeN.PathLT d f)
    (w : Child (r248Arity b)) (rs : R248Word b) (a c : TreeR QStar)
    (x : H o) (hx : P o (r249Base o b) x = x) :
    (let y := A o x (ffMixedCombination o
        [⟨f,hf,w,rs,a⟩,⟨d,hd,w,rs,c⟩]);
      P o (r249Base o b) y = y) ↔ a = 𝟘 ∧ c = 𝟘 := by
    let r : FFMixedProfileRow b := ⟨f,hf,w,rs,a⟩
    let s : FFMixedProfileRow b := ⟨d,hd,w,rs,c⟩
    change (let y := A o x (ffMixedCombination o [r,s]);
      P o (r249Base o b) y = y) ↔ a = 𝟘 ∧ c = 𝟘
    have hrs : [r,s].Pairwise FFMixedProfileRow.before := by
        apply List.pairwise_cons.mpr
        constructor
        · intro t ht
          have h : t = s := List.mem_singleton.mp ht
          subst t
          exact Or.inl hdf
        · exact List.pairwise_singleton _ _
    rw [ff_mixed_return_iff o [r,s] hrs x hx]
    constructor
    · intro h
      exact ⟨h r (List.mem_cons_self ..),h s (List.mem_cons_of_mem _ (List.mem_cons_self ..))⟩
    · intro h t ht
      rcases List.mem_cons.mp ht with hr | ht
      · exact (congrArg FFMixedProfileRow.coeff hr).trans h.1
      · exact (congrArg FFMixedProfileRow.coeff (List.mem_singleton.mp ht)).trans h.2

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_mixed_marker_omitted
#print axioms LocalStar.Rootless.ff_mixed_read_own
#print axioms LocalStar.Rootless.ff_mixed_read_other
#print axioms LocalStar.Rootless.ff_mixed_read_head
#print axioms LocalStar.Rootless.ff_mixed_independent_mod_sector

#print axioms LocalStar.Rootless.ff_mixed_return_iff
#print axioms LocalStar.Rootless.ff_mixed_same_anchor_return
#print axioms LocalStar.Rootless.ff_mixed_read_base
#print axioms LocalStar.Rootless.ff_mixed_read_add
#print axioms LocalStar.Rootless.ff_mixed_read_scale
#print axioms LocalStar.Rootless.ff_mixed_read_tail
#print axioms LocalStar.Rootless.ff_mixed_combination_zero
