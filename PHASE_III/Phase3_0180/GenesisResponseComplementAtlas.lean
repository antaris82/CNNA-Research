import Phase3_0172.GenesisLateralNamed

open CSR CRing TreeR
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "Q" => omegaHaarCompletion_residual
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "Z" => omegaHaarCompletion_zero
local notation "J" => omegaHaarCompletion_rebase
local notation "Cut" => OmegaHaarAnchorIndex

structure FFComplementChart (p : N) (a : Cut) where
  inside : H p
  outside : H p
  fixed : P p a inside = inside
  dark : P p a outside = Z p

theorem ff_chart_complement_dark (p : N) (a : Cut) (x : H p) :
    P p a (Q p a x) = Z p := by
  change P p a (D p x (P p a x)) = _
  rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_idem]
  exact (omegaHaarCompletion_difference_zero_iff _ _ _).mpr rfl

def ffChartSplit (p : N) (a : Cut) (x : H p) : FFComplementChart p a :=
  ⟨P p a x,Q p a x,omegaHaarCompletion_reminimize_idem p a x,ff_chart_complement_dark p a x⟩

def ffChartJoin (p : N) (a : Cut) (c : FFComplementChart p a) : H p :=
  A p c.inside c.outside

theorem ff_chart_join_split (p : N) (a : Cut) (x : H p) :
    ffChartJoin p a (ffChartSplit p a x) = x :=
  omegaHaarCompletion_residual_decompose p a x

theorem ff_chart_split_join (p : N) (a : Cut) (c : FFComplementChart p a) :
    ffChartSplit p a (ffChartJoin p a c) = c := by
  cases c with
  | mk u v hu hv =>
    have h : P p a (A p u v) = u := by
      rw [omegaHaarCompletion_reminimize_add,hu,hv,omegaHaarCompletion_add_zero]
    have h' : Q p a (A p u v) = v := by
      change D p (A p u v) (P p a (A p u v)) = v
      rw [h]
      apply omegaHaarCompletion_pair_ext p
      intro w
      rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
        add_right_comm,add_neg_cancel,zero_add]
    unfold ffChartSplit ffChartJoin
    simp only [FFComplementChart.mk.injEq]
    exact ⟨h,h'⟩

def ffChartChange (p : N) (a b : Cut) (c : FFComplementChart p a) : FFComplementChart p b :=
  ffChartSplit p b (ffChartJoin p a c)

theorem ff_chart_change_identity (p : N) (a : Cut) (c : FFComplementChart p a) :
    ffChartChange p a a c = c :=
  ff_chart_split_join p a c

theorem ff_chart_change_comp (p : N) (a b d : Cut) (c : FFComplementChart p a) :
    ffChartChange p b d (ffChartChange p a b c) = ffChartChange p a d c := by
  unfold ffChartChange
  rw [ff_chart_join_split]

theorem ff_chart_split_energy (p : N) (a : Cut) (x : H p) :
    E p x = E p (ffChartSplit p a x).inside + E p (ffChartSplit p a x).outside :=
  omegaHaarCompletion_reminimize_pythagoras p a x

theorem ff_chart_change_energy (p : N) (a b : Cut) (c : FFComplementChart p a) :
    E p (ffChartChange p a b c).inside + E p (ffChartChange p a b c).outside =
      E p c.inside + E p c.outside := by
  unfold ffChartChange
  rw [← ff_chart_split_energy,ff_chart_split_energy p a (ffChartJoin p a c),
    ff_chart_split_join]

theorem ff_chart_change_inside (p : N) (a b : Cut) (c : FFComplementChart p a) :
    (ffChartChange p a b c).inside = A p (P p b c.inside) (P p b c.outside) :=
  omegaHaarCompletion_reminimize_add p b c.inside c.outside

theorem ff_chart_nested_old_outside_dark (p : N) (a b : Cut) (h : OmegaHaarAnchorLE b a)
    (x : H p) : P p b (Q p a x) = Z p := by
  change P p b (D p x (P p a x)) = _
  rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_nested_down p b a h]
  exact (omegaHaarCompletion_difference_zero_iff _ _ _).mpr rfl

theorem ff_chart_disjoint_complements_decode (p : N) (a b : Cut)
    (h : R251EdgeDisjoint a b) (x : H p) :
    A p (P p a (Q p b x)) (Q p a x) = x := by
  have hd : P p a (Q p b x) = P p a x := by
    change P p a (D p x (P p b x)) = _
    rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_disjoint_zero p a b x h]
    apply omegaHaarCompletion_pair_ext p
    intro w
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,neg_zero,add_zero]
  rw [hd,omegaHaarCompletion_residual_decompose]

theorem ff_chart_sibling_complements_decode (p u : N) (k : TreeN) (c d : Child (r248Arity k))
    (h : c.idx ≠ d.idx) (x : H p) :
    A p (P p (ffBufferRead u k c) (Q p (ffBufferRead u k d) x))
      (Q p (ffBufferRead u k c) x) = x :=
  ff_chart_disjoint_complements_decode p _ _ (cnna111_sibling_anchors_disjoint u k c.idx d.idx h) x

theorem ff_chart_disjoint_complements_identify (p : N) (a b : Cut)
    (h : R251EdgeDisjoint a b) (x y : H p)
    (ha : Q p a x = Q p a y) (hb : Q p b x = Q p b y) : x = y := by
  rw [← ff_chart_disjoint_complements_decode p a b h x,ha,hb,
    ff_chart_disjoint_complements_decode p a b h y]

theorem ff_chart_disjoint_complement_energy (p : N) (a b : Cut)
    (h : R251EdgeDisjoint a b) (x : H p) :
    E p x ≤ E p (Q p a x) + E p (Q p b x) := by
  have hd : P p a (Q p b x) = P p a x := by
    change P p a (D p x (P p b x)) = _
    rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_disjoint_zero p a b x h]
    apply omegaHaarCompletion_pair_ext p
    intro w
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,neg_zero,add_zero]
  have hh := omegaHaarCompletion_reminimize_energy_le p a (Q p b x)
  rw [hd] at hh
  rw [omegaHaarCompletion_reminimize_pythagoras p a x,add_comm]
  exact TreeR.add_le_add_left _ hh

theorem ff_chart_rebase (p t : N) (a : Cut) (x : H p) :
    J p t (ffChartSplit p a x).inside = (ffChartSplit t a (J p t x)).inside ∧
    J p t (ffChartSplit p a x).outside = (ffChartSplit t a (J p t x)).outside := by
  constructor
  · exact omegaHaarCompletion_reminimize_rebase p t a x
  · change J p t (D p x (P p a x)) = D t (J p t x) (P t a (J p t x))
    rw [omegaHaarCompletion_rebase_difference,omegaHaarCompletion_reminimize_rebase]


theorem ff_chart_complement_difference (p : N) (a : Cut) (x y : H p) :
    Q p a (D p x y) = D p (Q p a x) (Q p a y) := by
  change D p (D p x y) (P p a (D p x y)) = D p (D p x (P p a x)) (D p y (P p a y))
  rw [omegaHaarCompletion_reminimize_difference]
  apply omegaHaarCompletion_pair_ext p
  intro w
  simp only [omegaHaarCompletion_pair_difference_right,neg_add,neg_neg]
  exact add_add_add_comm _ _ _ _

theorem ff_chart_disjoint_complements_stable (p : N) (a b : Cut) (h : R251EdgeDisjoint a b)
    (x y : H p) :
    E p (D p x y) ≤ E p (D p (Q p a x) (Q p a y)) + E p (D p (Q p b x) (Q p b y)) := by
  have he := ff_chart_disjoint_complement_energy p a b h (D p x y)
  rw [ff_chart_complement_difference,ff_chart_complement_difference] at he
  exact he

theorem ff_chart_single_complement_blind (p u : N) (k : TreeN) (c : Child (r248Arity k)) :
    ∃ x : H p, x ≠ Z p ∧ Q p (ffBufferRead u k c) x = Q p (ffBufferRead u k c) (Z p) := by
  let x := ffBufferMode p u k (ffBufferWord k c TreeN.zero)
  have he : B p x x = 𝟙 := (ff_buffer_arm_gram p u k c).1 _
  have hx : P p (ffBufferRead u k c) x = x := ff_buffer_read_same p u k c TreeN.zero
  refine ⟨x, ?_, ?_⟩
  · intro hn
    rw [hn,omegaHaarCompletion_pair_zero_right] at he
    exact TreeR.zero_ne_one he
  · change D p x (P p (ffBufferRead u k c) x) = D p (Z p) (P p (ffBufferRead u k c) (Z p))
    rw [hx,omegaHaarCompletion_reminimize_zero,
      (omegaHaarCompletion_difference_zero_iff p x x).mpr rfl,
      (omegaHaarCompletion_difference_zero_iff p (Z p) (Z p)).mpr rfl]


theorem ff_chart_visible_only_roundtrip (p : N) (a b : Cut) (x : H p) (ha : P p a x = x) :
    P p a (P p b x) = x ↔ P p b x = x := by
  constructor
  · intro hb
    have hc : B p x (P p b x) = B p x x := by
      calc
        _ = B p (P p a x) (P p b x) := congrArg (fun y => B p y (P p b x)) ha.symm
        _ = _ := by rw [omegaHaarCompletion_reminimize_selfAdjoint,hb]
    have hz : B p x (Q p b x) = 𝟘 := by
      change B p x (D p x (P p b x)) = _
      rw [omegaHaarCompletion_pair_difference_right,hc,add_neg_cancel]
    have hed : B p (Q p b x) (Q p b x) = 𝟘 := by
      calc
        _ = B p (A p (P p b x) (Q p b x)) (Q p b x) := by
          rw [omegaHaarCompletion_pair_add_left,
            omegaHaarCompletion_reminimize_residual_pair_zero,zero_add]
        _ = _ := by rw [omegaHaarCompletion_residual_decompose,hz]
    have hq : Q p b x = Z p := (omegaHaarCompletion_pair_definite p _).mp hed
    have h := omegaHaarCompletion_residual_decompose p b x
    rw [hq,omegaHaarCompletion_add_zero] at h
    exact h
  · intro hb
    rw [hb,ha]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_chart_complement_dark
#print axioms LocalStar.Rootless.ffChartSplit
#print axioms LocalStar.Rootless.ffChartJoin
#print axioms LocalStar.Rootless.ff_chart_join_split
#print axioms LocalStar.Rootless.ff_chart_split_join
#print axioms LocalStar.Rootless.ffChartChange
#print axioms LocalStar.Rootless.ff_chart_change_identity
#print axioms LocalStar.Rootless.ff_chart_change_comp
#print axioms LocalStar.Rootless.ff_chart_split_energy
#print axioms LocalStar.Rootless.ff_chart_change_energy
#print axioms LocalStar.Rootless.ff_chart_change_inside
#print axioms LocalStar.Rootless.ff_chart_nested_old_outside_dark
#print axioms LocalStar.Rootless.ff_chart_disjoint_complements_decode
#print axioms LocalStar.Rootless.ff_chart_sibling_complements_decode
#print axioms LocalStar.Rootless.ff_chart_disjoint_complements_identify
#print axioms LocalStar.Rootless.ff_chart_disjoint_complement_energy
#print axioms LocalStar.Rootless.ff_chart_rebase

#print axioms LocalStar.Rootless.ff_chart_complement_difference
#print axioms LocalStar.Rootless.ff_chart_disjoint_complements_stable
#print axioms LocalStar.Rootless.ff_chart_single_complement_blind

#print axioms LocalStar.Rootless.ff_chart_visible_only_roundtrip
