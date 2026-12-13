import Phase3_0203.FoilO6QuadratureUncertainty

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless
open PolyId

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "W" => ffO6WeightedWindow
local notation "X" => ffLateralOut
local notation "G" => ffO6TaperGain
local notation "C" => ffO6LadderCount
local notation "R" => ffO6WindowReciprocal

def ffO6TaperLevel (r : F) (m : TreeN) : TreeN → F
    | [] => G r m o
    | _ :: j => G r m (s j) + G r m j

def ffO6TaperGap (r : F) (m j : TreeN) : F :=
    ffO6TaperLevel r m (s j) + -ffO6TaperLevel r m j

private theorem ff_o6_gap_add_scale (p : N) (a b : F) (x : H p) :
    A p (S p a x) (S p b x) = S p (a+b) x := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,right_distrib]

private theorem ff_o6_gap_diff_scale (p : N) (a b : F) (x : H p) :
    D p (S p a x) (S p b x) = S p (a+-b) x := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,right_distrib,neg_mul]

theorem ff_o6_taper_gain_after_last (r : F) (m : TreeN) : G r m m = 𝟘 := by
    rw [ffO6TaperGain,add_neg_cancel,zero_mul,zero_mul,zero_mul]

theorem ff_o6_taper_energy_level (p : N) (g : FFLateralSite) (r : F) (hr : 𝟘 ≤ r)
    (m j : TreeN) (hj : TreeN.PathLE j m) :
    ffO6SymmetricEnergy p g (ffO6TaperWeight r m) m (X p g j) =
        S p (ffO6TaperLevel r m j) (X p g j) := by
    let w := ffO6TaperWeight r m
    let U := W p g w false m
    let L := W p g w true m
    have hu (i : TreeN) (hi : TreeN.PathLT i m) : U (X p g i) = S p (w i) (X p g (s i)) :=
        ff_o6_window_inside p g w false m i hi
    have hl (i : TreeN) (hi : TreeN.PathLT i m) : L (X p g (s i)) = S p (w i) (X p g i) :=
        ff_o6_window_inside p g w true m i hi
    have hDU : L (U (X p g j)) = S p (G r m j) (X p g j) := by
        rcases TreeN.lt_or_eq_or_gt j m with ht | he | ht
        · rw [hu j ht]
          change W p g w true m (S p (w j) (X p g (s j))) = _
          rw [ff_o6_weighted_window_scale]
          change S p (w j) (L (X p g (s j))) = _
          rw [hl j ht,omegaHaarCompletion_scale_mul,ff_o6_taper_weight_square r hr m j ht]
        · subst j
          have hz : U (X p g m) = Z p :=
              ff_o6_window_outside p g w false m m (TreeN.le_refl m)
          rw [hz,ff_o6_taper_gain_after_last,omegaHaarCompletion_scale_zero]
          exact ff_o6_window_zero p g w true m
        · exact False.elim (TreeN.not_lt_of_le hj ht)
    change A p (L (U (X p g j))) (U (L (X p g j))) = _
    rw [hDU]
    cases j with
    | nil =>
        change A p (S p (G r m o) (X p g o)) (U (L (X p g o))) = S p (G r m o) (X p g o)
        have hz : L (X p g o) = Z p := ff_o6_window_lower_first p g w m
        rw [hz]
        change A p (S p (G r m o) (X p g o)) (W p g w false m (Z p)) = _
        rw [ff_o6_window_zero,omegaHaarCompletion_add_zero]
    | cons h j =>
        cases h
        have ht := TreeN.lt_of_lt_of_le (TreeN.lt_succ_self j) hj
        change A p (S p (G r m (s j)) (X p g (s j))) (U (L (X p g (s j)))) =
            S p (G r m (s j)+G r m j) (X p g (s j))
        rw [hl j ht]
        change A p _ (W p g w false m (S p (w j) (X p g j))) = _
        rw [ff_o6_weighted_window_scale]
        change A p _ (S p (w j) (U (X p g j))) = _
        rw [hu j ht,omegaHaarCompletion_scale_mul,ff_o6_taper_weight_square r hr m j ht,
            ff_o6_gap_add_scale]

private theorem ff_o6_taper_energy_scale (p : N) (g : FFLateralSite) (w : TreeN → F)
    (m : TreeN) (a : F) (x : H p) :
    ffO6SymmetricEnergy p g w m (S p a x) = S p a (ffO6SymmetricEnergy p g w m x) := by
    unfold ffO6SymmetricEnergy
    simp only [ff_o6_weighted_window_scale,omegaHaarCompletion_scale_add]

theorem ff_o6_taper_ladder_energy_commutators (p : N) (g : FFLateralSite) (r : F) (hr : 𝟘 ≤ r)
    (m j : TreeN) (hj : TreeN.PathLT j m) :
    let w := ffO6TaperWeight r m
    let h := ffO6SymmetricEnergy p g w m
    let u := W p g w false m
    let d := W p g w true m
    let a := X p g j
    let b := X p g (s j)
    D p (h (u a)) (u (h a)) = S p (ffO6TaperGap r m j) (u a) ∧
        D p (h (d b)) (d (h b)) = S p (-ffO6TaperGap r m j) (d b) := by
    dsimp only
    let w := ffO6TaperWeight r m
    let h := ffO6SymmetricEnergy p g w m
    have hn : TreeN.PathLE (s j) m := by
        rcases TreeN.lt_or_eq_or_gt (s j) m with ht | he | ht
        · exact TreeN.le_of_lt ht
        · rw [he]; exact TreeN.le_refl _
        · exact False.elim (TreeN.not_lt_of_le (TreeN.le_of_lt_succ ht) hj)
    have h0 := ff_o6_taper_energy_level p g r hr m j (TreeN.le_of_lt hj)
    have h1 := ff_o6_taper_energy_level p g r hr m (s j) hn
    have hu : W p g w false m (X p g j) = S p (w j) (X p g (s j)) :=
        ff_o6_window_inside p g w false m j hj
    have hd : W p g w true m (X p g (s j)) = S p (w j) (X p g j) :=
        ff_o6_window_inside p g w true m j hj
    constructor
    · rw [h0,ff_o6_weighted_window_scale,hu,ff_o6_taper_energy_scale,h1,
          omegaHaarCompletion_scale_mul,omegaHaarCompletion_scale_mul,omegaHaarCompletion_scale_mul,
          ff_o6_gap_diff_scale,ffO6TaperGap,right_distrib,neg_mul,mul_comm (w j)]
    · rw [h1,ff_o6_weighted_window_scale,hd,ff_o6_taper_energy_scale,h0,
          omegaHaarCompletion_scale_mul,omegaHaarCompletion_scale_mul,omegaHaarCompletion_scale_mul,
          ff_o6_gap_diff_scale,ffO6TaperGap,neg_add,neg_neg,add_comm (-(ffO6TaperLevel r m (s j))),
          right_distrib,neg_mul,mul_comm (w j)]

theorem ff_o6_taper_gap_formula (r : F) (m j : TreeN) (hm : TreeN.PathLT o m) :
    ffO6TaperGap r m j = (r+r) + -(R m*((C (s j)+C (s j))+(C j+C j))*r) := by
    have hgain := ff_o6_taper_gain_difference r m
    cases j with
    | nil =>
        change (G r m (s o)+G r m o)+ -G r m o = (r+r)+ -(R m*((C (s o)+C (s o))+(C o+C o))*r)
        rw [add_assoc,add_neg_cancel,add_zero]
        have hh := hgain o hm
        rw [ff_o6_taper_gain_first r m hm] at hh
        have h0 : C o = 𝟘 := ofQ_zero
        rw [h0,add_zero,add_zero]
        calc
            G r m (s o) = (G r m (s o)+ -r)+r := by rw [add_assoc,neg_add_cancel,add_zero]
            _ = _ := by rw [hh,add_comm _ r,← add_assoc]
    | cons h j =>
        cases h
        change (G r m (s (s j))+G r m (s j)) + -(G r m (s j)+G r m j) = _
        have hh (a b c : F) : (a+b)+ -(b+c) = (a+ -b)+(b+ -c) := by
            let i := PE.var o
            let j := PE.var TreeN.one
            let k := PE.var (s TreeN.one)
            have cert : polyCheck ((i+j)+ -(j+k)) ((i+ -j)+(j+ -k)) = true := by decide +kernel
            exact polyCheck_sound (ρ := lookup [a,b,c]) cert
        rw [hh,hgain (s j) hm,hgain j hm]
        let i := PE.var o
        let j₀ := PE.var TreeN.one
        let k := PE.var (s TreeN.one)
        let l := PE.var (s (s TreeN.one))
        have cert : polyCheck ((i+ -(j₀*k*i))+(i+ -(j₀*l*i))) ((i+i)+ -(j₀*(k+l)*i)) = true := by
            decide +kernel
        exact polyCheck_sound (ρ := lookup [r,R m,C (s (s j))+C (s (s j)),C (s j)+C (s j)]) cert

theorem ff_o6_taper_one_edge_gap_zero (r : F) :
    ffO6TaperGap r (s o) o = 𝟘 := by
    change (G r (s o) (s o)+G r (s o) o)+ -G r (s o) o = 𝟘
    rw [ff_o6_taper_gain_after_last,zero_add,add_neg_cancel]

theorem ff_o6_taper_two_edges_opposite_gaps (r : F) :
    ffO6TaperGap r (s (s o)) o = r ∧ ffO6TaperGap r (s (s o)) (s o) = -r := by
    let m := s (s o)
    have h0 : G r m o = r := ff_o6_taper_gain_first r m (TreeN.zero_lt_succ (s o))
    have h1 : G r m (s o) = r := ff_o6_taper_gain_last r (s o)
    change (G r m (s o)+G r m o)+ -G r m o = r ∧
        (G r m m+G r m (s o))+ -(G r m (s o)+G r m o) = -r
    rw [h0,h1,ff_o6_taper_gain_after_last,zero_add,neg_add,← add_assoc,add_neg_cancel,zero_add,
        add_assoc,add_neg_cancel,add_zero]
    exact ⟨rfl,rfl⟩

theorem ff_o6_taper_raising_harmonic_error (p : N) (g : FFLateralSite) (r : F) (hr : 𝟘 ≤ r)
    (m j : TreeN) (hj : TreeN.PathLT j m) :
    let w := ffO6TaperWeight r m
    let h := ffO6SymmetricEnergy p g w m
    let u := W p g w false m
    let a := X p g j
    let err := R m*((C (s j)+C (s j))+(C j+C j))*r
    D p (D p (h (u a)) (u (h a))) (S p (r+r) (u a)) = S p (-err) (u a) := by
    dsimp only
    have hm := TreeN.lt_of_le_of_lt (TreeN.zero_le j) hj
    rw [(ff_o6_taper_ladder_energy_commutators p g r hr m j hj).1,
        ff_o6_gap_diff_scale,ff_o6_taper_gap_formula r m j hm,
        add_assoc,add_comm
           (-(R m*((C (s j)+C (s j))+(C j+C j))*r)) (-(r+r)),
        ← add_assoc,add_neg_cancel,zero_add]

theorem ff_o6_taper_raising_harmonic_sq_error (p : N) (g : FFLateralSite) (r : F) (hr : 𝟘 ≤ r)
    (m j : TreeN) (hj : TreeN.PathLT j m) :
    let w := ffO6TaperWeight r m
    let h := ffO6SymmetricEnergy p g w m
    let u := W p g w false m
    let a := X p g j
    let err := R m*((C (s j)+C (s j))+(C j+C j))*r
    omegaHaarCompletion_energy p (D p (D p (h (u a)) (u (h a))) (S p (r+r) (u a))) =
        (err*err)*G r m j := by
    dsimp only
    have hu : W p g (ffO6TaperWeight r m) false m (X p g j) =
        S p (ffO6TaperWeight r m j) (X p g (s j)) := ff_o6_window_inside p g _ false m j hj
    have he : omegaHaarCompletion_energy p (X p g (s j)) = 𝟙 := by
        rw [← omegaHaarCompletion_pair_self]
        exact ff_o6_lateral_unit p g (s j)
    rw [ff_o6_taper_raising_harmonic_error p g r hr m j hj,hu,
        omegaHaarCompletion_energy_scale,omegaHaarCompletion_energy_scale,neg_mul_neg,
        ff_o6_taper_weight_square r hr m j hj,he,mul_one]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_o6_taper_gain_after_last
#print axioms LocalStar.Rootless.ff_o6_taper_energy_level
#print axioms LocalStar.Rootless.ff_o6_taper_ladder_energy_commutators

#print axioms LocalStar.Rootless.ff_o6_taper_gap_formula
#print axioms LocalStar.Rootless.ff_o6_taper_one_edge_gap_zero
#print axioms LocalStar.Rootless.ff_o6_taper_two_edges_opposite_gaps

#print axioms LocalStar.Rootless.ff_o6_taper_raising_harmonic_error

#print axioms LocalStar.Rootless.ff_o6_taper_raising_harmonic_sq_error
