import Phase3_0119.SelectionTransport
import Phase3_0092.WaveCore
import Phase3_0145.ChannelStep
import Phase3_0151.SideChildCompletion

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless
open Energy FTree Ground

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "R" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "J" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "P" => omegaHaarCompletion_reminimize
local notation "U" => p3selTransport
local notation "e" => p3daBinaryMode
local notation "c" => p3daBinaryChild
local notation "z0" => TreeN.zero
local notation "z1" => TreeN.one
local notation "z2" => TreeN.two
local notation "q" => TreeN.two
local notation "F" => TreeR.ofQ
local notation "g" => (fun z : TreeZ => (OmegaNode.spine z : N))
local notation "τ" => (-TreeZ.oneZ)

set_option maxRecDepth 8000
set_option maxHeartbeats 130000

structure GenesisMassLongitudinal (o : N) (t : TreeZ) (V : H o → H o) : Prop where
    add : ∀ x y, V (J o x y) = J o (V x) (V y)
    scale : ∀ a x, V (S o a x) = S o a (V x)
    cut : ∀ a x, V (P o a x) = P o (r237TranslateAnchor (-t) a) (V x)
    pair : ∀ x y, B o (V x) (V y) = B o x y

theorem ff_mass_transport_is_longitudinal (o : N) (t : TreeZ) :
    GenesisMassLongitudinal o t (U t o) :=
    ⟨p3sel_transport_add t o,p3sel_transport_scale t o,p3sel_transport_covariant t o,p3sel_transport_pair t o⟩

theorem ff_mass_longitudinal_class (o : N) (t : TreeZ) (V : H o → H o)
    (h : GenesisMassLongitudinal o t V) :
    ∃ a : R, a*a = 𝟙 ∧ ∀ x, V x = S o a (U t o x) :=
    p3sel_covariant_unique_scalar t o V h.add h.scale h.cut h.pair

theorem ff_mass_longitudinal_pair_factor (o : N) (t s : TreeZ) (V W : H o → H o)
    (hv : GenesisMassLongitudinal o t V) (hw : GenesisMassLongitudinal o s W) :
    ∃ a b : R, a*a = 𝟙 ∧ b*b = 𝟙 ∧ ∀ x,
      V (W x) = S o (a*b) (U (t+s) o x) ∧ W (V x) = S o (a*b) (U (t+s) o x) := by
    obtain ⟨a,ha,ha'⟩ := ff_mass_longitudinal_class o t V hv
    obtain ⟨b,hb,hb'⟩ := ff_mass_longitudinal_class o s W hw
    refine ⟨a,b,ha,hb,?_⟩
    intro x
    constructor
    · calc
        _ = S o a (U t o (W x)) := ha' _
        _ = _ := by rw [hb',p3sel_transport_scale,omegaHaarCompletion_scale_mul,p3sel_transport_composition]
    · calc
        _ = S o b (U s o (V x)) := hb' _
        _ = _ := by rw [ha',p3sel_transport_scale,omegaHaarCompletion_scale_mul,p3sel_transport_composition,
          mul_comm b a,TreeZ.add_comm' s t]

theorem ff_mass_longitudinal_pair_commutes (o : N) (t s : TreeZ) (V W : H o → H o)
    (hv : GenesisMassLongitudinal o t V) (hw : GenesisMassLongitudinal o s W) (x : H o) :
    V (W x) = W (V x) := by
    obtain ⟨_,_,_,_,h⟩ := ff_mass_longitudinal_pair_factor o t s V W hv hw
    exact (h x).1.trans (h x).2.symm

theorem ff_mass_canonical_mode_step (z : TreeZ) :
    U τ (g z) (e (g z) []) = e (g z) [c] := by
    apply p3cs_mode_transport
    rw [omegaSelectedWordNode_cons,neg_neg]
    rfl

theorem ff_mass_rate_succ (b n : TreeN) :
    omegaHaarEnergyRate b (TreeN.succ n) = (natCast b : QStar) * omegaHaarEnergyRate b n := by
    change (natCast b + -𝟙) * ((natCast b : QStar)*omegaWordLevelCount b n) =
      (natCast b : QStar) * ((natCast b + -𝟙)*omegaWordLevelCount b n)
    exact mul_left_comm _ _ _

private theorem two_cast : (natCast q : QStar) = 𝟙 + 𝟙 := by
    change (natCast (TreeN.one + TreeN.one) : QStar) = _
    rw [natCast_add,natCast_one]

theorem ff_mass_rate_binary_zero : omegaHaarEnergyRate q z0 = 𝟙 := by
    change (natCast q + -(𝟙 : QStar)) * 𝟙 = 𝟙
    rw [mul_one,two_cast,add_assoc,add_neg_cancel,add_zero]

theorem ff_mass_rate_binary_one : omegaHaarEnergyRate q z1 = (𝟙 + 𝟙 : QStar) := by
    change omegaHaarEnergyRate q (TreeN.succ z0) = _
    rw [ff_mass_rate_succ,ff_mass_rate_binary_zero,mul_one,two_cast]

def ffMassTwoRates (z : TreeZ) (x : H (g z)) : H (g z) :=
    J (g z) (S (g z) (B (g z) (e (g z) []) x) (e (g z) []))
      (S (g z) (omegaRealTwo * B (g z) (e (g z) [c]) x) (e (g z) [c]))

private theorem twoRootsNe : ([] : R248Word z0) ≠ [c] := by decide

private theorem ff_mass_rates_first (z : TreeZ) :
    ffMassTwoRates z (e (g z) []) = e (g z) [] := by
    unfold ffMassTwoRates
    rw [p3da_binary_mode_unit,p3da_binary_mode_orth _ _ _ (Ne.symm twoRootsNe),mul_zero,
      omegaHaarCompletion_scale_zero,omegaHaarCompletion_scale_one,omegaHaarCompletion_add_zero]

private theorem ff_mass_rates_next (z : TreeZ) :
    ffMassTwoRates z (e (g z) [c]) = S (g z) omegaRealTwo (e (g z) [c]) := by
    unfold ffMassTwoRates
    rw [p3da_binary_mode_orth _ _ _ twoRootsNe,p3da_binary_mode_unit,mul_one,
      omegaHaarCompletion_scale_zero,omegaHaarCompletion_zero_add]

theorem ff_mass_rate_commutator_exact (z : TreeZ) :
    let x := e (g z) []
    let y := e (g z) [c]
    B (g z) y (D (g z) (ffMassTwoRates z (U τ (g z) x)) (U τ (g z) (ffMassTwoRates z x))) = 𝟙 := by
    dsimp only
    rw [ff_mass_rates_first,ff_mass_canonical_mode_step,ff_mass_rates_next,
      omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,p3da_binary_mode_unit,
      mul_one,omegaRealTwo,add_assoc,add_neg_cancel,add_zero]

theorem ff_mass_rate_commutator_nonzero (z : TreeZ) :
    ffMassTwoRates z (U τ (g z) (e (g z) [])) ≠ U τ (g z) (ffMassTwoRates z (e (g z) [])) := by
    intro h
    have hc := ff_mass_rate_commutator_exact z
    dsimp only at hc
    rw [h,omegaHaarCompletion_pair_difference_right,add_neg_cancel] at hc
    exact TreeR.zero_ne_one hc

def ffMassTwoChart (z : TreeZ) (a b : QStar) : H (g z) :=
    J (g z) (S (g z) (F a) (e (g z) [])) (S (g z) (F b) (e (g z) [c]))

def ffMassWaveChart (z : TreeZ) (p : FinPot q) : H (g z) :=
    ffMassTwoChart z (p.fn [c]) (p.fn [c,c])

private theorem ff_mass_chart_read0 (z : TreeZ) (a b : QStar) :
    B (g z) (e (g z) []) (ffMassTwoChart z a b) = F a := by
    unfold ffMassTwoChart
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
      omegaHaarCompletion_pair_scale_right,p3da_binary_mode_unit,
      p3da_binary_mode_orth _ _ _ twoRootsNe,mul_one,mul_zero,add_zero]

private theorem ff_mass_chart_read1 (z : TreeZ) (a b : QStar) :
    B (g z) (e (g z) [c]) (ffMassTwoChart z a b) = F b := by
    unfold ffMassTwoChart
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
      omegaHaarCompletion_pair_scale_right,p3da_binary_mode_unit,
      p3da_binary_mode_orth _ _ _ (Ne.symm twoRootsNe),mul_one,mul_zero,zero_add]

theorem ff_mass_two_rates_chart (z : TreeZ) (a b : QStar) :
    ffMassTwoRates z (ffMassTwoChart z a b) = ffMassTwoChart z a ((𝟙 + 𝟙)*b) := by
    unfold ffMassTwoRates
    rw [ff_mass_chart_read0,ff_mass_chart_read1]
    unfold ffMassTwoChart
    rw [TreeR.ofQ_mul,TreeR.ofQ_add,TreeR.ofQ_one,omegaRealTwo]

theorem ff_mass_wave_square_on_named_carrier (z : TreeZ) (x : R186DiracCore q) :
    ffMassWaveChart z ((cnnaWaveGenerator q (cnnaWaveGenerator q x)).2.neg) =
      ffMassTwoRates z (ffMassWaveChart z x.2) := by
    have h0 := (cnnaWaveGenerator_square q x).2 [c]
    have h1 := (cnnaWaveGenerator_square q x).2 [c,c]
    change (cnnaWaveGenerator q (cnnaWaveGenerator q x)).2.fn [c] =
      -(omegaHaarEnergyRate q z0 * x.2.fn [c]) at h0
    change (cnnaWaveGenerator q (cnnaWaveGenerator q x)).2.fn [c,c] =
      -(omegaHaarEnergyRate q z1 * x.2.fn [c,c]) at h1
    unfold ffMassWaveChart
    rw [ff_mass_two_rates_chart]
    change ffMassTwoChart z (-(cnnaWaveGenerator q (cnnaWaveGenerator q x)).2.fn [c])
      (-(cnnaWaveGenerator q (cnnaWaveGenerator q x)).2.fn [c,c]) = _
    rw [h0,h1,neg_neg,neg_neg,ff_mass_rate_binary_zero,ff_mass_rate_binary_one,one_mul]

theorem ff_mass_wave_extension_witness (z : TreeZ) (K : H (g z) → H (g z))
    (h0 : K (e (g z) []) = ffMassTwoRates z (e (g z) []))
    (h1 : K (e (g z) [c]) = ffMassTwoRates z (e (g z) [c])) :
    let x := e (g z) []
    let y := e (g z) [c]
    B (g z) y (D (g z) (K (U τ (g z) x)) (U τ (g z) (K x))) = 𝟙 := by
    have hc := ff_mass_rate_commutator_exact z
    dsimp only at hc ⊢
    rw [ff_mass_canonical_mode_step] at hc ⊢
    rw [h0,h1]
    exact hc

theorem ff_mass_wave_extension_not_translation (z : TreeZ) (K : H (g z) → H (g z))
    (h0 : K (e (g z) []) = S (g z) (F (omegaHaarEnergyRate q z0)) (e (g z) []))
    (h1 : K (e (g z) [c]) = S (g z) (F (omegaHaarEnergyRate q z1)) (e (g z) [c])) :
    ¬ (∀ x, K (U τ (g z) x) = U τ (g z) (K x)) := by
    intro hU
    have h₀ : K (e (g z) []) = ffMassTwoRates z (e (g z) []) := by
      rw [h0,ff_mass_rate_binary_zero,TreeR.ofQ_one,omegaHaarCompletion_scale_one,ff_mass_rates_first]
    have h₁ : K (e (g z) [c]) = ffMassTwoRates z (e (g z) [c]) := by
      rw [h1,ff_mass_rate_binary_one,TreeR.ofQ_add,TreeR.ofQ_one,ff_mass_rates_next,omegaRealTwo]
    have hw := ff_mass_wave_extension_witness z K h₀ h₁
    dsimp only at hw
    rw [hU (e (g z) []),omegaHaarCompletion_pair_difference_right,add_neg_cancel] at hw
    exact TreeR.zero_ne_one hw

local notation "Z" => omegaHaarCompletion_zero
local notation "u" => (fun z : TreeZ => omegaSelectedWordNode TreeN.zero (g z) [c])
local notation "C" => (fun z : TreeZ => p3slCreate (g z) (u z) z0 cnnaBinaryOne.idx)

theorem ff_mass_fixed_side_kills_root (z : TreeZ) :
    C z (e (g z) []) = Z (g z) := by
    have hz : P (g z) ⟨u z,z0⟩ (e (g z) []) = Z (g z) :=
      p3da_binary_project_above (g z) [] c []
    let v := omegaStep z0 (u z) cnnaBinaryOne.idx
    change p3slMove (g z) (u z) v z0 (e (g z) []) = Z (g z)
    calc
      _ = p3slMove (g z) (u z) v z0 (P (g z) ⟨u z,z0⟩ (e (g z) [])) :=
        (p3sl_move_source (g z) (u z) v z0 (e (g z) [])).symm
      _ = _ := by rw [hz,p3sl_move_zero]

theorem ff_mass_fixed_side_preserves_child_energy (z : TreeZ) :
    B (g z) (C z (e (g z) [c])) (C z (e (g z) [c])) = 𝟙 := by
    have hu : P (g z) ⟨u z,z0⟩ (e (g z) [c]) = e (g z) [c] :=
      p3da_binary_project_below (g z) [] [c]
    unfold p3slCreate
    rw [p3sl_move_pair,hu,p3da_binary_mode_unit]

private theorem ff_mass_global_transport_zero (z : TreeZ) :
    U τ (g z) (Z (g z)) = Z (g z) := by
    calc
      _ = U τ (g z) (S (g z) 𝟘 (e (g z) [])) :=
        congrArg (U τ (g z)) (omegaHaarCompletion_scale_zero (g z) (e (g z) [])).symm
      _ = _ := by rw [p3sel_transport_scale,omegaHaarCompletion_scale_zero]

theorem ff_mass_fixed_side_step_noncommutes (z : TreeZ) :
    C z (U τ (g z) (e (g z) [])) ≠ U τ (g z) (C z (e (g z) [])) := by
    intro h
    rw [ff_mass_canonical_mode_step,ff_mass_fixed_side_kills_root,ff_mass_global_transport_zero] at h
    have he := ff_mass_fixed_side_preserves_child_energy z
    rw [h,omegaHaarCompletion_pair_zero_right] at he
    exact TreeR.zero_ne_one he

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_mass_longitudinal_class
#print axioms LocalStar.Rootless.ff_mass_longitudinal_pair_factor
#print axioms LocalStar.Rootless.ff_mass_longitudinal_pair_commutes
#print axioms LocalStar.Rootless.ff_mass_canonical_mode_step
#print axioms LocalStar.Rootless.ff_mass_rate_succ
#print axioms LocalStar.Rootless.ff_mass_rate_binary_zero
#print axioms LocalStar.Rootless.ff_mass_rate_binary_one
#print axioms LocalStar.Rootless.ff_mass_rate_commutator_exact
#print axioms LocalStar.Rootless.ff_mass_rate_commutator_nonzero

#print axioms LocalStar.Rootless.ff_mass_two_rates_chart
#print axioms LocalStar.Rootless.ff_mass_wave_square_on_named_carrier

#print axioms LocalStar.Rootless.ff_mass_wave_extension_witness
#print axioms LocalStar.Rootless.ff_mass_wave_extension_not_translation

#print axioms LocalStar.Rootless.ff_mass_fixed_side_kills_root
#print axioms LocalStar.Rootless.ff_mass_fixed_side_preserves_child_energy
#print axioms LocalStar.Rootless.ff_mass_fixed_side_step_noncommutes
