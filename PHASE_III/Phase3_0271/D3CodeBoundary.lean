import Phase3_0271.D3ActualCode
import Phase3_0183.GenesisDRPExactRealDrain

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEWindow CNNA.DotActiveDetector CNNA.PaperERegeneration CNNA.PaperECompletion
open CNNA.PaperEWaiting CNNA.PaperEWaiting.ActualCode CNNA.PaperELag
open CNNA.PaperEPrototype.ReturnStep CNNA.PaperETemporal CNNA.PaperFNativeBinary

namespace CNNA.PaperEWaiting.CodeBoundary

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "hhHalf" => c109Half

private theorem from_gap {a b : F} (t : 𝟘 < a + -b) : b < a := by
    have q := TreeR.add_lt_add_right b t
    rwa [zero_add,add_assoc,neg_add_cancel,add_zero] at q

private theorem sub_nonneg {a b : F} (t : b ≤ a) : 𝟘 ≤ a + -b := by
    have q := TreeR.add_le_add_right (-b) t
    rwa [add_neg_cancel] at q

private theorem eq_from_gap_zero {a b : F} (t : a + -b = 𝟘) : a = b := by
    have q := congrArg (fun x : F => x+b) t
    rwa [add_assoc,neg_add_cancel,add_zero,zero_add] at q

private theorem inverse_positive {x : F} (hx : 𝟘 < x) :
    ∃ u : F, x*u = 𝟙 ∧ 𝟘 < u := by
    obtain ⟨u,hu⟩ := TreeR.exists_inv_of_apart (Or.inr hx : RApart x 𝟘)
    refine ⟨u,hu,?_⟩
    have e := hu
    rw [mul_comm] at e
    rcases TreeR.apart_of_mul_eq_one e with t|t
    · have k := TreeR.mul_lt_mul_of_pos_left hx t
      rw [mul_zero,hu] at k
      exact False.elim (TreeR.not_lt_of_le (TreeR.le_of_lt TreeR.zero_lt_one) k)
    · exact t

variable (p : N) (g : FFLateralSite)

theorem initial_interior {v : F} (hv : 𝟘 < v) (hu : v < 𝟙) :
    𝟘 < lamp p g (start_cell p g v) ∧ lamp p g (start_cell p g v) < 𝟙 := by
    have h0 : (𝟘 : F) ≤ 𝟙 := TreeR.le_of_lt TreeR.zero_lt_one
    have hb := yield_covers (K:=𝟙) (P:=𝟙) h0 h0
      (by rw [mul_one]; exact TreeR.le_refl _) (TreeR.le_of_lt hu)
    rw [one_mul,mul_one] at hb
    have he : lamp p g (start_cell p g v) = yield v := by
      rw [start_cell,lamp_fresh,one_mul,yield]
    rw [← he] at hb
    refine ⟨TreeR.lt_of_lt_of_le hv hb,?_⟩
    have hr : response v = v := r84C_clampR_fixed 𝟙 TOField.zero_le_one v
      (TreeR.le_of_lt hv) (TreeR.le_of_lt hu)
    have hp : 𝟘 < reserve v := by rw [reserve,hr]; exact CNNA.PaperERegeneration.gap_pos hu
    have hf := fraction_complement v
    have hf' : yield v + reserve v * reserve v = 𝟙 := hf
    have ht := congrArg (fun x : F => -yield v+x) hf'
    rw [← add_assoc,neg_add_cancel,zero_add,add_comm] at ht
    rw [he]
    exact from_gap (ht ▸ TreeR.mul_pos hp hp)

theorem adjustable_gain {x y : F} (hx : 𝟘 < x) (hxu : x < 𝟙)
    (hy : 𝟘 ≤ y) (hyu : y ≤ 𝟙) :
    ∃ κ d δ : F, 𝟙 < κ ∧ 𝟘 < δ ∧ d = δ*(𝟙 + -y) ∧
      𝟘 ≤ d ∧ d < 𝟙 + -x ∧ κ*x = 𝟙 + -d := by
    let δ := hhHalf*(𝟙 + -x)
    let d := δ*(𝟙 + -y)
    have hd0 : 𝟘 < δ := TreeR.mul_pos c109_half_pos (CNNA.PaperERegeneration.gap_pos hxu)
    have hd1 : δ < 𝟙 + -x := half_smaller (CNNA.PaperERegeneration.gap_pos hxu)
    have hy0 := gap_nonneg hyu
    have hy1 : 𝟙 + -y ≤ 𝟙 := by
      have t := TreeR.add_le_add_left (𝟙:F) (TreeR.neg_le_neg hy)
      rwa [neg_zero,add_zero] at t
    have hdn : 𝟘 ≤ d := prod_nonneg (TreeR.le_of_lt hd0) hy0
    have hdl : d ≤ δ := by
      have t := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hd0) hy1
      rwa [mul_one] at t
    obtain ⟨u,he,hu⟩ := inverse_positive hx
    let κ := (𝟙 + -d)*u
    have hlt : x < 𝟙 + -d := by
      have t := TreeR.add_lt_add_right x (TreeR.lt_of_le_of_lt hdl hd1)
      rw [add_assoc,neg_add_cancel,add_zero] at t
      have t' := TreeR.add_lt_add_right (-d) t
      rwa [add_right_comm d x (-d),add_neg_cancel,zero_add] at t'
    have hκ := TreeR.mul_lt_mul_of_pos_left hu hlt
    rw [mul_comm u x,he,mul_comm u] at hκ
    have hkx : κ*x = 𝟙 + -d := by
      unfold κ
      rw [mul_assoc,mul_comm u x,he,mul_one]
    exact ⟨κ,d,δ,hκ,hd0,rfl,hdn,TreeR.lt_of_le_of_lt hdl hd1,hkx⟩

theorem threshold_from_one_wait (v : TreeN → F) (k : TreeN)
    (hv : 𝟘 < v k) (hu : v k < 𝟙)
    (hc : ∀ κ : F, 𝟙 < κ → ∃ f : TreeN → F, Codes f (waiting p g κ 𝟙 v (s o)))
    {y : F} (hy : 𝟘 ≤ y) (hyu : y ≤ 𝟙) : y < 𝟙 ∨ y = 𝟙 := by
    let w := start_cell p g (v k)
    let x := lamp p g w
    have hw : Live p g w := live_contact p g _ _ (ready_live p g)
    obtain ⟨hx,hxu⟩ := initial_interior p g hv hu
    obtain ⟨κ,d,δ,hκ,hδ,hd,hd0,hdu,hκx⟩ := adjustable_gain hx hxu hy hyu
    have h1 : d < 𝟙 := by
      have t := TreeR.add_lt_add_right (-x) hx
      rw [zero_add,add_neg_cancel] at t
      have ti := TreeR.add_lt_add_right (𝟙:F) t
      rw [zero_add,add_comm (-x) 𝟙] at ti
      exact TreeR.lt_trans hdu ti
    have h2 : 𝟘 ≤ κ*x := by rw [hκx]; exact gap_nonneg (TreeR.le_of_lt h1)
    have h3 : κ*x ≤ 𝟙 := by
      rw [hκx]
      have t := TreeR.add_le_add_left (𝟙:F) (TreeR.neg_le_neg hd0)
      rwa [neg_zero,add_zero] at t
    have hc' : response (κ*x) = κ*x := r84C_clampR_fixed 𝟙 TOField.zero_le_one (κ*x) h2 h3
    have hr : reserve (κ*x) = d := by rw [reserve,hc',hκx,neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add]
    let l := lamp p g (renew p g κ w)
    have hg : 𝟙 + -l = (𝟙 + -x)*(d*d) := by
      have e := renew_gap p g κ hw
      change 𝟙 + -l = (𝟙 + -x)*(reserve (κ*x)*reserve (κ*x)) at e
      rwa [hr] at e
    have hwf : waiting p g κ 𝟙 v (s o) k ↔ l < 𝟙 := by
      unfold waiting
      rw [one_mul]
      change (𝟘 < v k ∧ l < 𝟙) ↔ l < 𝟙
      exact ⟨fun h => h.2,fun t => ⟨hv,t⟩⟩
    obtain ⟨f,hf⟩ := hc κ hκ
    rcases hf k with no|yes
    · right
      have hnl : ¬ l < 𝟙 := fun t => no.2 (hwf.mpr t)
      have hl : l = 𝟙 := TreeR.le_antisymm (lamp_bounds p g (live_contact p g κ x hw)).2
        (TreeR.le_of_not_lt hnl)
      have hz : (𝟙 + -x)*(d*d) = 𝟘 := by rw [← hg,hl,add_neg_cancel]
      have hs := TreeR.eq_zero_of_mul_eq_zero_of_apart (Or.inr (CNNA.PaperERegeneration.gap_pos hxu)) hz
      have hdZ : d = 𝟘 := by
        apply TreeR.eq_of_not_not_eq
        intro hn
        exact hn (TreeR.eq_zero_of_mul_eq_zero_of_ne hn hs)
      have hz' : δ*(𝟙 + -y) = 𝟘 := hd.symm.trans hdZ
      have hyz := TreeR.eq_zero_of_mul_eq_zero_of_apart (Or.inr hδ) hz'
      exact (eq_from_gap_zero hyz).symm
    · left
      have hl := hwf.mp yes.2
      have ha : RApart ((𝟙 + -x)*(d*d)) 𝟘 := by rw [← hg]; exact Or.inr (CNNA.PaperERegeneration.gap_pos hl)
      have hdA := TreeR.apart_of_apart_mul_left (TreeR.apart_of_apart_mul_right ha)
      have hdA' : RApart (δ*(𝟙 + -y)) 𝟘 := hd ▸ hdA
      rcases TreeR.apart_of_apart_mul_right hdA' with a|a
      · exact False.elim (TreeR.not_lt_of_le (gap_nonneg hyu) a)
      · exact from_gap a

theorem arbitrary_gain_codes_imply_lpo (v : TreeN → F) (k : TreeN)
    (hv : 𝟘 < v k) (hu : v k < 𝟙)
    (hc : ∀ κ : F, 𝟙 < κ → ∃ f : TreeN → F, Codes f (waiting p g κ 𝟙 v (s o))) :
    TreeR.LPO := by
    apply (ff_drp_exact_real_unit_drain_iff_lpo (K:=QStar)).mp
    intro y hy hyu
    exact (ff_drp_exact_unit_threshold hy hyu).mpr
      (threshold_from_one_wait p g v k hv hu hc hy hyu)

private theorem mark_one_of_sum {a b : TreeN} (e : a+b = TreeN.one) :
    GateLedger.mark a = true ∨ GateLedger.mark b = true := by
    cases a with
    | nil =>
      have hb : b = TreeN.one := by
        change TreeN.zero+b = TreeN.one at e
        rwa [TreeN.zero_add] at e
      exact Or.inr (congrArg GateLedger.mark hb)
    | cons c a => exact Or.inl rfl

theorem some_actual_start (j : Child (r248Arity o)) (n : TreeN) :
    ∃ i early : Bool, starts i early (s n) = true := by
    rcases (CNNA.PaperETemporal.Substep.resolution j n).2.1 with l|r
    · rcases mark_one_of_sum l.2.1 with a|b
      · refine ⟨false,false,?_⟩
        rw [starts,stepAt,ite_eq_right (by decide : ¬ false = true),
          CNNA.PaperELimit.feed,ite_eq_right (by decide : ¬ false = true)]
        exact a
      · refine ⟨true,false,?_⟩
        rw [starts,stepAt,ite_eq_right (by decide : ¬ false = true),
          CNNA.PaperELimit.feed,ite_eq_left (rfl : true = true)]
        exact b
    · rcases mark_one_of_sum r.1 with a|b
      · refine ⟨false,true,?_⟩
        rw [starts,stepAt,ite_eq_left (rfl : true = true),
          CNNA.PaperELimit.feed,ite_eq_right (by decide : ¬ false = true)]
        exact a
      · refine ⟨true,true,?_⟩
        rw [starts,stepAt,ite_eq_left (rfl : true = true),
          CNNA.PaperELimit.feed,ite_eq_left (rfl : true = true)]
        exact b

theorem actual_arbitrary_gain_codes_imply_lpo (j : Child (r248Arity o))
    (hc : ∀ κ : F, 𝟙 < κ → ∀ i early : Bool,
      ∃ f : TreeN → F, Codes f (waiting p g κ 𝟙 (excess i early) (s o))) :
    TreeR.LPO := by
    obtain ⟨i,early,hs⟩ := some_actual_start j o
    have hv := (excess_pos_iff j i early (s o)).mpr hs
    have hu : excess i early (s o) < 𝟙 := by
      unfold excess excessQ
      rw [ite_eq_left hs]
      exact (CNNA.PaperELimit.contact_interior j i early (s o)).2
    exact arbitrary_gain_codes_imply_lpo p g (excess i early) (s o) hv hu
      (fun κ hk => hc κ hk i early)

end CNNA.PaperEWaiting.CodeBoundary
