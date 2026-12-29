import SurvivalCalibration
import TimeSchedule

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.NativeEuler CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.SurvivalCalibration CNNA.D2TimeSchedule
namespace CNNA.SurvivalInverse
local notation "F" => TreeR QStar
local notation "Q" => QStar
local notation "P" => cl104Pow
local notation "R" => nativeOutletSurvival
local notation "T" => CNNA.EarlyInlet.scaledTime
local notation "sixteen" => (ofQ sixteenQ : F)
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "L" => TreeN.PathLE
local notation "Lt" => TreeN.PathLT
local notation "E" => (fun k => (ofQ (eps (K := Q) k) : F))

theorem eps_half (k : TreeN) : E (s k)+E (s k)=E k := by
  rw [← ofQ_add,eps_succ_add]

theorem eventually_strict {f g : TreeN → F} {x y : F}
    (hf : ConvergesTo f x) (hg : ConvergesTo g y) (hxy : x<y) :
    ∃ m : TreeN, ∀ b, L m b → f b<g b := by
  have hg0 := TreeR.add_lt_add_right (-x) hxy
  rw [add_neg_cancel] at hg0
  obtain ⟨q,hq0,hq⟩ := TreeR.exists_rat_between hg0
  have hq' : (𝟘:Q)<q := TreeR.lt_of_ofQ_lt (by rw [ofQ_zero]; exact hq0)
  obtain ⟨k,hk⟩ := exists_eps_lt_rat hq'
  have he : E k<y+ -x := TreeR.lt_trans (ofQ_lt_ofQ hk) hq
  have hxy' := TreeR.add_lt_add_right x he
  rw [add_assoc,neg_add_cancel,add_zero,add_comm] at hxy'
  obtain ⟨m,hm⟩ := hf (s k)
  obtain ⟨n,hn⟩ := hg (s k)
  refine ⟨TreeN.maxN m n,fun b hb => ?_⟩
  have hu := (hm b (TreeN.le_of_maxN_le_left hb)).1
  have hv := (hn b (TreeN.le_of_maxN_le_right hb)).2
  have h := TreeR.lt_of_le_of_lt (TreeR.add_le_add_right (E (s k)) hu) (by rwa [add_assoc,eps_half])
  have hh := TreeR.lt_of_lt_of_le h hv
  have hh' := TreeR.add_lt_add_right (-(E (s k))) hh
  rwa [add_assoc,add_neg_cancel,add_zero,add_assoc,add_neg_cancel,add_zero] at hh'

theorem survival_antitone (b i j : TreeN) (h : L i j) : P (R b) j≤P (R b) i := by
  obtain ⟨d,hd⟩ := TreeN.exists_of_le h
  rw [hd,pow_add]
  have hb := native_outlet_survival_interval b
  have hi := pow_unit (TreeR.le_of_lt hb.1) (TreeR.le_of_lt hb.2) i
  have hj := pow_unit (TreeR.le_of_lt hb.1) (TreeR.le_of_lt hb.2) d
  have hh := TreeR.mul_le_mul_of_nonneg_left hi.1 hj.2
  rwa [mul_one] at hh

theorem survival_lt_count (b i j : TreeN) (h : P (R b) j<P (R b) i) : Lt i j := by
  rcases TreeN.le_or_lt j i with hh|hh
  · exact False.elim (TreeR.not_lt_of_le (survival_antitone b j i hh) h)
  · exact hh

theorem actual_survival_recovers_duration (n : TreeN → TreeN) (τ u : F)
    (hτ : 𝟘≤τ) (hu : ExpNeg (sixteen*τ) u)
    (hs : ConvergesTo (fun b => P (R b) (n b)) u) :
    ConvergesTo (fun b => T b (n b)) τ := by
  intro k
  let e := E (s k)
  have he : 𝟘<e := zero_lt_ofQ_eps _
  have hτp := c109_add_nonneg hτ (TreeR.le_of_lt he)
  obtain ⟨upper,_,htop⟩ := any_nonnegative_duration (τ+e) hτp
  have hup0 := TreeR.add_lt_add_right τ he
  rw [zero_add,add_comm] at hup0
  obtain ⟨v,hv⟩ := exp_exists (sixteen*(τ+e)) (c109_mul_nonneg (TreeR.le_of_lt sixteen_pos) hτp)
  have huv := exp_strict _ _ _ _ (c109_mul_nonneg (TreeR.le_of_lt sixteen_pos) hτ)
    (TreeR.mul_lt_mul_of_pos_left sixteen_pos hup0) hu hv
  obtain ⟨a,ha⟩ := eventually_strict (scaled_survival upper _ v htop hv) hs huv
  obtain ⟨b,hb⟩ := htop (s k)
  let m := TreeN.maxN a b
  have htopbound : ∀ j, L m j → T j (n j)≤τ+E k := by
    intro j hj
    have hh := survival_lt_count j (n j) (upper j) (ha j (TreeN.le_of_maxN_le_left hj))
    exact TreeR.le_trans (CNNA.EarlyInlet.time_mono j (TreeN.le_of_lt hh))
      (by have h := (hb j (TreeN.le_of_maxN_le_right hj)).1; change _≤τ+e+e at h; rwa [add_assoc,eps_half] at h)
  rcases TreeR.lt_cotrans τ (ofQ_eps_succ_lt (K := Q) k) with hlow|hsmall
  · have hτm := c109_sub_nonneg_of_le (TreeR.le_of_lt hlow)
    obtain ⟨lower,_,hlowtime⟩ := any_nonnegative_duration (τ+ -e) hτm
    have hneg := TreeR.add_lt_add_right (-e) he
    rw [zero_add,add_neg_cancel] at hneg
    have hτlt := TreeR.add_lt_add_right τ hneg
    rw [zero_add,add_comm] at hτlt
    obtain ⟨w,hw⟩ := exp_exists (sixteen*(τ+ -e)) (c109_mul_nonneg (TreeR.le_of_lt sixteen_pos) hτm)
    have hwu := exp_strict _ _ _ _ (c109_mul_nonneg (TreeR.le_of_lt sixteen_pos) hτm)
      (TreeR.mul_lt_mul_of_pos_left sixteen_pos hτlt) hw hu
    obtain ⟨d,hd⟩ := eventually_strict hs (scaled_survival lower _ w hlowtime hw) hwu
    obtain ⟨f,hf⟩ := hlowtime (s k)
    refine ⟨TreeN.maxN m (TreeN.maxN d f),fun j hj => ⟨htopbound j (TreeN.le_of_maxN_le_left hj),?_⟩⟩
    have hj' := TreeN.le_of_maxN_le_right hj
    have h := survival_lt_count j (lower j) (n j) (hd j (TreeN.le_of_maxN_le_left hj'))
    have hb' := TreeR.le_trans (hf j (TreeN.le_of_maxN_le_right hj')).2
      (TreeR.add_le_add_right e (CNNA.EarlyInlet.time_mono j (TreeN.le_of_lt h)))
    change τ+ -e≤T j (n j)+e at hb'
    have hb'' := TreeR.add_le_add_right e hb'
    rwa [add_assoc,neg_add_cancel,add_zero,add_assoc,eps_half] at hb''
  · refine ⟨m,fun j hj => ⟨htopbound j hj,?_⟩⟩
    have h := TreeR.add_le_add_right (E k) (CNNA.EarlyInlet.time_nonneg j (n j))
    rw [zero_add] at h
    exact TreeR.le_trans (TreeR.le_of_lt hsmall) h

end CNNA.SurvivalInverse
