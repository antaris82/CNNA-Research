import Phase3_0270.BoxStep

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperETemporal LocalStar.Rootless.PortBridge
namespace CNNA.PaperEPrototype.ReturnStep

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "H" => c109Half
local notation "L" => TreeN.PathLE
local notation "Lt" => TreeN.PathLT
local notation "num" => (TreeR.natR : TreeN → F)
local notation "M" => r173RotationMul

private theorem diff (r : F) (i p j l : TreeN) :
    gap r (i+p) l + -gap r i j = num p*r + num j + -num l := by
  rw [gap,gap,TreeR.natR_add,right_distrib,add_comm (num i*r),add_right_comm (num p*r),
    add_comm (num i*r),add_sub_add_right,neg_neg,add_right_comm]

theorem gap_diff (r : F) (i p j m : TreeN) :
    gap r (i+p) (j+m) + -gap r i j = gap r p m := by
  rw [diff,TreeR.natR_add,add_comm (num j) (num m),add_sub_add_right,gap]

private theorem nonneg_count (r : F) (hr : 𝟘 < r) (i p j l : TreeN) (e : F)
    (he : e < 𝟙) (hg : Tiny (gap r (i+p) l + -gap r i j) e) : L j l := by
  apply TreeN.le_of_not_lt
  intro h
  have hnum : num (s l) ≤ num j := ofQ_le_ofQ (TOField.natCast_le (TreeN.succ_le_of_lt h))
  rw [← TreeN.add_one,TreeR.natR_add,TreeR.natR_one] at hnum
  have hw := TreeR.add_le_add (num_times_nonneg p hr) hnum
  rw [zero_add] at hw
  have hh := TreeR.add_le_add_right (-num l) hw
  rw [add_right_comm (num l),add_neg_cancel,zero_add] at hh
  rw [diff] at hg
  exact TreeR.not_lt_of_le (TreeR.le_trans hh hg.2) he

theorem raw (r : F) (hr : 𝟘 < r) (n : TreeN) (t : F) (ht : 𝟘 < t) (ht1 : t < 𝟙) :
    ¬¬∃ p m, Lt n p ∧ Tiny (gap r p m) t ∧ Near p t := by
  intro no
  apply box r hr n (H*t) (TreeR.mul_pos c109_half_pos ht)
  intro i j k l hk hg hx hy
  obtain ⟨p,rfl⟩ := TreeN.exists_of_le (TreeN.le_trans (TreeN.le_add i n) (TreeN.le_of_lt hk))
  have hp := TreeN.lt_of_add_lt_add_left hk
  have hz := near_of_gap i p _ hx hy
  rw [half_split] at hz
  have hh := hg.widen (TreeR.le_of_lt (half_smaller ht))
  obtain ⟨m,rfl⟩ := TreeN.exists_of_le (nonneg_count r hr i p j l t ht1 hh)
  rw [gap_diff] at hh
  exact no ⟨p,m,hp,hh,hz⟩

private theorem shrink (x y : F) (hx : 𝟘 < x) (hy : 𝟘 < y) : ∃ t : F, 𝟘 < t ∧ t < x ∧ t < y := by
  cases TreeR.lt_cotrans y (half_smaller hx) with
  | inl h => exact ⟨H*x,TreeR.mul_pos c109_half_pos hx,half_smaller hx,h⟩
  | inr h => exact ⟨H*y,TreeR.mul_pos c109_half_pos hy,TreeR.lt_trans (half_smaller hy) h,half_smaller hy⟩


theorem together (r : F) (hr : 𝟘 < r) (n₀ : TreeN) (ε : F) (he : 𝟘 < ε) :
    ¬¬∃ p m, Lt n₀ p ∧ 𝟘 ≤ num p*r + -num m ∧ Tiny (num p*r + -num m) ε ∧
      Tiny ((z p).1 + -𝟙) ε ∧ Tiny (z p).2 ε := by
  intro no
  obtain ⟨x,hx,hxe,hx1⟩ := shrink ε 𝟙 he TreeR.zero_lt_one
  let t := H*(H*x)
  have ht : 𝟘 < t := TreeR.mul_pos c109_half_pos (TreeR.mul_pos c109_half_pos hx)
  have hx2 := half_smaller hx
  have htx : t < x := TreeR.lt_trans (half_smaller (TreeR.mul_pos c109_half_pos hx)) hx2
  have ht1 := TreeR.lt_trans htx hx1
  have hte := TreeR.le_of_lt (TreeR.lt_trans htx hxe)
  apply raw r hr n₀ t ht ht1
  rintro ⟨p,m,hp,hg,hz⟩
  have hn : 𝟘 ≤ gap r p m := by
    apply TreeR.le_of_not_lt
    intro neg
    have hneg := TreeR.add_lt_add_right (-gap r p m) neg
    rw [add_neg_cancel,zero_add] at hneg
    obtain ⟨d,hd,hdt,hdg⟩ := shrink t (-gap r p m) ht hneg
    apply raw r hr (p+n₀) d hd (TreeR.lt_trans hdt ht1)
    rintro ⟨q,l,hq,hqg,hqz⟩
    obtain ⟨b,rfl⟩ := TreeN.exists_of_le (TreeN.le_trans (TreeN.le_add p n₀) (TreeN.le_of_lt hq))
    have hb := TreeN.lt_of_add_lt_add_left hq
    have hle := TreeR.le_of_lt hdt
    have hdiff := (hqg.widen hle).minus hg
    have hx' := (hqz.1.widen hle).minus hz.1
    rw [add_sub_add_right] at hx'
    have hy' := (hqz.2.widen hle).minus hz.2
    have hbz := near_of_gap p b (t+t) hx' hy'
    have hs : t+t = H*x := half_split (H*x)
    rw [hs,half_split] at hbz
    rw [hs] at hdiff
    obtain ⟨v,rfl⟩ := TreeN.exists_of_le (nonneg_count r hr p b m l (H*x) (TreeR.lt_trans hx2 hx1) hdiff)
    have hp0 := TreeR.add_le_add hqg.1 (TreeR.le_of_lt hdg)
    rw [neg_add_cancel,gap_diff] at hp0
    rw [gap_diff] at hdiff
    exact no ⟨b,v,hb,hp0,hdiff.widen (TreeR.le_of_lt (TreeR.lt_trans hx2 hxe)),
      hbz.1.widen (TreeR.le_of_lt hxe),hbz.2.widen (TreeR.le_of_lt hxe)⟩
  exact no ⟨p,m,hp,hn,hg.widen hte,hz.1.widen hte,hz.2.widen hte⟩

end CNNA.PaperEPrototype.ReturnStep
