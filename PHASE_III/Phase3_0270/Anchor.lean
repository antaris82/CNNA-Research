import Phase3_0270.ReturnLaw

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open CNNA.PaperELimit LocalStar.Rootless.PortBridge CNNA.PaperEPrototype
open CNNA.PaperFOutletLimit
open CNNA.LocalGate CNNA.IntrinsicCounter
namespace CNNA.PaperECalibration

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "H" => c109Half
local notation "L" => TreeN.PathLE
local notation "num" => (TreeR.natR : TreeN → F)

private theorem lshift (z : F) {x y : F} (h : x<y) : z+x < z+y := by
  rw [add_comm z,add_comm z]
  exact TreeR.add_lt_add_right _ h

private theorem reference_line {a b c e : F} {p m : TreeN} (ha : 𝟘<a) (hb : 𝟘<b)
    (hs : a+b=𝟙+𝟙) (hc : c=a ∨ c=b) (he : 𝟘<e)
    (he₁ : e+e<a*H) (he₂ : e+(e+e)<b*H) (hr : Step a e p m) :
    num m < line a c (u+p) ∧ line a c (u+p) < num (s m) := by
  have hc' : 𝟘 ≤ c ∧ c ≤ 𝟙+𝟙 := by
    rw [← hs]
    rcases hc with rfl|rfl
    · have h := TreeR.add_le_add_left c (TreeR.le_of_lt hb)
      rw [add_zero] at h
      exact ⟨TreeR.le_of_lt ha,h⟩
    · have h := TreeR.add_le_add_right c (TreeR.le_of_lt ha)
      rw [zero_add] at h
      exact ⟨TreeR.le_of_lt hb,h⟩
  have hce := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt he) hc'.2
  rw [mul_comm e c,left_distrib,mul_one] at hce
  have hlo := TreeR.mul_le_mul_of_nonneg_left hc'.1 hr.lower
  rw [mul_zero,left_distrib] at hlo
  have hhi := hr.upper u
  rw [show margin u=𝟘 from SeedBounds.first,zero_add] at hhi
  have hup := TreeR.le_trans (TreeR.mul_le_mul_of_nonneg_left hc'.1 hhi) hce
  have id : line a c (u+p) = num m+(a*H+(drift a p m+c*margin (u+p))) := by
    rw [line,phaseLine,TreeR.natR_add,TreeR.natR_one,right_distrib,one_mul,drift,
      add_left_comm (num m),← add_assoc (num m),add_left_comm (num m),add_neg_cancel,add_zero,
      add_assoc]
  rw [id,successor]
  constructor
  · have Hlt := TreeR.lt_of_le_of_lt hce he₁
    have Hpos := ltplus hr.nonneg (lshift (c*margin (u+p)) Hlt)
    rw [zero_add] at Hpos
    have Hfinal := lshift (num m) (TreeR.lt_of_le_of_lt hlo Hpos)
    rwa [add_zero,add_comm (c*margin (u+p)),add_left_comm (drift a p m)] at Hfinal
  · have Hl := TreeR.lt_of_le_of_lt (TreeR.add_le_add hr.small hup) he₂
    have Hfinal := lshift (num m) (lshift (a*H) Hl)
    rwa [← right_distrib,hs,right_distrib,one_mul,c109_half_double] at Hfinal

theorem anchor {A B : TreeN → TreeN} {a b : F} {N : TreeN}
    (ha : 𝟘<a) (hb : 𝟘<b) (hs : a+b=𝟙+𝟙) (h : Meter false a A) (g : Meter true b B)
    (ht : Tail A B N) (hr : Returns a) (n : TreeN) (hn : L N n) : s (A n+B n) = n := by
  obtain ⟨d,hd,hd₁,hd₂⟩ := shrink (TreeR.mul_pos ha c109_half_pos) (TreeR.mul_pos hb c109_half_pos)
  obtain ⟨e,he,he₁,_⟩ := shrink hd hd
  have he₂ := TreeR.add_le_add_left e (TreeR.le_of_lt he)
  rw [add_zero] at he₂
  have he₃ := TreeR.le_trans he₂ (TreeR.le_of_lt he₁)
  have he₄ := TreeR.add_le_add_right d (TreeR.le_of_lt hd)
  rw [zero_add] at he₄
  have ha' := TreeR.lt_trans he₁ (TreeR.lt_of_le_of_lt he₄ hd₁)
  have hb' := TreeR.lt_of_le_of_lt (TreeR.add_le_add he₃ (TreeR.le_of_lt he₁)) hd₂
  apply Decidable.byContradiction (dec := TreeN.decEq _ _)
  intro hbad
  apply hr N e he
  rintro ⟨p,m,hp,step⟩
  have hn' := TreeN.le_trans (TreeN.le_of_lt hp) (TreeN.le_add p u)
  rw [TreeN.add_comm p] at hn'
  exact hbad (tail_recover ht hn'
    (pin hs h g (fun _ hc => reference_line ha hb hs hc he ha' hb' step)) n hn)

end CNNA.PaperECalibration
