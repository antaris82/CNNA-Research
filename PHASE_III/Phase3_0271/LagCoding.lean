import Phase3_0271.LagMasks

/-!
Pointwise elimination of the lag-two overlap by a finite shift.  The mask H has
return times four or five.  In a window of five H's there is one hit, or there
are two endpoint hits forcing a central low cut.  With the central low cut
present the two windows shifted outwards each have exactly one hit.  This
partitions both overlaps without introducing angles, equidistribution or a
stochastic independence assumption.
-/
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperETemporal
open CNNA.PaperELimit LocalStar.Rootless.PortBridge

namespace CNNA.PaperELagCoding
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one

private theorem single (i : TreeN) (hd : dip (s (s (s (s i)))) = false) :
    high (s (s i)) + high (s (s (s i))) + high (s (s (s (s i)))) +
      high (s (s (s (s (s i))))) + high (s (s (s (s (s (s i)))))) = 𝟙 := by
  unfold high
  cases h₂ : cut (s (s i)) with
  | true =>
    have ⟨a,b,c⟩ := cut_spacing _ h₂
    have d : cut (s (s (s (s (s (s i)))))) = false :=
      Bool.eq_false_iff.mpr (fun he => Bool.eq_false_iff.mp hd (cut_sandwich _ h₂ he))
    rw [a,b,c,d,bit_one,bit_zero,add_zero,add_zero,add_zero,add_zero]
  | false =>
    cases h₃ : cut (s (s (s i))) with
    | true =>
      have ⟨a,b,c⟩ := cut_spacing _ h₃
      rw [a,b,c,bit_one,bit_zero,zero_add,add_zero,add_zero,add_zero]
    | false =>
      cases h₄ : cut (s (s (s (s i)))) with
      | true =>
        have ⟨a,b,_⟩ := cut_spacing _ h₄
        rw [a,b,bit_one,bit_zero,zero_add,zero_add,add_zero,add_zero]
      | false =>
        cases h₅ : cut (s (s (s (s (s i))))) with
        | true =>
          rw [(cut_spacing _ h₅).1,bit_one,bit_zero,zero_add,zero_add,zero_add,add_zero]
        | false =>
          rw [cut_return apparatus.out (s i) h₂ h₃ h₄ h₅,bit_one,bit_zero,
            zero_add,zero_add,zero_add,zero_add]

private theorem vanish {a : Bool} (h : bit a = 𝟘) : a = false := by
  cases a
  · rfl
  · have hh : (𝟘:F)<𝟙 := TreeR.zero_lt_one
    rw [bit_one] at h
    rw [h] at hh
    exact False.elim (TreeR.lt_irrefl _ hh)

private theorem side_left (i : TreeN) (a : cut (s (s (s i))) = false) (b : cut (s (s (s (s i)))) = false)
    (c : cut (s (s (s (s (s i))))) = false) : high (s i) + high (s (s i)) = (𝟙:F) := by
  unfold high
  cases d : cut (s i) with
  | true => rw [(cut_spacing _ d).1,bit_zero,add_zero,bit_one]
  | false =>
    cases e : cut (s (s i)) with
    | false => exact False.elim (Bool.eq_false_iff.mp c (cut_return apparatus.out i d e a b))
    | true => rw [bit_zero,zero_add,bit_one]

private theorem side_right (i : TreeN) (a : cut (s (s (s i))) = false) (b : cut (s (s (s (s i)))) = false)
    (c : cut (s (s (s (s (s i))))) = false) : high (s (s (s (s (s (s i)))))) + high (s (s (s (s (s (s (s i))))))) = (𝟙:F) := by
  unfold high
  cases d : cut (s (s (s (s (s (s i)))))) with
  | true => rw [(cut_spacing _ d).1,bit_zero,add_zero,bit_one]
  | false => rw [cut_return apparatus.out (s (s i)) a b c d,bit_zero,zero_add,bit_one]

theorem overlap (i : TreeN) (p : PairBlock (s (s i))) (q : PairBlock (s (s (s (s i))))) :
    high (s (s i)) + high (s (s (s i))) + high (s (s (s (s i)))) +
      high (s (s (s (s (s i))))) + high (s (s (s (s (s (s i)))))) +
      (high (s i) * low (s (s (s (s i)))) + low (s (s (s (s i)))) * high (s (s (s (s (s (s (s i)))))))) =
      𝟙 + low (s (s (s (s i)))) := by
  cases hd : dip (s (s (s (s i)))) with
  | false =>
    have he : low (s (s (s (s i)))) = 𝟘 := by rw [low,hd,bit_zero]
    rw [he,mul_zero,zero_mul,add_zero,single i hd]
  | true =>
    have he : low (s (s (s (s i)))) = 𝟙 := by rw [low,hd,bit_one]
    have hp := p.hl
    have hq := q.lh
    rw [he,mul_one] at hp
    rw [he,one_mul] at hq
    have h₃ : cut (s (s (s i))) = false := vanish hp
    have h₄ : cut (s (s (s (s i)))) = false :=
      Bool.eq_false_iff.mpr (fun h => Bool.eq_false_iff.mp (cut_dip _ h) hd)
    have h₅ : cut (s (s (s (s (s i))))) = false := vanish hq
    have hm : high (s (s (s (s i)))) = 𝟘 := by rw [high,h₄,bit_zero]
    rw [he,mul_one,one_mul,hp,hm,hq,add_zero,add_zero,add_zero,
      add_add_add_comm,add_comm (high (s (s i))),side_left i h₃ h₄ h₅,side_right i h₃ h₄ h₅]

private theorem reorder (a b c d x y l : F) (e : x+y = 𝟙+l) :
    (a+b + -y)+(c+d) = a+x+d+b+c+ -l+ -𝟙 := by
  have he : -y = x+ -l+ -𝟙 := by
    apply add_left_cancel (a := 𝟙+l)
    have hh : (𝟙+l)+ -y = x := by rw [← e,add_assoc,add_neg_cancel,add_zero]
    rw [hh,← add_assoc,← add_assoc,add_right_comm (𝟙+l),add_assoc 𝟙,
      add_neg_cancel,add_zero,add_right_comm 𝟙,add_neg_cancel,zero_add]
  rw [he]
  let L := PE.var o
  let T := PE.var (s o)
  let U := PE.var (s (s o))
  let V := PE.var (s (s (s o)))
  let W := PE.var (s (s (s (s o))))
  let X := PE.var (s (s (s (s (s o)))))
  let I := PE.var (s (s (s (s (s (s o))))))
  exact polyCheck_sound (lookup [l,a,b,c,d,x,𝟙]) (show polyCheck
    ((T+U+(X+ -L+ -I))+(V+W)) (T+X+W+U+V+ -L+ -I) = true from by decide +kernel)

theorem lag_two (n : TreeN) :
    event TreeN.two (s (n+n)) + event TreeN.two (s (s (s (s (n+n))))) =
      bit (cut (s (n+n))) + bit (cut (s (s (n+n)))) + bit (cut (s (s (s (n+n))))) +
      bit (cut (s (s (s (s (n+n)))))) + bit (cut (s (s (s (s (s (n+n))))))) +
      bit (cut (s (s (s (s (s (s (n+n)))))))) + bit (cut (s (s (s (s (s (s (s (n+n))))))))) +
      bit (dip (s (s (n+n)))) + bit (dip (s (s (s (s (s (s (n+n)))))))) +
      -bit (dip (s (s (s (s (n+n)))))) + -𝟙 := by
  have p := pair_block n
  have q := pair_block (s n)
  have r := pair_block (s (s n))
  have t := pair_block (s (s (s n)))
  simp only [TreeN.succ_add,TreeN.add_succ] at q r t
  rw [odd_lag_two _ p q,even_lag_two _ r t,add_add_add_comm,← neg_add,add_right_comm (_+_) (_+_) ]
  have hr := reorder (high (s (n+n))) (low (s (s (n+n)))) (low (s (s (s (s (s (s (n+n)))))))) (high (s (s (s (s (s (s (s (n+n))))))))) _ _ _ (overlap (n+n) q r)
  unfold high low at hr
  rw [← add_assoc (bit (cut (s (n+n)))),← add_assoc (bit (cut (s (n+n)))),← add_assoc (bit (cut (s (n+n)))),← add_assoc (bit (cut (s (n+n))))] at hr
  exact hr

end CNNA.PaperELagCoding
