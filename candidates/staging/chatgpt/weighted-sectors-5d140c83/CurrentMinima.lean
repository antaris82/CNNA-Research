import CurrentCut

open CSR CRing TreeR
open LocalStar.PolyId
namespace CNNA.WeightedSectors
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
set_option maxHeartbeats 600000


namespace Cut
variable {V : Type} (C : Cut V)

theorem priceSum {a b : F} (ha : 𝟘 < a) (hb : 𝟘 < b) : 𝟘 < a+b :=
    (pos_iff _).2 (rpos_add ((pos_iff _).1 ha) ((pos_iff _).1 hb))

theorem outerBalanced {a : V} (ha : C.outer a) (hz : C.flux a = 𝟘) : C.narrow a := by
    refine ⟨a,C.nil,ha,C.cb.zero,hz.trans C.empty.symm,C.separate _ _ ?_⟩
    intro y
    rw [C.bp,C.pair0,add_zero]

theorem innerBalanced {b : V} (hb : C.small b) (hz : C.flux b = 𝟘) : C.narrow b := by
    refine ⟨C.nil,b,C.ca.zero,hb,C.empty.trans hz.symm,C.separate _ _ ?_⟩
    intro y
    rw [C.bp,C.pair0,zero_add]

theorem chargeDiff (x y : V) : C.flux (C.diff x y) = C.flux x + -C.flux y := by
    unfold Energy.diff
    rw [C.charge,one_mul,neg_mul,one_mul]

theorem chargeTimes (a : F) (x : V) : C.flux (C.times a x) = a*C.flux x := by
    unfold Energy.times
    rw [C.charge,zero_mul,add_zero]

theorem pricePair {a b : V} (ha : C.outer a) (hb : C.small b) :
        C.B (C.plus a b) (C.plus a b) = C.B a a + C.B b b := by
    rw [C.bp,C.pr,C.pr,C.symm b a,C.disjoint ha (C.inside hb),add_zero,zero_add]

variable {P Q : V → V}

theorem wideUnit (hq : C.Projects C.broad Q) : ∃ z, C.UnitCost C.wide z := by
    obtain ⟨b,hb,h1⟩ := C.downstream
    obtain ⟨hy,h0⟩ := hq.lands b
    refine ⟨C.diff b (Q b),C.unitOfBalanced _ C.cd _ (C.cd.lin (C.inside hb) hy _ _) ?_ ?_⟩
    · rw [C.chargeDiff,h1,h0,neg_zero,add_zero]
    · intro w hw h
      rw [C.bd,hq.test b w ⟨hw,h⟩,add_neg_cancel]

theorem positiveProjection (hp : C.Projects C.narrow P)
        {z : V} (hz : C.UnitCost C.wide z) : 𝟘 < C.B (P z) (P z) := by
    obtain ⟨a,ha,ha1⟩ := C.upstream
    obtain ⟨b,hb,hb1⟩ := C.downstream
    have hu := C.nontrivial (Or.inr hz.mem) hz.one
    apply C.positiveTest _ (C.plus a b)
    · rw [C.pricePair ha hb]
      exact priceSum (C.nontrivial (Or.inl ha) ha1) (C.nontrivial (Or.inr (C.inside hb)) hb1)
    · have h : C.narrow (C.plus a b) := ⟨a,b,ha,hb,ha1.trans hb1.symm,rfl⟩
      rw [hp.test _ _ h,C.pr,C.symm z a,C.disjoint ha hz.mem,zero_add,
          hz.response _ (C.inside hb),hb1,one_mul]
      exact mul_pos hu hu

theorem unitCurrents (hp : C.Projects C.narrow P) (hq : C.Projects C.broad Q) :
        ∃ g f z, C.UnitCost C.outer g ∧ C.UnitCost C.small f ∧ C.UnitCost C.wide z := by
    obtain ⟨z,hz⟩ := C.wideUnit hq
    have ht := C.positiveProjection hp hz
    obtain ⟨a,b,ha,hb,hab,he⟩ := hp.lands z
    rw [hp.test z _ (hp.lands z),he,C.pr,C.symm z a,C.disjoint ha hz.mem,zero_add,
        hz.response _ (C.inside hb)] at ht
    have hpos := posFromProduct (C.nontrivial (Or.inr hz.mem) hz.one) ht
    obtain ⟨i,hi⟩ := positiveInverse hpos
    rw [mul_comm] at hi
    refine ⟨C.times i a,C.times i b,z,?_,?_,hz⟩
    · refine C.unitOfBalanced _ C.ca _ (C.ca.lin ha ha _ _) ?_ ?_
      · rw [C.chargeTimes,hab,hi]
      · intro y hy h0
        have h := hp.test z _ (C.outerBalanced hy h0)
        rw [he,C.bp,C.symm b y,C.disjoint hy (C.inside hb),add_zero,C.symm z y,
            C.disjoint hy hz.mem] at h
        rw [C.bt,h,mul_zero]
    · refine C.unitOfBalanced _ C.cb _ (C.cb.lin hb hb _ _) ?_ ?_
      · rw [C.chargeTimes,hi]
      · intro y hy h0
        have h := hp.test z _ (C.innerBalanced hy h0)
        rw [he,C.bp,C.disjoint ha (C.inside hy),zero_add,hz.response _ (C.inside hy),
            h0,zero_mul] at h
        rw [C.bt,h,mul_zero]

end Cut
end CNNA.WeightedSectors
