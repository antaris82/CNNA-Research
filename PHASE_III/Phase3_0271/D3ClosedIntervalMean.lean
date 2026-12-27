import Phase3_0271.D3StepCuts

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open LocalStar.SComplex
open CNNA.PaperELag CNNA.PaperELagCoding CNNA.PaperEWaiting
open CNNA.PaperEWaiting.ArcIntervals CNNA.PaperEWaiting.RealLattice CNNA.PaperEWaiting.StepCuts
open CNNA.PaperEPrototype.ReturnStep

namespace CNNA.PaperEWaiting.ClosedIntervalMean

local notation "F" => TreeR QStar
local notation "H" => c109Half
set_option maxRecDepth 4096
set_option maxHeartbeats 150000

structure Interval where
  lower : F
  upper : F
  lower_range : 𝟘≤lower ∧ lower≤𝟙
  upper_range : 𝟘≤upper ∧ upper≤𝟙

def Interval.length (I : Interval) : F := vmax (I.upper+ -I.lower) 𝟘
def Interval.interior (I : Interval) (x : F) : Prop := I.lower<x ∧ x<I.upper
def Interval.closure (I : Interval) (x : F) : Prop := I.lower≤x ∧ x≤I.upper

def Interval.code (I : Interval) (j : TreeN) (f : TreeN→F) : Prop :=
  intervalCode j f I.lower I.upper

def Interval.empty : Interval := ⟨𝟘,𝟘,⟨TreeR.le_refl _,TreeR.le_of_lt TreeR.zero_lt_one⟩,⟨TreeR.le_refl _,TreeR.le_of_lt TreeR.zero_lt_one⟩⟩

theorem length_nonneg (I : Interval) : 𝟘≤I.length := max_right _ _

theorem length_ordered (I : Interval) (h : I.lower≤I.upper) : I.length=I.upper+ -I.lower :=
  max_of_ge (real_sub_nonneg h)

theorem length_extend (I : Interval) : I.length=vmax I.lower I.upper+ -I.lower := by
  unfold Interval.length vmax
  rw [neg_zero,add_zero,zero_add]
  have e : I.lower+ -I.upper= -(I.upper+ -I.lower) := by rw [neg_add,neg_neg,add_comm]
  rw [e]
  unfold posPart
  rw [absR_neg]
  have eq : I.upper+H*(-(I.upper+ -I.lower)+absR (I.upper+ -I.lower))+ -I.lower =
      H*(I.upper+ -I.lower+absR (I.upper+ -I.lower)) := by
    let x:=I.upper+ -I.lower
    have e' : I.upper+H*(-x+absR x)+ -I.lower=x+H*(-x+absR x) := by
      rw [add_right_comm]
    rw [e',left_distrib,left_distrib,mul_neg]
    have he : x+ -(H*x)=H*x := by
      have h:=congrArg (fun t : F => t+ -(H*x)) (half_split x)
      rw [add_assoc,add_neg_cancel,add_zero] at h
      exact h.symm
    rw [← add_assoc,he]
  exact eq.symm

private theorem bit_nonneg {v : F} (h : v=𝟘 ∨ v=𝟙) : 𝟘≤v := by
  rcases h with a|a
  · rw [a]; exact TreeR.le_refl _
  · rw [a]; exact TreeR.le_of_lt TreeR.zero_lt_one

private theorem bit_le_one {v : F} (h : v=𝟘 ∨ v=𝟙) : v≤𝟙 := by
  rcases h with a|a
  · rw [a]; exact TreeR.le_of_lt TreeR.zero_lt_one
  · rw [a]; exact TreeR.le_refl _

private theorem neq_bits (h : (𝟘:F)=𝟙) : False := by
  exact TreeR.lt_irrefl _ (h ▸ TreeR.zero_lt_one)

theorem empty_code (j : TreeN) : Interval.empty.code j (fun _=>𝟘) := by
  intro n
  exact ⟨Or.inl rfl,(fun h=>False.elim (neq_bits h)),(fun a b=>False.elim (TreeR.lt_irrefl _ (TreeR.lt_trans a b)))⟩

theorem empty_len : Interval.empty.length=𝟘 := by
  unfold Interval.length Interval.empty
  rw [neg_zero,add_zero,max_of_le (TreeR.le_refl _)]

structure Approx (I : Interval) (j : TreeN) where
  lower : Interval
  upper : Interval
  lo : TreeN→F
  hi : TreeN→F
  loCode : lower.code j lo
  hiCode : upper.code j hi
  loMean : Mean lo lower.length
  hiMean : Mean hi upper.length
  loStrong : ∀ n, lo n=𝟙 → I.interior (phaseAt j n)
  hiStrong : ∀ n, I.closure (phaseAt j n) → hi n=𝟙

private theorem neglt {a b : F} (h : a<b) : -b< -a := by
  have t:=TreeR.add_lt_add_right (-b) h
  rw [add_neg_cancel] at t
  have z:=TreeR.add_lt_add_right (-a) t
  rwa [add_right_comm,add_neg_cancel,zero_add,zero_add] at z

private theorem plus_lt {x y z : F} (h : x<y) : z+x<z+y := by
  have t:=TreeR.add_lt_add_right z h
  rwa [add_comm x z,add_comm y z] at t

private theorem rem_lt {x y z : F} (h : x+z<y+z) : x<y := by
  have t:=TreeR.add_lt_add_right (-z) h
  rwa [add_assoc,add_neg_cancel,add_zero,add_assoc,add_neg_cancel,add_zero] at t

private theorem rem_le {x y z : F} (h : x+z≤y+z) : x≤y := by
  have t:=TreeR.add_le_add_right (-z) h
  rwa [add_assoc,add_neg_cancel,add_zero,add_assoc,add_neg_cancel,add_zero] at t

private theorem outer_cut (I : Interval) (j : TreeN) (ε : F) (he : 𝟘<ε) :
    ∃ U : Interval, ∃ f : TreeN→F, U.code j f ∧ Mean f U.length ∧
      (∀ n, I.closure (phaseAt j n)→f n=𝟙) ∧ U.length≤I.length+(ε+ε) ∧
      Near U.lower I.lower ε ∧ Near U.upper (vmax I.lower I.upper) ε := by
  let t:=vmax I.lower I.upper
  have ht : 𝟘≤t ∧ t≤𝟙 := ⟨TreeR.le_trans I.lower_range.1 (max_left _ _),max_le I.lower_range.2 I.upper_range.2⟩
  obtain ⟨l,hl,hle,hll⟩:=lower_cut I.lower ε I.lower_range.1 I.lower_range.2 he
  obtain ⟨u,hu,hue,htu⟩:=upper_cut t ε ht.1 ht.2 he
  have hlt : l.value<u.value := by
    rcases hle with a|a
    · exact TreeR.lt_of_lt_of_le a (TreeR.le_trans (max_left _ _) htu)
    · rcases hue with b|b
      · rw [a]; exact TreeR.lt_of_le_of_lt ht.1 b
      · rw [a,b]; exact TreeR.zero_lt_one
  let V : Interval:=⟨l.value,u.value,cut_range l,cut_range u⟩
  let f:=fun n=>l.code j n+ -(u.code j n)
  obtain ⟨hc,hm⟩:=interval_from_cuts j l u hlt
  have hVL:V.length=u.value+ -l.value:=length_ordered V (TreeR.le_of_lt hlt)
  refine ⟨V,f,hc,by rw [hVL]; exact hm,?_,?_,?_,?_⟩
  · intro n hn
    have ha:l.code j n=𝟙 := by
      rcases hle with a|a
      · exact cut_one j l n (TreeR.lt_of_lt_of_le a hn.1)
      · rw [a]; rfl
    have hb:u.code j n=𝟘 := by
      rcases hue with b|b
      · exact cut_zero j u n (TreeR.lt_of_le_of_lt (TreeR.le_trans hn.2 (max_right _ _)) b)
      · rw [b]; rfl
    change l.code j n+ -(u.code j n)=𝟙
    rw [ha,hb,neg_zero,add_zero]
  · rw [hVL,length_extend I]
    have w:=TreeR.add_le_add (TreeR.le_of_lt hu) (TreeR.neg_le_neg (TreeR.le_of_lt hl))
    rw [neg_add,neg_neg,add_add_add_comm,← add_assoc,add_assoc (t+ -I.lower),add_comm ε ε] at w
    exact w
  · change Near l.value I.lower ε
    constructor
    · exact TreeR.le_trans hll (TreeR.le_of_lt (above he))
    · have z:=TreeR.add_lt_add_right ε hl
      rw [add_assoc,neg_add_cancel,add_zero] at z
      exact TreeR.le_of_lt z
  · change Near u.value t ε
    exact ⟨TreeR.le_of_lt hu,TreeR.le_trans htu (TreeR.le_of_lt (above he))⟩

private theorem inner_cut (I : Interval) (j : TreeN) (δ ε : F) (he : 𝟘<ε) (hf : ε+ε<δ) :
    ∃ L : Interval, ∃ f : TreeN→F, L.code j f ∧ Mean f L.length ∧
      (∀ n, f n=𝟙→I.interior (phaseAt j n)) ∧ I.length≤L.length+δ ∧
      Near L.lower I.lower δ ∧ Near L.upper I.upper δ := by
  have hh : I.lower+(ε+ε)<I.lower+δ := plus_lt hf
  rcases TreeR.lt_cotrans I.upper hh with h|h
  · obtain ⟨l,hl,hle,hll⟩:=upper_cut I.lower ε I.lower_range.1 I.lower_range.2 he
    obtain ⟨u,hu,hue,htu⟩:=lower_cut I.upper ε I.upper_range.1 I.upper_range.2 he
    have hmid : I.lower+ε<I.upper+ -ε := by
      have a:=TreeR.add_lt_add_right (-ε) h
      rw [add_assoc I.lower,add_assoc ε,add_neg_cancel,add_zero] at a
      exact a
    have hlt:=TreeR.lt_trans hl (TreeR.lt_trans hmid hu)
    let V : Interval:=⟨l.value,u.value,cut_range l,cut_range u⟩
    let f:=fun n=>l.code j n+ -(u.code j n)
    obtain ⟨hc,hm⟩:=interval_from_cuts j l u hlt
    have hVL:V.length=u.value+ -l.value:=length_ordered V (TreeR.le_of_lt hlt)
    have hL:I.lower<l.value := by
      rcases hle with a|a
      · exact a
      · rw [a] at hlt
        exact False.elim (TreeR.not_lt_of_le (cut_range u).2 hlt)
    have hU:u.value<I.upper := by
      rcases hue with b|b
      · exact b
      · rw [b] at hlt
        exact False.elim (TreeR.not_lt_of_le (cut_range l).1 hlt)
    refine ⟨V,f,hc,by rw [hVL]; exact hm,?_,?_,?_,?_⟩
    · intro n hf'
      have z:=(hc n).2.1 hf'
      exact ⟨TreeR.lt_of_lt_of_le hL z.1,TreeR.lt_of_le_of_lt z.2 hU⟩
    · have hI:=length_ordered I (TreeR.le_of_lt (TreeR.lt_of_lt_of_le hL (TreeR.le_trans (TreeR.le_of_lt hlt) htu)))
      rw [hI,hVL]
      have w:=TreeR.add_le_add (TreeR.le_of_lt hu) (TreeR.neg_le_neg (TreeR.le_of_lt hl))
      rw [neg_add,add_add_add_comm,← neg_add] at w
      have w':=(TreeR.add_le_add_right (ε+ε) w)
      rw [add_assoc,neg_add_cancel,add_zero] at w'
      exact TreeR.le_trans w' (TreeR.add_le_add_left _ (TreeR.le_of_lt hf))
    · have he' : ε≤δ := TreeR.le_of_lt (TreeR.lt_trans (above (x:=ε) he) hf)
      apply near_weaken (e:=ε) _ he'
      change Near l.value I.lower ε
      exact ⟨TreeR.le_of_lt hl,TreeR.le_trans hll (TreeR.le_of_lt (above he))⟩
    · have he' : ε≤δ := TreeR.le_of_lt (TreeR.lt_trans (above (x:=ε) he) hf)
      apply near_weaken (e:=ε) _ he'
      change Near u.value I.upper ε
      constructor
      · exact TreeR.le_trans htu (TreeR.le_of_lt (above he))
      · have z:=TreeR.add_lt_add_right ε hu
        rw [add_assoc,neg_add_cancel,add_zero] at z
        exact TreeR.le_of_lt z
  · let l := vmax I.lower I.upper
    let V : Interval := ⟨l,I.upper,
      ⟨TreeR.le_trans I.lower_range.1 (max_left _ _),max_le I.lower_range.2 I.upper_range.2⟩,I.upper_range⟩
    have hd : 𝟘<δ := TreeR.lt_trans he (TreeR.lt_trans (above (x:=ε) he) hf)
    have hl : I.upper≤l := max_right _ _
    have hV : V.length=𝟘 := by
      unfold Interval.length
      change vmax (I.upper+ -l) 𝟘=𝟘
      have w:=TreeR.add_le_add_right (-l) hl
      rw [add_neg_cancel] at w
      exact max_of_le w
    have hc : V.code j (fun _=>𝟘) := by
      intro n
      refine ⟨Or.inl rfl,(fun h=>False.elim (neq_bits h)),?_⟩
      intro a b
      exact False.elim (TreeR.not_lt_of_le hl (TreeR.lt_trans a b))
    refine ⟨V,fun _=>𝟘,hc,by rw [hV]; exact Mean.const _,?_,?_,?_,?_⟩
    · intro n h'; exact False.elim (neq_bits h')
    · rw [hV,zero_add]
      apply max_le
      · have z:=TreeR.add_lt_add_right (-I.lower) h
        rw [add_right_comm,add_neg_cancel,zero_add] at z
        exact TreeR.le_of_lt z
      · exact TreeR.le_of_lt hd
    · change Near l I.lower δ
      exact ⟨max_le (TreeR.le_of_lt (above hd)) (TreeR.le_of_lt h),
        TreeR.le_trans (max_left _ _) (TreeR.le_of_lt (above hd))⟩
    · exact near_self I.upper δ (TreeR.le_of_lt hd)

theorem bracket (I : Interval) (j : TreeN) (δ : F) (hd : 𝟘<δ) :
    ∃ a : Approx I j, I.length≤a.lower.length+δ ∧ a.upper.length≤I.length+δ := by
  let ε:=H*(H*δ)
  have h1:=TreeR.mul_pos c109_half_pos hd
  have he:=TreeR.mul_pos c109_half_pos h1
  have hε:ε+ε<δ := by
    have t:=above (x:=H*δ) h1
    unfold ε
    rw [half_split]
    rwa [half_split] at t
  obtain ⟨L,l,hL,hmL,hlo,hgapL,_,_⟩:=inner_cut I j δ ε he hε
  obtain ⟨U,u,hU,hmU,hhi,hgapU,_,_⟩:=outer_cut I j ε he
  refine ⟨⟨L,U,l,u,hL,hU,hmL,hmU,hlo,hhi⟩,hgapL,?_⟩
  exact TreeR.le_trans hgapU (TreeR.add_le_add_left _ (TreeR.le_of_lt hε))

theorem arbitrary_interval_mean (I : Interval) (j : TreeN) (f : TreeN→F) (hf : I.code j f) :
    Mean f I.length := by
  apply arc_mean
  intro δ hd
  obtain ⟨a,hL,hU⟩:=bracket I j δ hd
  refine ⟨a.lo,a.hi,a.lower.length,a.upper.length,a.loMean,a.hiMean,?_,hL,hU⟩
  intro n
  constructor
  · rcases (a.loCode n).1 with h|h
    · rw [h]; exact bit_nonneg (hf n).1
    · have h' := a.loStrong n h
      have z:=(hf n).2.2 h'.1 h'.2
      rw [h,z]
      exact TreeR.le_refl _
  · rcases (hf n).1 with h|h
    · rw [h]; exact bit_nonneg (a.hiCode n).1
    · have z:=a.hiStrong n ((hf n).2.1 h)
      rw [h,z]; exact TreeR.le_refl _

def Interval.normalized (I : Interval) : Interval :=
  ⟨I.lower,vmax I.lower I.upper,I.lower_range,
    ⟨TreeR.le_trans I.lower_range.1 (max_left _ _),max_le I.lower_range.2 I.upper_range.2⟩⟩

theorem normalized_ordered (I : Interval) : I.normalized.lower≤I.normalized.upper := max_left _ _

theorem normalized_interior (I : Interval) (x : F) : I.normalized.interior x ↔ I.interior x := by
  constructor
  · intro h
    rcases lt_max_cases h.2 with a|a
    · exact False.elim (TreeR.lt_irrefl _ (TreeR.lt_trans h.1 a))
    · exact ⟨h.1,a⟩
  · intro h
    exact ⟨h.1,TreeR.lt_of_lt_of_le h.2 (max_right _ _)⟩

theorem normalized_closure (I : Interval) (x : F) : I.closure x → I.normalized.closure x :=
  fun h => ⟨h.1,TreeR.le_trans h.2 (max_right _ _)⟩

theorem normalized_length (I : Interval) : I.normalized.length=I.length := by
  rw [length_ordered I.normalized (normalized_ordered I),length_extend I]
  rfl

def IntervalNear (I J : Interval) (e : F) : Prop := Near I.lower J.lower e ∧ Near I.upper J.upper e

theorem bracket_near (I : Interval) (j : TreeN) (δ : F) (hd : 𝟘<δ) (hI : I.lower≤I.upper) :
    ∃ a : Approx I j, IntervalNear a.lower I δ ∧ IntervalNear a.upper I δ := by
  let ε:=H*(H*δ)
  have h1:=TreeR.mul_pos c109_half_pos hd
  have he:=TreeR.mul_pos c109_half_pos h1
  have hε:ε+ε<δ := by
    have t:=above (x:=H*δ) h1
    unfold ε
    rw [half_split]
    rwa [half_split] at t
  obtain ⟨L,l,hL,hmL,hlo,_,hLa,hLb⟩:=inner_cut I j δ ε he hε
  obtain ⟨U,u,hU,hmU,hhi,_,hUa,hUb⟩:=outer_cut I j ε he
  have he' : ε≤δ := TreeR.le_of_lt (TreeR.lt_trans (above (x:=ε) he) hε)
  rw [max_of_le hI] at hUb
  exact ⟨⟨L,U,l,u,hL,hU,hmL,hmU,hlo,hhi⟩,⟨hLa,hLb⟩,
    ⟨near_weaken hUa he',near_weaken hUb he'⟩⟩

end CNNA.PaperEWaiting.ClosedIntervalMean
