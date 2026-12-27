import Phase3_0271.D3AllContactMean

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperELag CNNA.PaperEWaiting CNNA.PaperEWaiting.PhaseArc
open CNNA.PaperEPrototype.ReturnStep

namespace CNNA.PaperEWaiting.ArcIntervals

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "H" => c109Half
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

private theorem rev_lt {x y : F} (h : x<y) : -y< -x := by
  have t := TreeR.add_lt_add_right (-y) h
  rw [add_neg_cancel] at t
  have z := TreeR.add_lt_add_right (-x) t
  rwa [add_right_comm,add_neg_cancel,zero_add,zero_add] at z

private theorem comp_lt {x y : F} (h : x<y) : 𝟙+ -y<𝟙+ -x := by
  have t := TreeR.add_lt_add_right 𝟙 (rev_lt h)
  rwa [add_comm (-y),add_comm (-x)] at t

private theorem comp_zero {x : F} (h : x<𝟙) : 𝟘<𝟙+ -x := gap_pos h
private theorem comp_one {x : F} (h : 𝟘<x) : 𝟙+ -x<𝟙 := by
  have t:=rev_lt h
  rw [neg_zero] at t
  have z:=TreeR.add_lt_add_right 𝟙 t
  rwa [zero_add,add_comm (-x)] at z

private theorem comp_invol (x : F) : 𝟙+ -(𝟙+ -x)=x := by
  rw [neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add]

private theorem width_index (j : TreeN) : D (s (j+s j))=stride j := by unfold stride; rw [TreeN.succ_add]

def intervalCode (j : TreeN) (f : TreeN→F) (L U : F) : Prop := ∀ n,
  (f n=𝟘 ∨ f n=𝟙) ∧ (f n=𝟙 → L≤phaseAt j n ∧ phaseAt j n≤U) ∧
  (L<phaseAt j n → phaseAt j n<U → f n=𝟙)

private theorem side_one {a : F} {j : TreeN} {f : TreeN→F} (h : Arc stride (phaseAt j) f a)
    (n : TreeN) (p : 𝟙+ -a < phaseAt j n) : f n=𝟙 := by
  rcases h.sector n with t|t
  · have q := TreeR.add_lt_add_right a p
    rw [add_assoc,neg_add_cancel,add_zero] at q
    exact False.elim (TreeR.not_lt_of_le t.2 q)
  · exact t.1

private theorem side_zero {a : F} {j : TreeN} {f : TreeN→F} (h : Arc stride (phaseAt j) f a)
    (n : TreeN) (p : phaseAt j n < 𝟙+ -a) : f n=𝟘 := by
  rcases h.sector n with t|t
  · exact t.1
  · have q := TreeR.add_lt_add_right a p
    rw [add_assoc,neg_add_cancel,add_zero] at q
    exact False.elim (TreeR.not_lt_of_le t.2 q)

private theorem ones_bound {a : F} {j : TreeN} {f : TreeN→F} (h : Arc stride (phaseAt j) f a)
    (n : TreeN) (p : f n=𝟙) : 𝟙+ -a ≤ phaseAt j n := by
  rcases h.sector n with t|t
  · rw [p] at t
    exact False.elim (TreeR.lt_irrefl _ (t.1 ▸ TreeR.zero_lt_one))
  · have z := TreeR.add_le_add_right (-a) t.2
    rwa [add_assoc,add_neg_cancel,add_zero] at z

private theorem zero_bound {a : F} {j : TreeN} {f : TreeN→F} (h : Arc stride (phaseAt j) f a)
    (n : TreeN) (p : f n=𝟘) : phaseAt j n ≤ 𝟙+ -a := by
  rcases h.sector n with t|t
  · have z := TreeR.add_le_add_right (-a) t.2
    rwa [add_assoc,add_neg_cancel,add_zero] at z
  · rw [p] at t
    exact False.elim (TreeR.lt_irrefl _ (t.1 ▸ TreeR.zero_lt_one))

theorem wrap_interval (j k m : TreeN) (h : D (s m)<D (s k)) :
    let f := fun n => rotateCode j k n+ -rotateCode j m n
    intervalCode j f (𝟙+ -D (s k)) (𝟙+ -D (s m)) ∧ Mean f (D (s k)+ -D (s m)) := by
  let f := rotateCode j k
  let g := rotateCode j m
  let a := D (s k)
  let b := D (s m)
  have hf := orbit_arc j k
  have hg := orbit_arc j m
  have hn : 𝟙+ -a<𝟙+ -b := comp_lt h
  refine ⟨?_,(hf.mean aperiodic).plus (hg.mean aperiodic).negate⟩
  intro n
  have hbit : f n=𝟘 ∨ f n=𝟙 := (hf.sector n).elim (fun z => Or.inl z.1) (fun z => Or.inr z.1)
  have gbit : g n=𝟘 ∨ g n=𝟙 := (hg.sector n).elim (fun z => Or.inl z.1) (fun z => Or.inr z.1)
  change ((f n+ -g n=𝟘 ∨ f n+ -g n=𝟙) ∧
    (f n+ -g n=𝟙 → 𝟙+ -a≤phaseAt j n ∧ phaseAt j n≤𝟙+ -b) ∧
    (𝟙+ -a<phaseAt j n → phaseAt j n<𝟙+ -b → f n+ -g n=𝟙))
  refine ⟨?_,?_,?_⟩
  · rcases hbit with z|z <;> rcases gbit with w|w
    · left; rw [z,w,neg_zero,add_zero]
    · exact False.elim (TreeR.not_lt_of_le (TreeR.le_trans (ones_bound hg n w) (zero_bound hf n z)) hn)
    · right; rw [z,w,neg_zero,add_zero]
    · left; rw [z,w,add_neg_cancel]
  · intro v
    rcases hbit with z|z
    · rcases gbit with w|w
      · rw [z,w,neg_zero,add_zero] at v
        exact False.elim (TreeR.lt_irrefl _ (v ▸ TreeR.zero_lt_one))
      · exact False.elim (TreeR.not_lt_of_le (TreeR.le_trans (ones_bound hg n w) (zero_bound hf n z)) hn)
    · rcases gbit with w|w
      · exact ⟨ones_bound hf n z,zero_bound hg n w⟩
      · rw [z,w,add_neg_cancel] at v
        exact False.elim (TreeR.lt_irrefl _ (v ▸ TreeR.zero_lt_one))
  · intro p q
    change rotateCode j k n+ -rotateCode j m n=𝟙
    rw [side_one hf n p,side_zero hg n q,neg_zero,add_zero]

private theorem choose_below (x ε : F) (hx : 𝟘<x) (hx1 : x<𝟙) (he : 𝟘<ε) :
    ∃ k : TreeN, x+ -ε<D (s k) ∧ D (s k)<x := by
  obtain ⟨d,hd,hdx,hde⟩ := smaller hx he
  have hlow : 𝟘≤x+ -d := TreeR.le_of_lt (gap_pos hdx)
  have hhigh : x+ -d<x := by
    have t:=rev_lt hd
    rw [neg_zero] at t
    have z:=TreeR.add_lt_add_right x t
    rwa [zero_add,add_comm (-d)] at z
  obtain ⟨k,h1,h2⟩ := aperiodic.dense hlow hhigh hx1
  have h3:=TreeR.add_lt_add_right x (rev_lt hde)
  rw [add_comm (-ε),add_comm (-d)] at h3
  exact ⟨k+s k,by rw [width_index]; exact TreeR.lt_trans h3 h1,by rwa [width_index]⟩

private theorem choose_above (x ε : F) (hx : 𝟘<x) (hx1 : x<𝟙) (he : 𝟘<ε) :
    ∃ k : TreeN, x<D (s k) ∧ D (s k)<x+ε := by
  obtain ⟨d,hd,hdx,hde⟩ := smaller (gap_pos hx1) he
  have hhigh : x+d<𝟙 := by
    have z:=TreeR.add_lt_add_right x hdx
    rwa [add_comm d x,add_assoc,neg_add_cancel,add_zero] at z
  obtain ⟨k,h1,h2⟩ := aperiodic.dense (TreeR.le_of_lt hx) (above hd) hhigh
  have h3:=TreeR.add_lt_add_right x hde
  rw [add_comm d x,add_comm ε x] at h3
  exact ⟨k+s k,by rwa [width_index],by rw [width_index]; exact TreeR.lt_trans h2 h3⟩

private theorem code_order_interval {j : TreeN} {f g : TreeN→F} {L U l u' : F}
    (hf : intervalCode j f L U) (hg : intervalCode j g l u') (ha : l<L) (hb : U<u') : ∀ n, f n≤g n := by
  intro n
  rcases (hf n).1 with z|z
  · rw [z]
    rcases (hg n).1 with a|a
    · rw [a]; exact TreeR.le_refl _
    · rw [a]; exact TreeR.le_of_lt TreeR.zero_lt_one
  · obtain ⟨h1,h2⟩ := (hf n).2.1 z
    have q := (hg n).2.2 (TreeR.lt_of_lt_of_le ha h1) (TreeR.lt_of_le_of_lt h2 hb)
    rw [z,q]
    exact TreeR.le_refl _

theorem interval_arc_bounds (j : TreeN) (f : TreeN→F) {L U : F}
    (hL : 𝟘<L) (hLU : L<U) (hU : U<𝟙) (hf : intervalCode j f L U) : ArcBounds f (U+ -L) := by
  intro δ hδ
  let x:=𝟙+ -U
  let y:=𝟙+ -L
  have hx : 𝟘<x := comp_zero hU
  have hx1 : x<𝟙 := comp_one (TreeR.lt_trans hL hLU)
  have hy : 𝟘<y := comp_zero (TreeR.lt_trans hLU hU)
  have hy1 : y<𝟙 := comp_one hL
  have hxy : x<y := comp_lt hLU
  have hgap := gap_pos hxy
  obtain ⟨e,he,heδ,heg⟩ := smaller (TreeR.mul_pos c109_half_pos hδ) (TreeR.mul_pos c109_half_pos hgap)
  have htwo : e+e < y+ -x := by
    have a := TreeR.add_lt_add_right e heg
    have b := TreeR.add_le_add_left (H*(y+ -x)) (TreeR.le_of_lt heg)
    have z:=TreeR.lt_of_lt_of_le a b
    rwa [half_split] at z
  have hed : e+e<δ := by
    have a := TreeR.add_lt_add_right e heδ
    have b := TreeR.add_le_add_left (H*δ) (TreeR.le_of_lt heδ)
    have z := TreeR.lt_of_lt_of_le a b
    rwa [half_split] at z
  obtain ⟨a,ha,hay⟩ := choose_below y e hy hy1 he
  obtain ⟨b,hxb,hb⟩ := choose_above x e hx hx1 he
  obtain ⟨A,hyA,hA⟩ := choose_above y e hy hy1 he
  obtain ⟨B,hB,hBx⟩ := choose_below x e hx hx1 he
  have hmid : x+e<y+ -e := by
    have h := TreeR.add_lt_add_right x htwo
    rw [add_assoc y,neg_add_cancel,add_zero] at h
    have z:=TreeR.add_lt_add_right (-e) h
    rw [add_right_comm (e+e),add_assoc (e+e),add_assoc e e,← add_assoc e (-e) x,add_neg_cancel,zero_add,add_comm e x] at z
    -- normalize the small difference by associativity and cancellation
    exact z
  have hba := TreeR.lt_trans hb (TreeR.lt_trans hmid ha)
  have hBA := TreeR.lt_trans hBx (TreeR.lt_trans hxy hyA)
  let lo:=fun n => rotateCode j a n+ -rotateCode j b n
  let hi:=fun n => rotateCode j A n+ -rotateCode j B n
  obtain ⟨hl,hlm⟩ := wrap_interval j a b hba
  obtain ⟨hr,hrm⟩ := wrap_interval j A B hBA
  have hLlo : L<𝟙+ -D (s a) := by
    have q := comp_lt hay
    rwa [show 𝟙+ -y=L from comp_invol L] at q
  have hloU : 𝟙+ -D (s b)<U := by
    have q := comp_lt hxb
    rwa [show 𝟙+ -x=U from comp_invol U] at q
  have hhiL : 𝟙+ -D (s A)<L := by
    have q := comp_lt hyA
    rwa [show 𝟙+ -y=L from comp_invol L] at q
  have hUhi : U<𝟙+ -D (s B) := by
    have q := comp_lt hBx
    rwa [show 𝟙+ -x=U from comp_invol U] at q
  refine ⟨lo,hi,D (s a)+ -D (s b),D (s A)+ -D (s B),hlm,hrm,?_,?_,?_⟩
  · intro n
    exact ⟨code_order_interval hl hf hLlo hloU n,code_order_interval hf hr hhiL hUhi n⟩
  · have h1:=TreeR.add_le_add (TreeR.le_of_lt ha) (TreeR.neg_le_neg (TreeR.le_of_lt hb))
    have h2 : y+ -x=U+ -L := by unfold y x; rw [neg_add,neg_neg,add_add_add_comm,add_neg_cancel,zero_add,add_comm]
    rw [neg_add,add_add_add_comm,← neg_add,h2] at h1
    have h3 := TreeR.add_le_add_right (e+e) h1
    rw [add_assoc,neg_add_cancel,add_zero] at h3
    exact TreeR.le_trans h3 (TreeR.add_le_add_left _ (TreeR.le_of_lt hed))
  · have h1:=TreeR.add_le_add (TreeR.le_of_lt hA) (TreeR.neg_le_neg (TreeR.le_of_lt hB))
    have h2 : y+ -x=U+ -L := by unfold y x; rw [neg_add,neg_neg,add_add_add_comm,add_neg_cancel,zero_add,add_comm]
    rw [neg_add,neg_neg,add_add_add_comm,h2] at h1
    exact TreeR.le_trans h1 (TreeR.add_le_add_left _ (TreeR.le_of_lt hed))

theorem interval_mean (j : TreeN) (f : TreeN→F) {L U : F}
    (hL : 𝟘<L) (hLU : L<U) (hU : U<𝟙) (hf : intervalCode j f L U) : Mean f (U+ -L) :=
  arc_mean (interval_arc_bounds j f hL hLU hU hf)

end CNNA.PaperEWaiting.ArcIntervals
