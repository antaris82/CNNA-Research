import Phase3_0271.D3EarlyInterior

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperETemporal CNNA.PaperELag
open CNNA.PaperEWaiting.ActualCross CNNA.PaperEWaiting.ContactCross CNNA.PaperEWaiting.Transverse
open CNNA.PaperEWaiting.EarlyInterior CNNA.PaperEPrototype.ReturnStep

namespace CNNA.PaperEWaiting.EarlyBox

local notation "F" => TreeR QStar
local notation "Q" => QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "H" => c109Half
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

private theorem scale_upper {x B y r : F} (h : Tiny x B) (hy : Tiny y r) (hn : 𝟘 ≤ y) : x*y ≤ B*r := by
  have h1 := TreeR.mul_le_mul_of_nonneg_left hn h.2
  have h2 := TreeR.mul_le_mul_of_nonneg_left (pos_of_tiny h) hy.2
  rw [mul_comm y x,mul_comm y B] at h1
  exact TreeR.le_trans h1 h2

private theorem prod_upper {x B y r : F} (h : Tiny x B) (hy : Tiny y r) : x*y ≤ B*r := by
  apply TreeR.le_of_not_lt
  intro ht
  have hn : 𝟘 ≤ y := by
    apply TreeR.le_of_not_lt
    intro hl
    have hh := scale_upper h.negate hy.negate (nneg (TreeR.le_of_lt hl))
    rw [neg_mul_neg] at hh
    exact TreeR.not_lt_of_le hh ht
  exact TreeR.not_lt_of_le (scale_upper h hy hn) ht

theorem tiny_product {x B y r : F} (h : Tiny x B) (hy : Tiny y r) : Tiny (x*y) (B*r) := by
  refine ⟨?_,prod_upper h hy⟩
  have hh := flip (prod_upper h.negate hy)
  rwa [neg_mul,neg_neg] at hh

private theorem bounded (x : F) : ∃ b : F, 𝟘 < b ∧ Tiny x b := by
  obtain ⟨n,h1,h2⟩ := TreeR.archimedean_abs x
  let B : F := 𝟙+TreeR.natR n
  have hp : 𝟘 < B := TreeR.lt_of_lt_of_le TreeR.zero_lt_one (by
    have h := TreeR.add_le_add_left (𝟙:F) (CNNA.PaperECompletion.num_nonneg n)
    rwa [add_zero] at h)
  have hB : TreeR.natR n ≤ B := by
    have h := TreeR.add_le_add_right (TreeR.natR n) (TreeR.le_of_lt (TreeR.zero_lt_one (K:=QStar)))
    rwa [zero_add] at h
  exact ⟨B,hp,(show Tiny x (TreeR.natR n) from ⟨TreeR.le_of_lt h2,TreeR.le_of_lt h1⟩).widen hB⟩

private theorem invpos (x : F) (h : 𝟘 < x) : ∃ u : F, x*u=𝟙 ∧ 𝟘 < u := by
  obtain ⟨u,hu⟩ := TreeR.exists_inv_of_apart (Or.inr h : RApart x 𝟘)
  exact ⟨u,hu,c109_pos_of_mul_pos h (by rw [mul_comm,hu]; exact TreeR.zero_lt_one)⟩

theorem profile_box (i : Bool) (p f : Q) (ε : F) (hε : 𝟘 < ε) : ∃ δ : F, 𝟘 < δ ∧
    ∀ x y X Y : F, Tiny (x+ -X) δ → Tiny (y+ -Y) δ →
      Tiny (profile i p f x y+ -profile i p f X Y) ε := by
  obtain ⟨a,ha,hA⟩ := bounded (cA i)
  obtain ⟨b,hb,hB⟩ := bounded (cB i f)
  have hp : 𝟘 < a+b := TreeR.lt_trans ha (above hb)
  obtain ⟨u,hu,hup⟩ := invpos (a+b) hp
  let δ:=ε*u
  refine ⟨δ,TreeR.mul_pos hε hup,?_⟩
  intro x y X Y hx hy
  have h := (tiny_product hA hx).plus (tiny_product hB hy)
  rw [← right_distrib,mul_left_comm (a+b) ε,hu,mul_one] at h
  have e : profile i p f x y+ -profile i p f X Y = cA i*(x+ -X)+cB i f*(y+ -Y) := by
    unfold profile signal
    let A := PE.var o
    let B := PE.var (s o)
    let C := PE.var (s (s o))
    let Xv := PE.var (s (s (s o)))
    let Yv := PE.var (s (s (s (s o))))
    let Xr := PE.var (s (s (s (s (s o)))))
    let Yr := PE.var (s (s (s (s (s (s o))))))
    exact polyCheck_sound (lookup [cA i,cB i f,center i (halfQ*(p+f)),x,y,X,Y]) (show polyCheck
      (C+(A*Xv+B*Yv)+ -(C+(A*Xr+B*Yr))) (A*(Xv+ -Xr)+B*(Yv+ -Yr))=true from by decide +kernel)
  rwa [← e] at h

private theorem preserve_lower {r x y e : F} (h : Tiny (y+ -x) e) (hm : e < x+ -r) : r < y := by
  have h1 := TreeR.add_lt_add_right r hm
  rw [add_assoc,neg_add_cancel,add_zero,add_comm e r] at h1
  exact rem_lt (TreeR.lt_of_lt_of_le h1 (from_small h).2)

private theorem preserve_upper {r x y e : F} (h : Tiny (y+ -x) e) (hm : e < r+ -x) : y < r := by
  have h1 := TreeR.add_lt_add_right x hm
  rw [add_assoc,neg_add_cancel,add_zero,add_comm e x] at h1
  exact TreeR.lt_of_le_of_lt (from_small h).1 h1

theorem admissible_box (i : Bool) (ε X Y : F) (h : Admissible i ε X Y) : ∃ δ : F, 𝟘 < δ ∧
    ∀ x y : F, Tiny (x+ -X) δ → Tiny (y+ -Y) δ → Admissible i ε x y := by
  let l := ofQ (parity i)
  let p := profile i (parity i) 𝟘 X Y
  let q := profile i (parity i) earlyQ X Y
  obtain ⟨hp1,hp2,hq1,hq2,hq3⟩ := h
  have hq3' := TreeR.add_lt_add_right l hq3
  rw [add_assoc,neg_add_cancel,add_zero] at hq3'
  obtain ⟨e1,he1,h11,h12⟩ := smaller (gap_pos hp1) (gap_pos hp2)
  obtain ⟨e2,he2,h21,h22⟩ := smaller (gap_pos hq1) (gap_pos hq2)
  obtain ⟨e3,he3,h31,h32⟩ := smaller he1 he2
  obtain ⟨e,he,h4,h5⟩ := smaller he3 (gap_pos hq3')
  obtain ⟨δ1,hd1,hb1⟩ := profile_box i (parity i) 𝟘 e he
  obtain ⟨δ2,hd2,hb2⟩ := profile_box i (parity i) earlyQ e he
  obtain ⟨δ,hd,hδ1,hδ2⟩ := smaller hd1 hd2
  refine ⟨δ,hd,?_⟩
  intro x y hX hY
  have a := hb1 x y X Y (hX.widen (TreeR.le_of_lt hδ1)) (hY.widen (TreeR.le_of_lt hδ1))
  have b := hb2 x y X Y (hX.widen (TreeR.le_of_lt hδ2)) (hY.widen (TreeR.le_of_lt hδ2))
  have h1 := preserve_lower a (TreeR.lt_trans (TreeR.lt_trans h4 h31) h11)
  have h2 := preserve_upper a (TreeR.lt_trans (TreeR.lt_trans h4 h31) h12)
  have h3 := preserve_lower b (TreeR.lt_trans (TreeR.lt_trans h4 h32) h21)
  have h4' := preserve_upper b (TreeR.lt_trans (TreeR.lt_trans h4 h32) h22)
  have h5' := preserve_upper b h5
  have h5'' := TreeR.add_lt_add_right (-l) h5'
  rw [add_assoc,add_neg_cancel,add_zero] at h5''
  exact ⟨h1,h2,h3,h4',h5''⟩

private theorem unit_coords (x y : F) (h : x*x+y*y=𝟙) : Tiny x 𝟙 ∧ Tiny y 𝟙 := by
  obtain ⟨a,b,c,d⟩ := CNNA.PaperFNativeSampling.unit_coord_bounds (x,y) h
  have b' := TreeR.neg_le_neg b
  have d' := TreeR.neg_le_neg d
  rw [neg_neg] at b' d'
  exact ⟨⟨b',a⟩,⟨d',c⟩⟩

private theorem cancel_pos_le {a b m : F} (hm : 𝟘 < m) (h : a*m≤b*m) : a≤b := by
  apply TreeR.le_of_not_lt
  intro hn
  have hh := TreeR.mul_lt_mul_of_pos_left hm hn
  rw [mul_comm m b,mul_comm m a] at hh
  exact TreeR.not_lt_of_le h hh

private theorem same_sign_sine {X Y x y δ e : F} (hn : X*X+Y*Y=𝟙) (hu : x*x+y*y=𝟙)
    (hY : 𝟘 < Y) (hy : 𝟘 ≤ y) (h : Tiny (x+ -X) δ) (hbound : δ+δ ≤ e*Y) (he : 𝟘 ≤ e) : Tiny (y+ -Y) e := by
  obtain ⟨hX,_⟩ := unit_coords X Y hn
  obtain ⟨hx,_⟩ := unit_coords x y hu
  have g := tiny_product h (hx.plus hX)
  rw [show δ*((𝟙:F)+𝟙)=δ+δ from by rw [left_distrib,mul_one]] at g
  have eq : (x+ -X)*(x+X) = -((y+ -Y)*(y+Y)) := by
    let A := PE.var o
    let B := PE.var (s o)
    let C := PE.var (s (s o))
    let D := PE.var (s (s (s o)))
    have t := polyCheck_sound (lookup [x,X,y,Y]) (show polyCheck
      ((A+ -B)*(A+B)+((C+ -D)*(C+D))) ((A*A+C*C)+ -(B*B+D*D))=true from by decide +kernel)
    change (x+ -X)*(x+X)+(y+ -Y)*(y+Y)=(x*x+y*y)+ -(X*X+Y*Y) at t
    rw [hu,hn,add_neg_cancel] at t
    exact eq_of_add_neg_eq_zero (by rw [neg_neg]; exact t)
  have g' := g.negate
  rw [eq,neg_neg] at g'
  have hsum : Y ≤ y+Y := by
    have t := TreeR.add_le_add_right Y hy
    rwa [zero_add] at t
  have hpos := TreeR.lt_of_lt_of_le hY hsum
  have hb := TreeR.mul_le_mul_of_nonneg_left he hsum
  have hb' := TreeR.le_trans hbound hb
  have gu := cancel_pos_le hpos (TreeR.le_trans g'.2 hb')
  have hlow := g'.negate.2
  rw [← neg_mul] at hlow
  have gl := cancel_pos_le hpos (TreeR.le_trans hlow hb')
  have gl' := flip gl
  rw [neg_neg] at gl'
  exact ⟨gl',gu⟩

theorem cosine_box (X Y e : F) (hn : X*X+Y*Y=𝟙) (hY : RApart Y 𝟘) (he : 𝟘 < e) :
    ∃ δ : F, 𝟘 < δ ∧ ∀ x y : F, x*x+y*y=𝟙 → Tiny (x+ -X) δ →
      ((𝟘 < Y → 𝟘 ≤ y) ∧ (Y<𝟘 → y≤𝟘)) → Tiny (x+ -X) e ∧ Tiny (y+ -Y) e := by
  rcases hY with hneg|hpos
  · have hY' := TreeR.add_lt_add_right (-Y) hneg
    rw [add_neg_cancel,zero_add] at hY'
    obtain ⟨δ,hδ,hδe,hδb⟩ := smaller he (TreeR.mul_pos c109_half_pos (TreeR.mul_pos he hY'))
    have h := TreeR.add_le_add (TreeR.le_of_lt hδb) (TreeR.le_of_lt hδb)
    rw [half_split] at h
    refine ⟨δ,hδ,?_⟩
    intro x y hu hx hy
    refine ⟨hx.widen (TreeR.le_of_lt hδe),?_⟩
    have hn' : X*X+(-Y)*(-Y)=𝟙 := by rwa [neg_mul_neg]
    have hu' : x*x+(-y)*(-y)=𝟙 := by rwa [neg_mul_neg]
    have z := same_sign_sine hn' hu' hY' (nneg (hy.2 hneg)) hx h (TreeR.le_of_lt he)
    have z' := z.negate
    rw [neg_add,neg_neg,neg_neg] at z'
    exact z'
  · obtain ⟨δ,hδ,hδe,hδb⟩ := smaller he (TreeR.mul_pos c109_half_pos (TreeR.mul_pos he hpos))
    have h := TreeR.add_le_add (TreeR.le_of_lt hδb) (TreeR.le_of_lt hδb)
    rw [half_split] at h
    exact ⟨δ,hδ,fun x y hu hx hy => ⟨hx.widen (TreeR.le_of_lt hδe),same_sign_sine hn hu hpos (hy.1 hpos) hx h (TreeR.le_of_lt he)⟩⟩

end CNNA.PaperEWaiting.EarlyBox
