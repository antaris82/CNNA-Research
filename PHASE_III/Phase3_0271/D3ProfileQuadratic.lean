import Phase3_0271.D3RealPhaseCuts
import Phase3_0271.D3LevelBands

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperEPrototype.ReturnStep
open CNNA.PaperEWaiting.DoseProfile CNNA.PaperEWaiting.Transverse CNNA.PaperELag

namespace CNNA.PaperEWaiting.ProfileQuadratic

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
set_option maxRecDepth 2048
set_option maxHeartbeats 80000

def discriminant (a b d x : F) : F := (a*x+ -d)*(a*x+ -d)+ -(b*b*(𝟙+ -(x*x)))

theorem square_identity (a b d x y : F) (h : x*x+y*y=𝟙) :
    discriminant a b d x=(a*x+ -d)*(a*x+ -d)+ -((b*y)*(b*y)) := by
  have e : 𝟙+ -(x*x)=y*y := by rw [← h,add_right_comm,add_neg_cancel,zero_add]
  rw [discriminant,e,mul_mul_mul_comm]

private theorem sum_pos {x y : F} (hx : 𝟘<x) (hy : 𝟘≤y) : 𝟘<x+y := by
  have h:=TreeR.add_le_add_left x hy
  rw [add_zero] at h
  exact TreeR.lt_of_lt_of_le hx h

private theorem square_difference_pos (u v : F) (hu : 𝟘<u) (hv : 𝟘≤v) (h : v<u) :
    𝟘<u*u+ -(v*v) := by
  have hd:=CNNA.PaperELag.gap_pos h
  have hs:=sum_pos hu hv
  have hp:=TreeR.mul_pos hd hs
  let U:=PE.var o
  let V:=PE.var (s o)
  have eq := polyCheck_sound (lookup [u,v]) (show polyCheck ((U+ -V)*(U+V)) (U*U+ -(V*V))=true from by decide +kernel)
  change (u+ -v)*(u+v)=u*u+ -(v*v) at eq
  rwa [eq] at hp

private theorem square_difference_reflect (u v : F) (hu : 𝟘<u) (hv : 𝟘≤v) (h : 𝟘<u*u+ -(v*v)) : v<u := by
  let U:=PE.var o
  let V:=PE.var (s o)
  have eq := polyCheck_sound (lookup [u,v]) (show polyCheck ((U+ -V)*(U+V)) (U*U+ -(V*V))=true from by decide +kernel)
  change (u+ -v)*(u+v)=u*u+ -(v*v) at eq
  rw [← eq] at h
  have hd:𝟘<u+ -v := c109_pos_of_mul_pos (sum_pos hu hv) h
  have h':=TreeR.add_lt_add_right v hd
  rwa [zero_add,add_assoc,neg_add_cancel,add_zero] at h'

theorem upper_half_test (a b d x y : F) (h : x*x+y*y=𝟙) (hy : 𝟘≤b*y) :
    a*x+b*y<d ↔ a*x<d ∧ 𝟘<discriminant a b d x := by
  let u:=d+ -(a*x)
  let v:=b*y
  have eq : discriminant a b d x=u*u+ -(v*v) := by
    rw [square_identity a b d x y h]
    have he : a*x+ -d= -u := by unfold u; rw [neg_add,neg_neg,add_comm]
    rw [he,neg_mul_neg]
  have move : a*x+b*y<d ↔ v<u := by
    constructor
    · intro ht
      have z:=TreeR.add_lt_add_right (-(a*x)) ht
      rwa [add_right_comm,add_neg_cancel,zero_add] at z
    · intro ht
      have z:=TreeR.add_lt_add_right (a*x) ht
      rw [add_assoc,neg_add_cancel,add_zero,add_comm] at z
      exact z
  constructor
  · intro ht
    have hvu:=move.1 ht
    have hu:=TreeR.lt_of_le_of_lt hy hvu
    have ha:=TreeR.add_lt_add_right (a*x) hu
    rw [zero_add,add_assoc,neg_add_cancel,add_zero] at ha
    exact ⟨ha,eq ▸ square_difference_pos u v hu hy hvu⟩
  · rintro ⟨ha,hp⟩
    exact move.2 (square_difference_reflect u v (CNNA.PaperELag.gap_pos ha) hy (eq ▸ hp))

theorem lower_half_test (a b d x y : F) (h : x*x+y*y=𝟙) (hy : b*y≤𝟘) :
    d<a*x+b*y ↔ d<a*x ∧ 𝟘<discriminant a b d x := by
  have hy' : 𝟘≤(-b)*y := by rw [neg_mul]; exact nneg hy
  have hQ:=upper_half_test (-a) (-b) (-d) x y h hy'
  have eq : discriminant (-a) (-b) (-d) x=discriminant a b d x := by
    unfold discriminant
    have he : -(a*x)+d = -(a*x+ -d) := by rw [neg_add,neg_neg]
    rw [neg_mul,neg_neg,he,neg_mul_neg,neg_mul_neg]
  rw [eq,neg_mul,neg_mul,← neg_add] at hQ
  have rev {u v : F} : -u< -v ↔ v<u := by
    constructor <;> intro h
    · have z:=TreeR.add_lt_add_right v h
      rw [neg_add_cancel] at z
      have t:=TreeR.add_lt_add_right u z
      rwa [add_right_comm,neg_add_cancel,zero_add,zero_add] at t
    · have z:=TreeR.add_lt_add_right (-u) h
      rw [add_neg_cancel] at z
      have t:=TreeR.add_lt_add_right (-v) z
      rwa [add_right_comm,add_neg_cancel,zero_add,zero_add] at t
  rw [rev,rev] at hQ
  exact hQ

theorem scaled_roots (a b d x q B : F) (hq : q*q=a*a+b*b+ -(d*d)) (hB : B*B=b*b) :
    let P:=a*a+b*b
    let L:=a*d+ -(B*q)
    let U:=a*d+B*q
    P*discriminant a b d x=(P*x+ -L)*(P*x+ -U) := by
  let A:=PE.var o
  let T:=PE.var (s o)
  let D:=PE.var (s (s o))
  let X:=PE.var (s (s (s o)))
  let P:=A*A+T*T
  have e:=polyCheck_sound (lookup [a,b,d,x]) (show polyCheck
    (P*((A*X+ -D)*(A*X+ -D)+ -(T*T*(PE.one+ -(X*X)))))
    ((P*X+ -(A*D))*(P*X+ -(A*D))+ -(T*T*(P+ -(D*D))))=true from by decide +kernel)
  change (a*a+b*b)*discriminant a b d x =
    ((a*a+b*b)*x+ -(a*d))*((a*a+b*b)*x+ -(a*d))+ -(b*b*(a*a+b*b+ -(d*d))) at e
  let V:=PE.var (s o)
  let U:=PE.var o
  let W:=PE.var (s (s o))
  have h:=polyCheck_sound (lookup [(a*a+b*b)*x,a*d,B*q]) (show polyCheck
    ((U+ -(V+ -W))*(U+ -(V+W))) ((U+ -V)*(U+ -V)+ -(W*W))=true from by decide +kernel)
  change ((a*a+b*b)*x+ -(a*d+ -(B*q)))*((a*a+b*b)*x+ -(a*d+B*q)) =
    ((a*a+b*b)*x+ -(a*d))*((a*a+b*b)*x+ -(a*d))+ -((B*q)*(B*q)) at h
  rw [mul_mul_mul_comm,hB,hq] at h
  exact e.trans h.symm

private theorem root_order {a d B q : F} (hB : 𝟘≤B) (hq : 𝟘≤q) :
    a*d+ -(B*q)≤a*d+B*q := by
  have h:=r84C_mul_nonneg hB hq
  have v:=TreeR.neg_le_neg h
  rw [neg_zero] at v
  exact TreeR.add_le_add_left _ (TreeR.le_trans v h)

private theorem neg_right {x y : F} (h : x<y) : 𝟘<y+ -x := CNNA.PaperELag.gap_pos h

theorem outside_iff (P x L U : F) (hu : L≤U) :
    𝟘<(P*x+ -L)*(P*x+ -U) ↔ P*x<L ∨ U<P*x := by
  constructor
  · intro h
    rcases apart_of_apart_mul_left (Or.inr h) with hl|hl
    · have z:=TreeR.add_lt_add_right L hl
      rw [add_assoc,neg_add_cancel,add_zero,zero_add] at z
      exact Or.inl z
    · have hr:=c109_pos_of_mul_pos hl (by rw [mul_comm]; exact h)
      have z:=TreeR.add_lt_add_right U hr
      rw [add_assoc,neg_add_cancel,add_zero,zero_add] at z
      exact Or.inr z
  · rintro (h|h)
    · have u:=neg_right h
      have v:=neg_right (TreeR.lt_of_lt_of_le h hu)
      have w:=TreeR.mul_pos u v
      rw [← neg_mul_neg (P*x+ -L) (P*x+ -U),neg_add,neg_add,neg_neg,neg_neg,add_comm (-(P*x)) L,add_comm (-(P*x)) U]
      exact w
    · exact TreeR.mul_pos (neg_right (TreeR.lt_of_le_of_lt hu h)) (neg_right h)

theorem positive_quadratic_outside (a b d x q B : F) (hP : 𝟘<a*a+b*b)
    (hq : q*q=a*a+b*b+ -(d*d)) (hB : B*B=b*b) (hqp : 𝟘≤q) (hBp : 𝟘≤B) :
    let P:=a*a+b*b
    𝟘<discriminant a b d x ↔ P*x<a*d+ -(B*q) ∨ a*d+B*q<P*x := by
  dsimp only
  have he:=scaled_roots a b d x q B hq hB
  dsimp only at he
  constructor
  · intro h
    have z:=TreeR.mul_pos hP h
    rw [he] at z
    exact (outside_iff _ _ _ _ (root_order hBp hqp)).1 z
  · intro h
    have z := (outside_iff _ _ _ _ (root_order hBp hqp)).2 h
    rw [← he,mul_comm] at z
    exact c109_pos_of_mul_pos hP z

theorem inside_iff (P x L U : F) (hu : L≤U) :
    (P*x+ -L)*(P*x+ -U)<𝟘 ↔ L<P*x ∧ P*x<U := by
  constructor
  · intro h
    rcases apart_of_apart_mul_left (Or.inl h) with hl|hl
    · have z:=TreeR.add_lt_add_right L hl
      rw [add_assoc,neg_add_cancel,add_zero,zero_add] at z
      have v : P*x+ -U≤𝟘 := by
        have t:=TreeR.add_le_add_left (P*x) (TreeR.neg_le_neg hu)
        exact TreeR.le_trans t (TreeR.le_of_lt hl)
      have h1:=r84C_mul_nonneg (nneg (TreeR.le_of_lt hl)) (nneg v)
      rw [neg_mul_neg] at h1
      exact False.elim (TreeR.not_lt_of_le h1 h)
    · have hv: P*x+ -U<𝟘 := by
        have t:=TreeR.add_lt_add_right ( -((P*x+ -L)*(P*x+ -U))) h
        rw [add_neg_cancel] at t
        have hp : 𝟘<(P*x+ -L)* -(P*x+ -U) := by rw [mul_neg]; rwa [zero_add] at t
        have hu':𝟘< -(P*x+ -U) := c109_pos_of_mul_pos hl (by rw [mul_comm]; exact hp)
        have w:=TreeR.add_lt_add_right (P*x+ -U) hu'
        rwa [zero_add,neg_add_cancel] at w
      have z:=TreeR.add_lt_add_right L hl
      have w:=TreeR.add_lt_add_right U hv
      rw [zero_add,add_assoc,neg_add_cancel,add_zero] at z
      rw [add_assoc,neg_add_cancel,add_zero,zero_add] at w
      exact ⟨z,w⟩
  · rintro ⟨h1,h2⟩
    have hpos:=TreeR.mul_pos (neg_right h1) (neg_right h2)
    have z : U+ -(P*x)= -(P*x+ -U) := by rw [neg_add,neg_neg,add_comm]
    rw [z,mul_neg] at hpos
    have w:=TreeR.add_lt_add_right ((P*x+ -L)*(P*x+ -U)) hpos
    rwa [zero_add,neg_add_cancel] at w

theorem negative_quadratic_inside (a b d x q B : F) (hP : 𝟘<a*a+b*b)
    (hq : q*q=a*a+b*b+ -(d*d)) (hB : B*B=b*b) (hqp : 𝟘≤q) (hBp : 𝟘≤B) :
    let P:=a*a+b*b
    discriminant a b d x<𝟘 ↔ a*d+ -(B*q)<P*x ∧ P*x<a*d+B*q := by
  dsimp only
  have he:=scaled_roots a b d x q B hq hB
  dsimp only at he
  constructor
  · intro h
    have z:=TreeR.mul_lt_mul_of_pos_left hP h
    rw [he,mul_zero] at z
    exact (inside_iff _ _ _ _ (root_order hBp hqp)).1 z
  · intro h
    have z := (inside_iff _ _ _ _ (root_order hBp hqp)).2 h
    rw [← he] at z
    have t:=TreeR.add_lt_add_right (-((a*a+b*b)*discriminant a b d x)) z
    rw [add_neg_cancel,zero_add,← mul_neg,mul_comm] at t
    have u := c109_pos_of_mul_pos hP t
    have w:=TreeR.add_lt_add_right (discriminant a b d x) u
    rwa [zero_add,neg_add_cancel] at w

private theorem inside_square (u v : F) (hv : 𝟘≤v) :
    u*u+ -(v*v)<𝟘 ↔ -v<u ∧ u<v := by
  let U:=PE.var o
  let V:=PE.var (s o)
  have eq:=polyCheck_sound (lookup [u,v]) (show polyCheck ((V+ -U)*(V+U)) (-(U*U+ -(V*V)))=true from by decide +kernel)
  change (v+ -u)*(v+u)= -(u*u+ -(v*v)) at eq
  constructor
  · intro h
    have hp : 𝟘<(v+ -u)*(v+u) := by
      rw [eq]
      have z:=TreeR.add_lt_add_right (-(u*u+ -(v*v))) h
      rwa [add_neg_cancel,zero_add] at z
    rcases apart_of_apart_mul_left (Or.inr hp) with hn|hn
    · have h' := TreeR.add_lt_add_right u hn
      rw [add_assoc,neg_add_cancel,add_zero,zero_add] at h'
      have hp' := sum_pos (TreeR.lt_of_le_of_lt hv h') hv
      rw [add_comm] at hp'
      have z:=c109_pos_of_mul_pos hp' hp
      exact False.elim (TreeR.not_lt_of_le (TreeR.le_of_lt hn) z)
    · have hz:=c109_pos_of_mul_pos hn (by rw [mul_comm]; exact hp)
      have h1:=TreeR.add_lt_add_right (-v) hz
      rw [zero_add,add_right_comm,add_neg_cancel,zero_add] at h1
      have h2:=TreeR.add_lt_add_right u hn
      rw [zero_add,add_assoc,neg_add_cancel,add_zero] at h2
      exact ⟨h1,h2⟩
  · rintro ⟨h1,h2⟩
    have h3:=TreeR.add_lt_add_right v h1
    rw [neg_add_cancel,add_comm] at h3
    have h4:=TreeR.mul_pos (neg_right h2) h3
    rw [eq] at h4
    have z:=TreeR.add_lt_add_right (u*u+ -(v*v)) h4
    rwa [zero_add,neg_add_cancel] at z

theorem upper_half_above (a b d x y : F) (h : x*x+y*y=𝟙) (hy : 𝟘≤b*y) :
    d<a*x+b*y ↔ d<a*x ∨ discriminant a b d x<𝟘 := by
  let u:=d+ -(a*x)
  let v:=b*y
  have eq : discriminant a b d x=u*u+ -(v*v) := by
    rw [square_identity a b d x y h]
    have he : a*x+ -d= -u := by unfold u; rw [neg_add,neg_neg,add_comm]
    rw [he,neg_mul_neg]
  have move : d<a*x+b*y ↔ u<v := by
    constructor
    · intro ht
      have z:=TreeR.add_lt_add_right (-(a*x)) ht
      rwa [add_right_comm,add_neg_cancel,zero_add] at z
    · intro ht
      have z:=TreeR.add_lt_add_right (a*x) ht
      rw [add_assoc,neg_add_cancel,add_zero,add_comm] at z
      exact z
  constructor
  · intro ht
    have uv:=move.1 ht
    rcases TreeR.lt_cotrans 𝟘 uv with hn|hp
    · left
      have z:=TreeR.add_lt_add_right (a*x) hn
      rwa [add_assoc,neg_add_cancel,add_zero,zero_add] at z
    · rcases TreeR.lt_cotrans u (show -v<(𝟘:F) from by
        have z:=TreeR.add_lt_add_right (-v) hp
        rwa [zero_add,add_neg_cancel] at z) with hl|hl
      · right
        rw [eq]
        exact (inside_square u v hy).2 ⟨hl,uv⟩
      · left
        have z:=TreeR.add_lt_add_right (a*x) hl
        rwa [add_assoc,neg_add_cancel,add_zero,zero_add] at z
  · rintro (ht|ht)
    · have h1:=TreeR.add_le_add_left (a*x) hy
      rw [add_zero] at h1
      exact TreeR.lt_of_lt_of_le ht h1
    · rw [eq] at ht
      exact move.2 ((inside_square u v hy).1 ht).2

theorem lower_half_below (a b d x y : F) (h : x*x+y*y=𝟙) (hy : b*y≤𝟘) :
    a*x+b*y<d ↔ a*x<d ∨ discriminant a b d x<𝟘 := by
  have hy' : 𝟘≤(-b)*y := by rw [neg_mul]; exact nneg hy
  have hQ:=upper_half_above (-a) (-b) (-d) x y h hy'
  have eq : discriminant (-a) (-b) (-d) x=discriminant a b d x := by
    unfold discriminant
    have he : -(a*x)+d = -(a*x+ -d) := by rw [neg_add,neg_neg]
    rw [neg_mul,neg_neg,he,neg_mul_neg,neg_mul_neg]
  rw [eq,neg_mul,neg_mul,← neg_add] at hQ
  have rev {u v : F} : -u< -v ↔ v<u := by
    constructor <;> intro h
    · have z:=TreeR.add_lt_add_right v h
      rw [neg_add_cancel] at z
      have t:=TreeR.add_lt_add_right u z
      rwa [add_right_comm,neg_add_cancel,zero_add,zero_add] at t
    · have z:=TreeR.add_lt_add_right (-u) h
      rw [add_neg_cancel] at z
      have t:=TreeR.add_lt_add_right (-v) z
      rwa [add_right_comm,add_neg_cancel,zero_add,zero_add] at t
  rw [rev,rev] at hQ
  exact hQ

theorem profile_cuts (a b d x y q B : F) (hxy : x*x+y*y=𝟙)
    (hP : 𝟘<a*a+b*b) (hq : q*q=a*a+b*b+ -(d*d)) (hB : B*B=b*b)
    (hqp : 𝟘≤q) (hBp : 𝟘≤B) :
    let P:=a*a+b*b
    let L:=a*d+ -(B*q)
    let U:=a*d+B*q
    (𝟘≤b*y →
      (a*x+b*y<d ↔ a*x<d ∧ (P*x<L ∨ U<P*x)) ∧
      (d<a*x+b*y ↔ d<a*x ∨ (L<P*x ∧ P*x<U))) ∧
    (b*y≤𝟘 →
      (d<a*x+b*y ↔ d<a*x ∧ (P*x<L ∨ U<P*x)) ∧
      (a*x+b*y<d ↔ a*x<d ∨ (L<P*x ∧ P*x<U))) := by
  dsimp only
  have ho:=positive_quadratic_outside a b d x q B hP hq hB hqp hBp
  have hi:=negative_quadratic_inside a b d x q B hP hq hB hqp hBp
  dsimp only at ho hi
  constructor
  · intro h
    exact ⟨(upper_half_test a b d x y hxy h).trans (and_congr_right (fun _ => ho)),
      (upper_half_above a b d x y hxy h).trans (or_congr Iff.rfl hi)⟩
  · intro h
    exact ⟨(lower_half_test a b d x y hxy h).trans (and_congr_right (fun _ => ho)),
      (lower_half_below a b d x y hxy h).trans (or_congr Iff.rfl hi)⟩

end CNNA.PaperEWaiting.ProfileQuadratic
