import Phase3_0219.CL217Grid
import Phase3_0220.CL218CollectiveSpectrum

open CSR CRing TField TOField
namespace LocalStar.Rootless.CompoundTurn
open StrideGrid CollectiveSpectrum PolyId

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

section Coordinates
variable {K : Type} [Add K] [Neg K]

def twice (x : K) := x+x
def triple (x : K) := twice x+x
def quad (x : K) := twice (twice x)
def oct (x : K) := twice (quad x)
def hexade (x : K) := twice (oct x)
def seven (x : K) := quad x + triple x

def rowA (z : Col K) := z.r + triple z.x + -(seven z.b)
def rowB (z : Col K) := z.x + -(triple (seven (z.r+z.b)))
def step (z : Col K) : Col K :=
  let a := rowA z
  ⟨quad a, quad (rowB z), hexade (z.y + -z.b) + -(triple a),
    -(hexade (triple z.b + z.y)) + -(triple a)⟩

def checksum (z : Col K) := z.r + z.x + z.b

end Coordinates

section Ring
variable {K : Type} [CRing K]

theorem trace_scaled :
    (step (⟨𝟙,𝟘,𝟘,𝟘⟩ : Col K)).r + (step ⟨𝟘,𝟙,𝟘,𝟘⟩).x +
    (step ⟨𝟘,𝟘,𝟙,𝟘⟩).b + (step ⟨𝟘,𝟘,𝟘,𝟙⟩).y = -(triple 𝟙) := by
  let i := PE.one
  let o := PE.zero
  have hc : polyCheck ((step ⟨i,o,o,o⟩).r + (step ⟨o,i,o,o⟩).x +
      (step ⟨o,o,i,o⟩).b + (step ⟨o,o,o,i⟩).y) (-(triple i)) = true := by decide +kernel
  exact polyCheck_sound (ρ := fun _ => (𝟘 : K)) hc

theorem row_relation (z : Col K) :
    rowA z = checksum z + twice (z.x + -(quad z.b)) := by
  let j := PE.var TreeN.zero
  let k := PE.var TreeN.one
  let l := PE.var TreeN.two
  let w : Col PE := ⟨j,k,l,PE.zero⟩
  have hc : polyCheck (rowA w) (checksum w + twice (k + -(quad l))) = true := by decide +kernel
  exact polyCheck_sound (ρ := lookup [z.r,z.x,z.b]) hc

theorem middle_relation (a v : K) :
    hexade v + -(triple a) = -a + twice (oct v + -a) := by
  let A := PE.var TreeN.zero
  let V := PE.var TreeN.one
  have hc : polyCheck (hexade V + -(triple A)) (-A + twice (oct V + -A)) =
    true := by decide +kernel
  exact polyCheck_sound (ρ := lookup [a,v]) hc

end Ring

local notation "Q" => QStar

def OddEntry (r : Q) : Prop := ∃ k, Integral k ∧ r = 𝟙 + twice k

theorem odd_ne {r : Q} (h : OddEntry r) : r ≠ 𝟘 := by
  obtain ⟨k,hk,rfl⟩ := h
  intro e
  unfold twice at e
  rcases le_or_lt 𝟘 k with h | h
  · have g := add_le_add_left (𝟙 : Q) (add_le_add h h)
    rw [e,zero_add,add_zero] at g
    exact not_lt_of_le g zero_lt_one
  · have hh := neg_lt_neg h
    rw [neg_zero] at hh
    obtain ⟨d,hd,he⟩ := asNat (int_neg hk) hh
    have hu : (𝟙 : Q) ≤ -k := by
      rw [← he, ← natCast_one (K := Q)]
      exact natCast_le (TreeN.succ_le_of_lt hd)
    have g := add_le_add_right k hu
    rw [neg_add_cancel] at g
    rw [← add_assoc] at e
    have hi := add_lt_add_left (𝟙+k) h
    rw [e,add_zero] at hi
    exact not_lt_of_le g hi

theorem odd_inc {x y : Q} (hx : OddEntry x) (hy : Integral y) :
    OddEntry (x + twice y) := by
  obtain ⟨k,hk,rfl⟩ := hx
  refine ⟨k+y,int_add hk hy,?_⟩
  unfold twice
  rw [add_assoc,add_add_add_comm k k]

theorem odd_neg {x : Q} (hx : OddEntry x) : OddEntry (-x) := by
  obtain ⟨k,hk,rfl⟩ := hx
  refine ⟨-𝟙 + -k,int_add (int_neg int_one) (int_neg hk),?_⟩
  unfold twice
  rw [neg_add,neg_add,add_add_add_comm (-𝟙) (-k),← add_assoc 𝟙,← add_assoc 𝟙 (-𝟙) (-𝟙),add_neg_cancel,zero_add]

private theorem i2 {x : Q} (h : Integral x) : Integral (twice x) := int_add h h
private theorem i3 {x : Q} (h : Integral x) : Integral (triple x) := int_add (i2 h) h
private theorem i4 {x : Q} (h : Integral x) : Integral (quad x) := i2 (i2 h)
private theorem i7 {x : Q} (h : Integral x) : Integral (seven x) := int_add (i4 h) (i3 h)

def Good (z : Col Q) : Prop :=
  Integral z.r ∧ Integral z.x ∧ Integral z.b ∧ Integral z.y ∧ OddEntry (checksum z)

theorem propagate {z : Col Q} (h : Good z) : Good (step z) ∧ OddEntry (step z).b := by
  obtain ⟨hr,hx,hb,hy,hs⟩ := h
  have ha : Integral (rowA z) := int_add (int_add hr (i3 hx)) (int_neg (i7 hb))
  have hk : Integral (rowB z) := int_add hx (int_neg (i3 (i7 (int_add hr hb))))
  have hoa : OddEntry (rowA z) := by
    rw [row_relation]
    exact odd_inc hs (int_add hx (int_neg (i4 hb)))
  have hb' : OddEntry (step z).b := by
    change OddEntry (hexade (z.y + -z.b) + -(triple (rowA z)))
    rw [middle_relation]
    exact odd_inc (odd_neg hoa) (int_add (i2 (i4 (int_add hy (int_neg hb)))) (int_neg ha))
  refine ⟨⟨i4 ha,i4 hk,?_,?_,?_⟩,hb'⟩
  · exact int_add (i4 (i4 (int_add hy (int_neg hb)))) (int_neg (i3 ha))
  · exact int_add (int_neg (i4 (i4 (int_add (i3 hb) hy)))) (int_neg (i3 ha))
  · unfold checksum
    rw [add_comm,← add_assoc]
    exact odd_inc (odd_inc hb' (i2 ha)) (i2 hk)

def hidden : Col Q := ⟨𝟘,𝟙,𝟘,𝟘⟩

def orbit (n : TreeN) := UnaryPath.iterate step n hidden

theorem orbit_good (n : TreeN) : Good (orbit n) := by
  induction n with
  | nil =>
    refine ⟨int_zero,int_one,int_zero,int_zero,𝟘,int_zero,?_⟩
    change (𝟘 : Q) + 𝟙 + 𝟘 = 𝟙 + (𝟘+𝟘)
    rw [zero_add,zero_add]
  | cons c n ih =>
    cases c
    exact (propagate ih).1

theorem middle_nonzero (n : TreeN) : (orbit (TreeN.succ n)).b ≠ 𝟘 :=
  odd_ne (propagate (orbit_good n)).2

theorem no_period (n : TreeN) : orbit (TreeN.succ n) ≠ hidden := by
  intro h
  exact middle_nonzero n (congrArg Col.b h)

def scale {K : Type} [Mul K] (d : K) (z : Col K) : Col K :=
  ⟨d*z.r,d*z.x,d*z.b,d*z.y⟩

theorem step_scale {K : Type} [CRing K] (d : K) (z : Col K) :
    step (scale d z) = scale d (step z) := by
  have ht (x : K) : twice (d*x) = d*twice x := (left_distrib _ _ _).symm
  have hu (x : K) : triple (d*x) = d*triple x := by
    unfold triple
    rw [ht,← left_distrib]
  have hv (x : K) : quad (d*x) = d*quad x := by
    unfold quad
    rw [ht,ht]
  have hw (x : K) : seven (d*x) = d*seven x := by
    unfold seven
    rw [hu,hv,← left_distrib]
  have hh (x : K) : hexade (d*x) = d*hexade x := by
    unfold hexade oct
    rw [hv,ht,ht]
  have ha : rowA (scale d z) = d*rowA z := by
    change d*z.r + triple (d*z.x) + -(seven (d*z.b)) = d*(z.r+triple z.x + -(seven z.b))
    rw [hu,hw,← mul_neg,← left_distrib,← left_distrib]
  have hb : rowB (scale d z) = d*rowB z := by
    change d*z.x + -(triple (seven (d*z.r+d*z.b))) = d*(z.x + -(triple (seven (z.r+z.b))))
    rw [← left_distrib,hw,hu,← mul_neg,← left_distrib]
  unfold step
  rw [ha,hb]
  dsimp only [scale]
  rw [hv,hv,hu,← mul_neg,← left_distrib,hh,← mul_neg,← left_distrib,
      hu,← left_distrib,hh,← mul_neg,← left_distrib]

def run (d : Q) (n : TreeN) (z : Col Q) :=
  UnaryPath.iterate (fun w => scale d (step w)) n z

theorem run_scaled (d : Q) (hd : 𝟘 < d) (n : TreeN) :
    ∃ r : Q, 𝟘 < r ∧ run d n hidden = scale r (orbit n) := by
  induction n with
  | nil =>
    refine ⟨𝟙,zero_lt_one,?_⟩
    change hidden = scale 𝟙 hidden
    unfold scale
    rw [one_mul,one_mul,one_mul,one_mul]
  | cons c n ih =>
    cases c
    obtain ⟨r,hr,h⟩ := ih
    refine ⟨d*r,mul_pos hd hr,?_⟩
    change scale d (step (run d n hidden)) = scale (d*r) (step (orbit n))
    rw [h,step_scale]
    dsimp only [scale]
    rw [mul_assoc,mul_assoc,mul_assoc,mul_assoc]

def middle (z : Col Q) := (z.r,z.b)

theorem no_middle_rule (d : Q) (hd : 𝟘 < d) (n : TreeN) :
    ¬ ∃ L : Q × Q → Q × Q, ∀ z, middle (run d (TreeN.succ n) z) = L (middle z) := by
  let o : Col Q := ⟨𝟘,𝟘,𝟘,𝟘⟩
  have hz : ∀ i, run d i o = o := by
    intro i
    induction i with
    | nil => rfl
    | cons c i ih =>
      cases c
      change scale d (step (run d i o)) = o
      rw [ih]
      dsimp only [o,step,scale,rowA,rowB,seven,hexade,oct,quad,triple,twice]
      simp only [zero_add,neg_zero,mul_zero]
  rintro ⟨L,hL⟩
  have he := (hL hidden).trans (hL o).symm
  obtain ⟨r,hr,h⟩ := run_scaled d hd (TreeN.succ n)
  rw [h,hz] at he
  have hx : r * (orbit (TreeN.succ n)).b = 𝟘 := congrArg Prod.snd he
  rw [← mul_zero r] at hx
  exact middle_nonzero n (mul_left_cancel' (Ne.symm (ne_of_lt hr)) hx)

def divisor {K : Type} [CRing K] : K := quad (oct 𝟙)

private theorem double_pos {u : Q} (h : 𝟘 < u) : 𝟘 < twice u :=
  lt_trans h (lt_add_of_pos_right h)

theorem normalized_obstruction (n : TreeN) :
    ¬ ∃ L : Q × Q → Q × Q, ∀ z, middle (run (inv divisor) (TreeN.succ n) z) = L (middle z) :=
  no_middle_rule _ (inv_pos (double_pos (double_pos (double_pos
    (double_pos (double_pos zero_lt_one)))))) n

section Frame
variable {K : Type} [CRing K]

def frame (u v w : K) (z : Col K) : Col K := ⟨z.r,u*z.x,v*z.b,w*z.y⟩

private theorem fa (a s c u v : K) (z : Col K) (hc : c*v=𝟙)
    (ha : oct 𝟙*a = seven 𝟙) (hu : oct 𝟙*s*u = triple 𝟙) :
    oct 𝟙*(z.r + -(a*(z.r + c*(v*z.b))) + s*(u*z.x)) = rowA z := by
  rw [← mul_assoc c, hc, one_mul, left_distrib, left_distrib, mul_neg,
      ← mul_assoc _ a, ha, ← mul_assoc _ s, ← mul_assoc _ u, hu]
  let j := PE.var TreeN.zero
  let k := PE.var TreeN.one
  let l := PE.var TreeN.two
  let i := PE.one
  have hp : polyCheck (oct i*j + -(seven i*(j+l)) + triple i*k)
    (rowA ⟨j,k,l,PE.zero⟩) = true := by decide +kernel
  exact polyCheck_sound (ρ := lookup [z.r,z.x,z.b]) hp

private theorem fb (a s c u v : K) (z : Col K) (hc : c*v=𝟙)
    (ha : oct 𝟙*a = seven 𝟙) (hs : oct 𝟙*s = triple (seven u)) :
    oct 𝟙*(u*z.x + -(s*(z.r+c*(v*z.b))) + -(a*(u*z.x))) = u*rowB z := by
  rw [← mul_assoc c, hc, one_mul, left_distrib, left_distrib, mul_neg,
      ← mul_assoc _ s, hs, mul_neg, ← mul_assoc _ a, ha]
  let j := PE.var TreeN.zero
  let k := PE.var TreeN.one
  let l := PE.var TreeN.two
  let U := PE.var (TreeN.succ TreeN.two)
  let i := PE.one
  have hp : polyCheck (oct i*(U*k) + -(triple (seven U)*(j+l)) + -(seven i*(U*k)))
    (U*rowB ⟨j,k,l,PE.zero⟩) = true := by decide +kernel
  exact polyCheck_sound (ρ := lookup [z.r,z.x,z.b,u]) hp

private theorem fc (b t c v w l m j A : K) (hj : oct 𝟙*j=A)
    (hb : divisor*b*v=triple (hexade v)) (hc : divisor*b*c=triple v*oct 𝟙)
    (ht : divisor*t*w=hexade v) :
    divisor*(v*l + -(b*(v*l+c*j)) + t*(w*m)) = v*(hexade (m + -l) + -(triple A)) := by
  rw [left_distrib, left_distrib,mul_neg,← mul_assoc _ b,left_distrib _ (v*l),
    ← mul_assoc (divisor*b) v l, hb, ← mul_assoc _ c j,hc,mul_assoc _ _ j,hj,
    ← mul_assoc _ t, ← mul_assoc _ w m,ht]
  let V := PE.var TreeN.zero
  let L := PE.var TreeN.one
  let M := PE.var TreeN.two
  let X := PE.var (TreeN.succ TreeN.two)
  let d := quad (oct PE.one)
  have hp : polyCheck (d*(V*L) + -(triple (hexade V)*L + triple V*X) + hexade V*M)
    (V*(hexade (M + -L) + -(triple X))) = true := by decide +kernel
  exact polyCheck_sound (ρ := lookup [v,l,m,A]) hp

private theorem fd (b t c v w l m j A : K) (hj : oct 𝟙*j=A)
    (hb : divisor*b*w=triple (hexade w)) (hc : divisor*t*c=triple w*oct 𝟙)
    (ht : divisor*t*v=triple (hexade w)) :
    divisor*(w*m + -(t*(v*l+c*j)) + -(b*(w*m))) =
      w*(-(hexade (triple l + m)) + -(triple A)) := by
  rw [left_distrib, left_distrib,mul_neg,← mul_assoc _ t,left_distrib _ (v*l),
    ← mul_assoc _ v l, ht, ← mul_assoc _ c j,hc,mul_assoc _ _ j,hj,
    mul_neg,← mul_assoc _ b, ← mul_assoc (divisor*b) w m,hb]
  let W := PE.var TreeN.zero
  let L := PE.var TreeN.one
  let M := PE.var TreeN.two
  let X := PE.var (TreeN.succ TreeN.two)
  let d := quad (oct PE.one)
  have hp : polyCheck (d*(W*M) + -(triple (hexade W)*L + triple W*X) + -(triple (hexade W)*M))
    (W*(-(hexade (triple L + M)) + -(triple X))) = true := by decide +kernel
  exact polyCheck_sound (ρ := lookup [w,l,m,A]) hp

private theorem scale_oct (x : K) : divisor*x = quad (oct 𝟙*x) := by
  unfold divisor quad twice
  rw [right_distrib, right_distrib]

private theorem scale_quad (u x : K) : quad (u*x) = u*quad x := by
  unfold quad twice
  rw [left_distrib, left_distrib]

theorem intertwine (a s b t c u v w : K) (z : Col K)
    (hc : c*v=𝟙) (ha : oct 𝟙*a = seven 𝟙) (hu : oct 𝟙*s*u = triple 𝟙)
    (hs : oct 𝟙*s = triple (seven u))
    (hbv : divisor*b*v=triple (hexade v)) (hbc : divisor*b*c=triple v*oct 𝟙)
    (htw : divisor*t*w=hexade v)
    (hbw : divisor*b*w=triple (hexade w)) (htc : divisor*t*c=triple w*oct 𝟙)
    (htv : divisor*t*v=triple (hexade w)) :
    scale divisor (word a s b t c (frame u v w z)) = frame u v w (step z) := by
  have hj := fa a s c u v z hc ha hu
  have hk := fb a s c u v z hc ha hs
  have hl := fc b t c v w z.b z.y _ _ hj hbv hbc htw
  have hm := fd b t c v w z.b z.y _ _ hj hbw htc htv
  dsimp only [scale,word,first,second,frame,step]
  rw [hl,hm,scale_oct,scale_oct,hj,hk,scale_quad]

end Frame
end LocalStar.Rootless.CompoundTurn
