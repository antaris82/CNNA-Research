import Phase3_0030.HostControls
import LocalStar.ZornCoord

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground PolyId Zorn

local notation "ev" => p3gTwice
local notation "od" => (fun n => TreeN.succ (p3gTwice n))
def p3adShiftMask (m : TreeN → Bool) (i : TreeN) : Bool :=
  match p3gPairAddress i with
  | (n,true) => m n
  | ([],false) => false
  | (_::n,false) => m n

theorem p3ad_mask_zero (m : TreeN → Bool) : p3adShiftMask m TreeN.zero = false := rfl

theorem p3ad_mask_even (m : TreeN → Bool) (n : TreeN) : p3adShiftMask m (ev (TreeN.succ n)) = m n := by
  unfold p3adShiftMask
  rw [p3g_address_even] <;> rfl

theorem p3ad_mask_odd (m : TreeN → Bool) (n : TreeN) : p3adShiftMask m (od n) = m n := by
  unfold p3adShiftMask
  rw [p3g_address_odd] <;> rfl

private theorem p3ad_quarter_circle : mkR (constSeq (𝟘 : QStar))*mkR (constSeq 𝟘)+mkR (constSeq 𝟙)*mkR (constSeq 𝟙) = 𝟙 := by
  change (𝟘 : TreeR QStar)*𝟘+𝟙*𝟙 = 𝟙
  rw [zero_mul,one_mul,zero_add]

private theorem p3ad_add_even_cert : polyCheck (PE.var i0*(PE.var i2+PE.var i4)+PE.var i1*(PE.var i3+PE.var i5)) ((PE.var i0*PE.var i2+PE.var i1*PE.var i3)+(PE.var i0*PE.var i4+PE.var i1*PE.var i5)) = true := by decide +kernel

private theorem p3ad_add_even (a d x y u v : TreeR QStar) : a*(x+u)+d*(y+v) = (a*x+d*y)+(a*u+d*v) :=
  polyCheck_sound (ρ := lookup [a,d,x,y,u,v]) p3ad_add_even_cert

private theorem p3ad_add_odd_cert : polyCheck (PE.var i0*(PE.var i2+PE.var i4)+ -(PE.var i1*(PE.var i3+PE.var i5))) ((PE.var i0*PE.var i2+ -(PE.var i1*PE.var i3))+(PE.var i0*PE.var i4+ -(PE.var i1*PE.var i5))) = true := by decide +kernel

private theorem p3ad_add_odd (a d x y u v : TreeR QStar) : a*(x+u)+ -(d*(y+v)) = (a*x+ -(d*y))+(a*u+ -(d*v)) :=
  polyCheck_sound (ρ := lookup [a,d,x,y,u,v]) p3ad_add_odd_cert

private theorem p3ad_scale_even_cert : polyCheck (PE.var i0*(PE.var i2*PE.var i3)+PE.var i1*(PE.var i2*PE.var i4)) (PE.var i2*(PE.var i0*PE.var i3+PE.var i1*PE.var i4)) = true := by decide +kernel

private theorem p3ad_scale_even (a d r x y : TreeR QStar) : a*(r*x)+d*(r*y) = r*(a*x+d*y) :=
  polyCheck_sound (ρ := lookup [a,d,r,x,y]) p3ad_scale_even_cert

private theorem p3ad_scale_odd_cert : polyCheck (PE.var i0*(PE.var i2*PE.var i3)+ -(PE.var i1*(PE.var i2*PE.var i4))) (PE.var i2*(PE.var i0*PE.var i3+ -(PE.var i1*PE.var i4))) = true := by decide +kernel

private theorem p3ad_scale_odd (a d r x y : TreeR QStar) : a*(r*x)+ -(d*(r*y)) = r*(a*x+ -(d*y)) :=
  polyCheck_sound (ρ := lookup [a,d,r,x,y]) p3ad_scale_odd_cert

private theorem p3ad_comp_even_cert : polyCheck (PE.var i0*(PE.var i2*PE.var i4+PE.var i3*PE.var i5)+PE.var i1*(PE.var i2*PE.var i5+ -(PE.var i3*PE.var i4))) ((PE.var i0*PE.var i2+ -(PE.var i1*PE.var i3))*PE.var i4+(PE.var i0*PE.var i3+PE.var i1*PE.var i2)*PE.var i5) = true := by decide +kernel

private theorem p3ad_comp_even (a d f g x y : TreeR QStar) : a*(f*x+g*y)+d*(f*y+ -(g*x)) = (a*f+ -(d*g))*x+(a*g+d*f)*y :=
  polyCheck_sound (ρ := lookup [a,d,f,g,x,y]) p3ad_comp_even_cert

private theorem p3ad_comp_odd_cert : polyCheck (PE.var i0*(PE.var i2*PE.var i4+ -(PE.var i3*PE.var i5))+ -(PE.var i1*(PE.var i2*PE.var i5+PE.var i3*PE.var i4))) ((PE.var i0*PE.var i2+ -(PE.var i1*PE.var i3))*PE.var i4+ -((PE.var i0*PE.var i3+PE.var i1*PE.var i2)*PE.var i5)) = true := by decide +kernel

private theorem p3ad_comp_odd (a d f g x y : TreeR QStar) : a*(f*x+ -(g*y))+ -(d*(f*y+g*x)) = (a*f+ -(d*g))*x+ -((a*g+d*f)*y) :=
  polyCheck_sound (ρ := lookup [a,d,f,g,x,y]) p3ad_comp_odd_cert

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "R" => p3hPairRealize o b x ρ
local notation "E" => p3hPairE o b x ρ
local notation "c" => p3iPairCoefficient o b x ρ
local notation "A₊" => p3hPairAdd o b x ρ
local notation "A₋" => p3hPairNeg o b x ρ
local notation "Aₛ" => p3hPairScale o b x ρ
local notation "M" => p3iPairMask o b x ρ
local notation "G₀" => p3acNamedRotation o b x ρ

def p3adQuarter (m : TreeN → Bool) : V → V := G₀ m (constSeq 𝟘) (constSeq 𝟙) p3ad_quarter_circle

def p3adRealRotation (m : TreeN → Bool) (a d : TreeR QStar) (A : V) : V :=
  A₊ (M (fun i => !(p3adShiftMask m i)) A)
    (A₊ (Aₛ a (M (p3adShiftMask m) A)) (Aₛ d (p3adQuarter o b x ρ m (M (p3adShiftMask m) A))))

local notation "G" => p3adRealRotation o b x ρ

theorem p3ad_rotation_zero (m : TreeN → Bool) (a d : TreeR QStar) (A : V) : c (G m a d A) TreeN.zero = c A TreeN.zero := by
  unfold p3adRealRotation p3adQuarter
  simp only [p3i_coeff_add,p3i_coeff_scale,p3ac_rotation_zero,p3i_pair_mask_coeff,p3ad_mask_zero]
  change c A TreeN.zero+(a*𝟘+d*𝟘) = _
  rw [mul_zero,mul_zero,add_zero,add_zero]

theorem p3ad_rotation_even (m : TreeN → Bool) (a d : TreeR QStar) (A : V) (n : TreeN) :
    c (G m a d A) (ev (TreeN.succ n)) = if m n then a*c A (ev (TreeN.succ n))+d*c A (od n) else c A (ev (TreeN.succ n)) := by
  unfold p3adRealRotation p3adQuarter
  simp only [p3i_coeff_add,p3i_coeff_scale,p3ac_rotation_even,p3i_pair_mask_coeff,p3ad_mask_even,p3ad_mask_odd]
  change (if !(m n) then c A (ev (TreeN.succ n)) else 𝟘) + (a*(if m n then c A (ev (TreeN.succ n)) else 𝟘)+d*(if m n then 𝟘*(if m n then c A (ev (TreeN.succ n)) else 𝟘)+𝟙*(if m n then c A (od n) else 𝟘) else (if m n then c A (ev (TreeN.succ n)) else 𝟘))) = _
  cases m n
  · change c A (ev (TreeN.succ n))+(a*𝟘+d*𝟘) = _
    rw [mul_zero,mul_zero,add_zero,add_zero]; rfl
  · change 𝟘+(a*c A (ev (TreeN.succ n))+d*(𝟘*c A (ev (TreeN.succ n))+𝟙*c A (od n))) = _
    rw [zero_mul,one_mul,zero_add,zero_add]; rfl

theorem p3ad_rotation_odd (m : TreeN → Bool) (a d : TreeR QStar) (A : V) (n : TreeN) :
    c (G m a d A) (od n) = if m n then a*c A (od n)+ -(d*c A (ev (TreeN.succ n))) else c A (od n) := by
  unfold p3adRealRotation p3adQuarter
  simp only [p3i_coeff_add,p3i_coeff_scale,p3ac_rotation_odd,p3i_pair_mask_coeff,p3ad_mask_even,p3ad_mask_odd]
  change (if !(m n) then c A (od n) else 𝟘) + (a*(if m n then c A (od n) else 𝟘)+d*(if m n then 𝟘*(if m n then c A (od n) else 𝟘)+ -(𝟙*(if m n then c A (ev (TreeN.succ n)) else 𝟘)) else (if m n then c A (od n) else 𝟘))) = _
  cases m n
  · change c A (od n)+(a*𝟘+d*𝟘) = _
    rw [mul_zero,mul_zero,add_zero,add_zero]; rfl
  · change 𝟘+(a*c A (od n)+d*(𝟘*c A (od n)+ -(𝟙*c A (ev (TreeN.succ n))))) = _
    rw [zero_mul,one_mul,zero_add,zero_add,mul_neg]; rfl

theorem p3ad_rotation_named (m : TreeN → Bool) (a d : CSeq QStar) (h : mkR a*mkR a+mkR d*mkR d = 𝟙) (A : V) : G m (mkR a) (mkR d) A = G₀ m a d h A := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro i
  change c (G m (mkR a) (mkR d) A) i = c (G₀ m a d h A) i
  rcases p3i_index_cases i with ⟨n,rfl⟩ | ⟨n,rfl⟩
  · cases n with
    | nil =>
      exact (p3ad_rotation_zero o b x ρ m _ _ A).trans (p3ac_rotation_zero o b x ρ m a d h A).symm
    | cons u n =>
      cases u
      change c (G m (mkR a) (mkR d) A) (ev (TreeN.succ n)) = c (G₀ m a d h A) (ev (TreeN.succ n))
      rw [p3ad_rotation_even,p3ac_rotation_even]
  · rw [p3ad_rotation_odd,p3ac_rotation_odd]

theorem p3ad_rotation_energy (m : TreeN → Bool) (a d : TreeR QStar) (h : a*a+d*d = 𝟙) (A : V) : E (G m a d A) (G m a d A) = E A A := by
  obtain ⟨a',ha⟩ := TreeR.exists_rep a
  obtain ⟨d',hd⟩ := TreeR.exists_rep d
  rw [← ha,← hd] at h ⊢
  rw [p3ad_rotation_named o b x ρ m a' d' h A,p3ac_named_rotation_energy]

theorem p3ad_rotation_add (m : TreeN → Bool) (a d : TreeR QStar) (A B : V) : G m a d (A₊ A B) = A₊ (G m a d A) (G m a d B) := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro i
  change c (G m a d (A₊ A B)) i = c (A₊ (G m a d A) (G m a d B)) i
  rcases p3i_index_cases i with ⟨n,rfl⟩ | ⟨n,rfl⟩
  · cases n with
    | nil =>
      change c (G m a d (A₊ A B)) TreeN.zero = c (A₊ (G m a d A) (G m a d B)) TreeN.zero
      simp only [p3ad_rotation_zero,p3i_coeff_add]
    | cons u n =>
      cases u
      change c (G m a d (A₊ A B)) (ev (TreeN.succ n)) = c (A₊ (G m a d A) (G m a d B)) (ev (TreeN.succ n))
      simp only [p3ad_rotation_even,p3i_coeff_add]
      cases m n
      · rfl
      · exact p3ad_add_even a d _ _ _ _
  · simp only [p3ad_rotation_odd,p3i_coeff_add]
    cases m n
    · rfl
    · exact p3ad_add_odd a d _ _ _ _

theorem p3ad_rotation_scale (m : TreeN → Bool) (a d : TreeR QStar) (r : TreeR QStar) (A : V) : G m a d (Aₛ r A) = Aₛ r (G m a d A) := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro i
  change c (G m a d (Aₛ r A)) i = c (Aₛ r (G m a d A)) i
  rcases p3i_index_cases i with ⟨n,rfl⟩ | ⟨n,rfl⟩
  · cases n with
    | nil =>
      change c (G m a d (Aₛ r A)) TreeN.zero = c (Aₛ r (G m a d A)) TreeN.zero
      simp only [p3ad_rotation_zero,p3i_coeff_scale]
    | cons u n =>
      cases u
      change c (G m a d (Aₛ r A)) (ev (TreeN.succ n)) = c (Aₛ r (G m a d A)) (ev (TreeN.succ n))
      simp only [p3ad_rotation_even,p3i_coeff_scale]
      cases m n
      · rfl
      · exact p3ad_scale_even a d r _ _
  · simp only [p3ad_rotation_odd,p3i_coeff_scale]
    cases m n
    · rfl
    · exact p3ad_scale_odd a d r _ _

theorem p3ad_rotation_comp (m : TreeN → Bool) (a d f g : TreeR QStar) (A : V) :
    G m a d (G m f g A) = G m (a*f+ -(d*g)) (a*g+d*f) A := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro i
  change c (G m a d (G m f g A)) i = c (G m (a*f+ -(d*g)) (a*g+d*f) A) i
  rcases p3i_index_cases i with ⟨n,rfl⟩ | ⟨n,rfl⟩
  · cases n with
    | nil =>
      change c (G m a d (G m f g A)) TreeN.zero = c (G m (a*f+ -(d*g)) (a*g+d*f) A) TreeN.zero
      simp only [p3ad_rotation_zero]
    | cons u n =>
      cases u
      change c (G m a d (G m f g A)) (ev (TreeN.succ n)) = c (G m (a*f+ -(d*g)) (a*g+d*f) A) (ev (TreeN.succ n))
      simp only [p3ad_rotation_even,p3ad_rotation_odd]
      cases m n
      · rfl
      · exact p3ad_comp_even a d f g _ _
  · simp only [p3ad_rotation_odd,p3ad_rotation_even]
    cases m n
    · rfl
    · exact p3ad_comp_odd a d f g _ _

theorem p3ad_rotation_id (m : TreeN → Bool) (A : V) : G m 𝟙 𝟘 A = A := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro i
  change c (G m 𝟙 𝟘 A) i = c A i
  rcases p3i_index_cases i with ⟨n,rfl⟩ | ⟨n,rfl⟩
  · cases n with
    | nil =>
      exact p3ad_rotation_zero o b x ρ m _ _ A
    | cons u n =>
      cases u
      change c (G m 𝟙 𝟘 A) (ev (TreeN.succ n)) = c A (ev (TreeN.succ n))
      rw [p3ad_rotation_even]
      cases m n
      · rfl
      · simp only [one_mul,zero_mul,add_zero,↓reduceIte]
  · rw [p3ad_rotation_odd]
    cases m n
    · rfl
    · simp only [one_mul,zero_mul,neg_zero,add_zero,↓reduceIte]

theorem p3ad_rotation_inverse (m : TreeN → Bool) (a d : TreeR QStar) (h : a*a+d*d = 𝟙) (A : V) : G m a (-d) (G m a d A) = A := by
  rw [p3ad_rotation_comp]
  have he : a*a+ -((-d)*d) = 𝟙 := by rw [neg_mul,neg_neg,h]
  have hf : a*d+(-d)*a = 𝟘 := by rw [neg_mul,mul_comm d a,add_neg_cancel]
  rw [he,hf,p3ad_rotation_id]

theorem p3ad_circle_neg (a d : TreeR QStar) (h : a*a+d*d = 𝟙) : a*a+(-d)*(-d) = 𝟙 := by
  rw [neg_mul_neg,h]

private theorem p3ad_energy_expand (A B : V) : E (A₊ A B) (A₊ A B) = (E A A + omegaRealTwo*E A B) + E B B := by
  unfold p3hPairE
  rw [p3h_pair_realize_add,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_comm o (R B) (R A),omegaRealTwo_mul_eq_add]
  simp only [add_assoc]

theorem p3ad_rotation_pair (m : TreeN → Bool) (a d : TreeR QStar) (h : a*a+d*d = 𝟙) (A B : V) : E (G m a d A) (G m a d B) = E A B := by
  have he := p3ad_rotation_energy o b x ρ m a d h (A₊ A B)
  rw [p3ad_rotation_add,p3ad_energy_expand,p3ad_energy_expand,p3ad_rotation_energy o b x ρ m a d h,p3ad_rotation_energy o b x ρ m a d h] at he
  have he' : omegaRealTwo*E (G m a d A) (G m a d B) = omegaRealTwo*E A B := CRing.add_left_cancel (CRing.add_right_cancel he)
  have hf := congrArg (fun z : TreeR QStar => TreeR.ofQ (eps (K := QStar) TreeN.one)*z) he'
  try dsimp only at hf
  simp only [← mul_assoc,r165Half_two,one_mul] at hf
  exact hf

theorem p3ad_rotation_adjoint (m : TreeN → Bool) (a d : TreeR QStar) (h : a*a+d*d = 𝟙) (A B : V) : E (G m a d A) B = E A (G m a (-d) B) := by
  have he := p3ad_rotation_pair o b x ρ m a (-d) (p3ad_circle_neg a d h) (G m a d A) B
  rw [p3ad_rotation_inverse o b x ρ m a d h] at he
  exact he.symm

theorem p3ad_rotation_neg (m : TreeN → Bool) (a d : TreeR QStar) (A : V) : G m a d (A₋ A) = A₋ (G m a d A) := by
  have hn (B : V) : A₋ B = Aₛ (-𝟙) B := by
    apply p3h_pair_coefficient_ext o b x ρ
    intro i
    change c (A₋ B) i = c (Aₛ (-𝟙) B) i
    rw [p3i_coeff_neg,p3i_coeff_scale,neg_mul,one_mul]
  rw [hn A,p3ad_rotation_scale,← hn]

theorem p3ad_rotation_inverse_right (m : TreeN → Bool) (a d : TreeR QStar) (h : a*a+d*d = 𝟙) (A : V) : G m a d (G m a (-d) A) = A := by
  have he := p3ad_rotation_inverse o b x ρ m a (-d) (p3ad_circle_neg a d h) A
  rw [neg_neg] at he
  exact he

theorem p3ad_rotation_distance (m : TreeN → Bool) (a d : TreeR QStar) (h : a*a+d*d = 𝟙) (A B : V) :
    r73HaarSqDist o (R (G m a d A)) (R (G m a d B)) = r73HaarSqDist o (R A) (R B) := by
  unfold r73HaarSqDist omegaHaarCompletion_difference
  rw [← p3h_pair_realize_neg,← p3h_pair_realize_add,← p3ad_rotation_neg,← p3ad_rotation_add,
    ← p3h_pair_realize_neg,← p3h_pair_realize_add,← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self]
  exact p3ad_rotation_energy o b x ρ m a d h _

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3adShiftMask
#print axioms LocalStar.Rootless.p3ad_mask_zero
#print axioms LocalStar.Rootless.p3ad_mask_even
#print axioms LocalStar.Rootless.p3ad_mask_odd
#print axioms LocalStar.Rootless.p3adQuarter
#print axioms LocalStar.Rootless.p3adRealRotation
#print axioms LocalStar.Rootless.p3ad_rotation_zero
#print axioms LocalStar.Rootless.p3ad_rotation_even
#print axioms LocalStar.Rootless.p3ad_rotation_odd
#print axioms LocalStar.Rootless.p3ad_rotation_named
#print axioms LocalStar.Rootless.p3ad_rotation_energy
#print axioms LocalStar.Rootless.p3ad_rotation_add
#print axioms LocalStar.Rootless.p3ad_rotation_scale
#print axioms LocalStar.Rootless.p3ad_rotation_comp
#print axioms LocalStar.Rootless.p3ad_rotation_id
#print axioms LocalStar.Rootless.p3ad_rotation_inverse
#print axioms LocalStar.Rootless.p3ad_circle_neg
#print axioms LocalStar.Rootless.p3ad_rotation_pair
#print axioms LocalStar.Rootless.p3ad_rotation_adjoint
#print axioms LocalStar.Rootless.p3ad_rotation_neg
#print axioms LocalStar.Rootless.p3ad_rotation_inverse_right
#print axioms LocalStar.Rootless.p3ad_rotation_distance
