import Rootless_Global.G685HaarGeneratedResponseAlgebra
import Phase3_0190.GenesisFoilResidualRace

open CSR CRing TField TreeR LocalStar.PolyId
namespace LocalStar.Rootless

set_option maxHeartbeats 1500000

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "A" => omegaHaarCompletion_add
local notation "Z" => omegaHaarCompletion_zero
local notation "S" => omegaHaarCompletion_scale
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "D" => omegaHaarCompletion_difference

private def v0 : PE := PE.var TreeN.zero
private def v1 : PE := PE.var (TreeN.succ TreeN.zero)
private def v2 : PE := PE.var (TreeN.succ (TreeN.succ TreeN.zero))
private def v3 : PE := PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))
private def v4 : PE := PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))
private def v5 : PE := PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))
private def v6 : PE := PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))
private def v7 : PE := PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))
private def v8 : PE := PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))))
private def v9 : PE := PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))))

private theorem advEnergyCert : polyCheck
    (v0+(v4*v2)+(v4*v2+(v4*v4)*v1))
    (v0+(v4*v4)*v1+v4*(v2+v2)) = true := by decide +kernel

theorem ff_rp_add_scaled_energy (p : N) (c q : H p) (t : F) :
    E p (A p c (S p t q)) = E p c+(t*t)*E p q+t*(B p c q+B p c q) := by
    rw [← omegaHaarCompletion_pair_self p (A p c (S p t q)),
      omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right]
    simp only [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
      omegaHaarCompletion_pair_self]
    rw [omegaHaarCompletion_pair_comm p q c, omegaHaarCompletion_energy_scale]
    exact polyCheck_sound (ρ := lookup [E p c,E p q,B p c q,𝟘,t]) advEnergyCert

def ffResponseQuadraticRay (p : N) (c l q : H p) (t : F) : H p :=
    A p (A p c (S p (t*t) q)) (S p t l)

def ffResponseRayEven (p : N) (c l q : H p) (t : F) : F :=
    E p (A p c (S p (t*t) q)) + (t*t)*E p l

theorem ff_rp_ray_even_reads (p : N) (c l q : H p) (t : F) :
    E p (ffResponseQuadraticRay p c l q t) + E p (ffResponseQuadraticRay p c l q (-t)) =
      ffResponseRayEven p c l q t + ffResponseRayEven p c l q t := by
    unfold ffResponseQuadraticRay ffResponseRayEven
    rw [ff_rp_add_scaled_energy p (A p c (S p (t*t) q)) l t,
      ff_rp_add_scaled_energy p (A p c (S p ((-t)*(-t)) q)) l (-t)]
    have hn : (-t)*(-t) = t*t := by rw [neg_mul,mul_neg,neg_neg]
    rw [hn,neg_mul,add_add_add_comm,add_neg_cancel,add_zero]

private theorem rayEnergyCert : polyCheck
    (v0+(v4*v4)*v1+v4*(v2+v2)+v4*v3)
    (v0+v4*((v2+v2)+v3)+(v4*v4)*v1) = true := by decide +kernel

theorem ff_rp_ray_even_expansion (p : N) (c l q : H p) (t : F) :
    ffResponseRayEven p c l q t =
      E p c+(t*t)*(B p c q+B p c q+E p l)+((t*t)*(t*t))*E p q := by
    unfold ffResponseRayEven
    rw [ff_rp_add_scaled_energy]
    exact polyCheck_sound (ρ := lookup [E p c,E p q,B p c q,E p l,t*t]) rayEnergyCert

private theorem finiteDerivCert : polyCheck
    (v0+v4*v1+(v4*v4)*v2 + -(v0+v4*(v1+v2)))
    (v4*(v4+ -PE.one)*v2) = true := by decide +kernel

theorem ff_rp_ray_even_curvature (p : N) (c l q : H p) (t : F) :
    ffResponseRayEven p c l q t +
      -(E p c+(t*t)*(ffResponseRayEven p c l q 𝟙 + -E p c)) =
        ((t*t)*(t*t + -𝟙))*E p q := by
    rw [ff_rp_ray_even_expansion,ff_rp_ray_even_expansion]
    simp only [mul_one,one_mul]
    rw [add_right_comm (E p c) (B p c q + B p c q + E p l) (E p q),
       add_right_comm (E p c + E p q) (B p c q + B p c q + E p l) (-E p c)]
    rw [add_right_comm (E p c) (E p q) (-E p c),add_neg_cancel,zero_add]
    rw [add_comm (E p q) (B p c q + B p c q + E p l)]
    exact polyCheck_sound (ρ := lookup [E p c,B p c q+B p c q+E p l,E p q,𝟘,t*t]) finiteDerivCert

theorem ff_rp_ray_even_zero (p : N) (c l q : H p) :
    ffResponseRayEven p c l q 𝟘 = E p c := by
    rw [ff_rp_ray_even_expansion]
    simp only [zero_mul,add_zero]

theorem ff_rp_affine_even_curvature_zero (p : N) (c l : H p) (t : F) :
    ffResponseRayEven p c l (Z p) t +
      -(E p c+(t*t)*(ffResponseRayEven p c l (Z p) 𝟙 + -E p c)) = 𝟘 := by
    rw [ff_rp_ray_even_curvature, ← omegaHaarCompletion_pair_self, omegaHaarCompletion_pair_zero_right,mul_zero]

theorem ff_rp_same_even_at_signed_pair (p : N) (c l q c' l' q' : H p) (t : F)
    (hp : E p (ffResponseQuadraticRay p c l q t) = E p (ffResponseQuadraticRay p c' l' q' t))
    (hm : E p (ffResponseQuadraticRay p c l q (-t)) = E p (ffResponseQuadraticRay p c' l' q' (-t))) :
    ffResponseRayEven p c l q t = ffResponseRayEven p c' l' q' t := by
    have h := ff_rp_ray_even_reads p c l q t
    rw [hp,hm,ff_rp_ray_even_reads] at h
    rw [← omegaRealTwo_mul_eq_add,← omegaRealTwo_mul_eq_add] at h
    have ht : omegaRealTwo ≠ 𝟘 := by
      intro hz
      have hh := r165Two_half
      rw [hz,zero_mul] at hh
      exact TreeR.zero_ne_one hh
    exact (TreeR.mul_left_cancel_of_ne ht h).symm

theorem ff_rp_five_probe_rigidity (p : N) (c l q c' l' : H p) (t : F)
    (ht : t ≠ 𝟘) (ht1 : t*t ≠ 𝟙)
    (h0 : E p c = E p c')
    (h1p : E p (ffResponseQuadraticRay p c l q 𝟙) = E p (ffResponseQuadraticRay p c' l' (Z p) 𝟙))
    (h1m : E p (ffResponseQuadraticRay p c l q (-𝟙)) = E p (ffResponseQuadraticRay p c' l' (Z p) (-𝟙)))
    (htp : E p (ffResponseQuadraticRay p c l q t) = E p (ffResponseQuadraticRay p c' l' (Z p) t))
    (htm : E p (ffResponseQuadraticRay p c l q (-t)) = E p (ffResponseQuadraticRay p c' l' (Z p) (-t))) :
    q = Z p := by
    have h1 := ff_rp_same_even_at_signed_pair p c l q c' l' (Z p) 𝟙 h1p h1m
    have hs := ff_rp_same_even_at_signed_pair p c l q c' l' (Z p) t htp htm
    have h := ff_rp_ray_even_curvature p c l q t
    rw [h0,h1,hs,ff_rp_affine_even_curvature_zero] at h
    have hne : (t*t)*(t*t + -𝟙) ≠ 𝟘 := TreeR.mul_ne_zero' (TreeR.mul_ne_zero' ht ht)
      (fun hh => ht1 (eq_of_add_neg_eq_zero hh))
    apply (omegaHaarCompletion_pair_definite p q).mp
    rw [omegaHaarCompletion_pair_self]
    exact TreeR.mul_left_cancel_of_ne hne (h.symm.trans (mul_zero _).symm)

local notation "C" => ffFoilRaceCell
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "oneF" => (𝟙 : F)

def ffResponseBilinearCell (p v : N) (n : TreeN) (c d : Child (r248Arity n))
    (a b u w : F) : H p :=
    A p (C p v n c a b) (C p v n d (a*u + -(b*w)) (a*w+b*u))

private theorem rotEnergyCert : polyCheck
    ((v0*v2+ -(v1*v3))*(v0*v2+ -(v1*v3))+
      (v0*v3+v1*v2)*(v0*v3+v1*v2))
    ((v0*v0+v1*v1)*(v2*v2+v3*v3)) = true := by decide +kernel

theorem ff_rp_bilinear_cell_budget (p v : N) (n : TreeN) (c d : Child (r248Arity n))
    (hd : c ≠ d) (a b u w : F) :
    E p (ffResponseBilinearCell p v n c d a b u w) =
      (a*a+b*b)+(a*a+b*b)*(u*u+w*w) := by
    unfold ffResponseBilinearCell
    rw [ff_foil_race_cells_total_energy p v n c d hd]
    have h := polyCheck_sound (ρ := lookup [a,b,u,w]) rotEnergyCert
    exact congrArg (fun z : F => (a*a+b*b)+z) h

theorem ff_rp_bilinear_cell_unit_budget (p v : N) (n : TreeN) (c d : Child (r248Arity n))
    (hd : c ≠ d) (a b u w : F) (hu : a*a+b*b = 𝟙) :
    E p (ffResponseBilinearCell p v n c d a b u w) =
      E p (A p (C p v n c a b) (C p v n d u w)) := by
    rw [ff_rp_bilinear_cell_budget p v n c d hd,ff_foil_race_cells_total_energy p v n c d hd,hu,one_mul]

private theorem inverseLeftCert : polyCheck
    (v0*(v0*v2+ -(v1*v3))+v1*(v0*v3+v1*v2)) ((v0*v0+v1*v1)*v2) = true := by decide +kernel

private theorem inverseRightCert : polyCheck
    (v0*(v0*v3+v1*v2)+ -(v1*(v0*v2+ -(v1*v3)))) ((v0*v0+v1*v1)*v3) = true := by decide +kernel

theorem ff_rp_bilinear_cell_inverse (p v : N) (n : TreeN) (c d : Child (r248Arity n))
    (a b u w : F) (hu : a*a+b*b = 𝟙) :
    A p (C p v n c a b)
      (C p v n d (a*(a*u + -(b*w))+b*(a*w+b*u))
        (a*(a*w+b*u)+ -(b*(a*u + -(b*w))))) =
      A p (C p v n c a b) (C p v n d u w) := by
    have hl := polyCheck_sound (ρ := lookup [a,b,u,w]) inverseLeftCert
    have hr := polyCheck_sound (ρ := lookup [a,b,u,w]) inverseRightCert
    change a*(a*u + -(b*w))+b*(a*w+b*u) = (a*a+b*b)*u at hl
    change a*(a*w+b*u)+ -(b*(a*u + -(b*w))) = (a*a+b*b)*w at hr
    rw [hl,hr,hu,one_mul,one_mul]

theorem ff_rp_bilinear_cell_ready (p v : N) (n : TreeN) (c d : Child (r248Arity n)) (a b : F) :
    ffResponseBilinearCell p v n c d a b 𝟙 𝟘 =
      A p (C p v n c a b) (C p v n d a b) := by
    unfold ffResponseBilinearCell
    simp only [mul_zero,mul_one,neg_zero,add_zero,zero_add]

theorem ff_rp_bilinear_cell_exact_read (p v : N) (n : TreeN) (c d : Child (r248Arity n))
    (hd : c.idx ≠ d.idx) (a b : F) :
    omegaHaarCompletion_reminimize p (ffBufferRead v n c)
        (ffResponseBilinearCell p v n c d a b 𝟙 𝟘) = C p v n c a b ∧
      omegaHaarCompletion_reminimize p (ffBufferRead v n d)
        (ffResponseBilinearCell p v n c d a b 𝟙 𝟘) = C p v n d a b := by
    rw [ff_rp_bilinear_cell_ready]
    exact ff_foil_race_cells_read p v n c d hd a b a b

theorem ff_rp_cell_pair (p v : N) (n : TreeN) (c : Child (r248Arity n))
    (a b f g : F) :
    B p (C p v n c a b) (C p v n c f g) = a*f+b*g := by
    have hg := ff_buffer_arm_gram p v n c
    have h₀ := hg.1 o
    have h₁ := hg.1 (s o)
    have h₂ := hg.2 o (s o) (Ne.symm (TreeN.succ_ne_zero o))
    have h₃ := hg.2 (s o) o (TreeN.succ_ne_zero o)
    unfold ffFoilRaceCell
    simp only [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
      omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,h₀,h₁,h₂,h₃,
      mul_zero,mul_one,add_zero,zero_add,mul_comm]

theorem ff_rp_cell_pair_split (p v : N) (n : TreeN) (c d : Child (r248Arity n))
    (hd : c ≠ d) (a b u w f g x y : F) :
    B p (A p (C p v n c a b) (C p v n d u w)) (A p (C p v n c f g) (C p v n d x y)) =
      (a*f+b*g)+(u*x+w*y) := by
    rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
      omegaHaarCompletion_pair_add_right,ff_foil_race_cells_orthogonal p v n c d hd,
      ff_foil_race_cells_orthogonal p v n d c (Ne.symm hd),add_zero,zero_add,ff_rp_cell_pair,ff_rp_cell_pair]

theorem ff_rp_bilinear_cell_pair_changed (p v : N) (n : TreeN) (c d : Child (r248Arity n))
    (hd : c ≠ d) (a b f g : F) :
    B p (A p (C p v n c a b) (C p v n d 𝟙 𝟘)) (A p (C p v n c f g) (C p v n d 𝟙 𝟘)) =
      (a*f+b*g)+𝟙 ∧
    B p (ffResponseBilinearCell p v n c d a b 𝟙 𝟘) (ffResponseBilinearCell p v n c d f g 𝟙 𝟘) =
      (a*f+b*g)+(a*f+b*g) := by
    rw [ff_rp_bilinear_cell_ready,ff_rp_bilinear_cell_ready,
      ff_rp_cell_pair_split p v n c d hd,ff_rp_cell_pair_split p v n c d hd]
    simp only [mul_one,mul_zero,add_zero,true_and]

def ffResponseGateMarked (p v : N) (n : TreeN) (c d : Child (r248Arity n))
    (x : H p) : F × F × F × F :=
    (B p x (A p (C p v n c 𝟙 𝟘) (C p v n d 𝟘 𝟘)),
      B p x (A p (C p v n c 𝟘 𝟙) (C p v n d 𝟘 𝟘)),
      B p x (A p (C p v n c 𝟘 𝟘) (C p v n d 𝟙 𝟘)),
      B p x (A p (C p v n c 𝟘 𝟘) (C p v n d 𝟘 𝟙)))

theorem ff_rp_gate_marked_four_probes (p v : N) (n : TreeN) (c d : Child (r248Arity n))
    (hd : c ≠ d) (a b u w : F) :
    ffResponseGateMarked p v n c d (A p (C p v n c a b) (C p v n d u w)) = (a,b,u,w) := by
    unfold ffResponseGateMarked
    simp only [ff_rp_cell_pair_split p v n c d hd,mul_one,mul_zero,add_zero,zero_add]

def ffResponseMarkedGate (p v : N) (n : TreeN) (c d : Child (r248Arity n))
    (inverse : Bool) (x : H p) : H p :=
    let (a,b,u,w) := ffResponseGateMarked p v n c d x
    if inverse then
      A p (C p v n c a b) (C p v n d (a*u+b*w) (a*w + -(b*u)))
    else ffResponseBilinearCell p v n c d a b u w

theorem ff_rp_gate_state_inverse (p v : N) (n : TreeN) (c d : Child (r248Arity n))
    (hd : c ≠ d) (a b u w : F) (hu : a*a+b*b = 𝟙) :
    let x := A p (C p v n c a b) (C p v n d u w)
    ffResponseMarkedGate p v n c d true (ffResponseMarkedGate p v n c d false x) = x := by
    change ffResponseMarkedGate p v n c d true
      (ffResponseMarkedGate p v n c d false (A p (C p v n c a b) (C p v n d u w))) = _
    have hf : ffResponseMarkedGate p v n c d false (A p (C p v n c a b) (C p v n d u w)) =
        ffResponseBilinearCell p v n c d a b u w := by
      unfold ffResponseMarkedGate
      rw [ff_rp_gate_marked_four_probes p v n c d hd]
      rfl
    rw [hf]
    unfold ffResponseMarkedGate ffResponseBilinearCell
    rw [ff_rp_gate_marked_four_probes p v n c d hd]
    exact ff_rp_bilinear_cell_inverse p v n c d a b u w hu

theorem ff_rp_gate_state_budget (p v : N) (n : TreeN) (c d : Child (r248Arity n))
    (hd : c ≠ d) (a b u w : F) (hu : a*a+b*b = 𝟙) :
    let x := A p (C p v n c a b) (C p v n d u w)
    E p (ffResponseMarkedGate p v n c d false x) = E p x := by
    change E p (ffResponseMarkedGate p v n c d false (A p (C p v n c a b) (C p v n d u w))) = _
    unfold ffResponseMarkedGate
    rw [ff_rp_gate_marked_four_probes p v n c d hd]
    exact ff_rp_bilinear_cell_unit_budget p v n c d hd a b u w hu

private theorem reverseLeftCert : polyCheck
    (v0*(v0*v2+v1*v3)+ -(v1*(v0*v3+ -(v1*v2)))) ((v0*v0+v1*v1)*v2) = true := by decide +kernel

private theorem reverseRightCert : polyCheck
    (v0*(v0*v3+ -(v1*v2))+v1*(v0*v2+v1*v3)) ((v0*v0+v1*v1)*v3) = true := by decide +kernel

theorem ff_rp_gate_state_right_inverse (p v : N) (n : TreeN) (c d : Child (r248Arity n))
    (hd : c ≠ d) (a b u w : F) (hu : a*a+b*b = 𝟙) :
    let x := A p (C p v n c a b) (C p v n d u w)
    ffResponseMarkedGate p v n c d false (ffResponseMarkedGate p v n c d true x) = x := by
    change ffResponseMarkedGate p v n c d false
      (ffResponseMarkedGate p v n c d true (A p (C p v n c a b) (C p v n d u w))) = _
    have hf : ffResponseMarkedGate p v n c d true (A p (C p v n c a b) (C p v n d u w)) =
        A p (C p v n c a b) (C p v n d (a*u+b*w) (a*w + -(b*u))) := by
      unfold ffResponseMarkedGate
      rw [ff_rp_gate_marked_four_probes p v n c d hd]
      rfl
    rw [hf]
    unfold ffResponseMarkedGate
    rw [ff_rp_gate_marked_four_probes p v n c d hd]
    change ffResponseBilinearCell p v n c d a b (a*u+b*w) (a*w + -(b*u)) = _
    unfold ffResponseBilinearCell
    have hl := polyCheck_sound (ρ := lookup [a,b,u,w]) reverseLeftCert
    have hr := polyCheck_sound (ρ := lookup [a,b,u,w]) reverseRightCert
    change a*(a*u+b*w)+ -(b*(a*w+ -(b*u))) = (a*a+b*b)*u at hl
    change a*(a*w+ -(b*u))+b*(a*u+b*w) = (a*a+b*b)*w at hr
    rw [hl,hr,hu,one_mul,one_mul]

theorem ff_rp_gate_state_pair_test (p v : N) (n : TreeN) (c d : Child (r248Arity n))
    (hd : c ≠ d) (a b f g : F) :
    let x := A p (C p v n c a b) (C p v n d 𝟙 𝟘)
    let y := A p (C p v n c f g) (C p v n d 𝟙 𝟘)
    B p x y + -(B p (ffResponseMarkedGate p v n c d false x) (ffResponseMarkedGate p v n c d false y)) =
      𝟙 + -(a*f+b*g) := by
    change B p (A p (C p v n c a b) (C p v n d 𝟙 𝟘)) (A p (C p v n c f g) (C p v n d 𝟙 𝟘)) +
      -(B p (ffResponseMarkedGate p v n c d false (A p (C p v n c a b) (C p v n d 𝟙 𝟘)))
             (ffResponseMarkedGate p v n c d false (A p (C p v n c f g) (C p v n d 𝟙 𝟘)))) = _
    have hf (k m : F) : ffResponseMarkedGate p v n c d false (A p (C p v n c k m) (C p v n d 𝟙 𝟘)) =
        ffResponseBilinearCell p v n c d k m 𝟙 𝟘 := by
      unfold ffResponseMarkedGate
      rw [ff_rp_gate_marked_four_probes p v n c d hd]
      rfl
    have hp := ff_rp_bilinear_cell_pair_changed p v n c d hd a b f g
    rw [hf a b,hf f g,hp.1,hp.2,neg_add,← add_assoc,add_right_comm (a*f+b*g) 𝟙,add_neg_cancel,zero_add]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_rp_add_scaled_energy
#print axioms LocalStar.Rootless.ff_rp_ray_even_reads
#print axioms LocalStar.Rootless.ff_rp_ray_even_expansion
#print axioms LocalStar.Rootless.ff_rp_ray_even_curvature
#print axioms LocalStar.Rootless.ff_rp_ray_even_zero
#print axioms LocalStar.Rootless.ff_rp_affine_even_curvature_zero
#print axioms LocalStar.Rootless.ff_rp_same_even_at_signed_pair
#print axioms LocalStar.Rootless.ff_rp_five_probe_rigidity

#print axioms LocalStar.Rootless.ff_rp_bilinear_cell_budget
#print axioms LocalStar.Rootless.ff_rp_bilinear_cell_unit_budget
#print axioms LocalStar.Rootless.ff_rp_bilinear_cell_inverse
#print axioms LocalStar.Rootless.ff_rp_bilinear_cell_ready
#print axioms LocalStar.Rootless.ff_rp_bilinear_cell_exact_read
#print axioms LocalStar.Rootless.ff_rp_cell_pair
#print axioms LocalStar.Rootless.ff_rp_cell_pair_split
#print axioms LocalStar.Rootless.ff_rp_bilinear_cell_pair_changed

#print axioms LocalStar.Rootless.ff_rp_gate_marked_four_probes
#print axioms LocalStar.Rootless.ff_rp_gate_state_inverse
#print axioms LocalStar.Rootless.ff_rp_gate_state_budget

#print axioms LocalStar.Rootless.ff_rp_gate_state_right_inverse
#print axioms LocalStar.Rootless.ff_rp_gate_state_pair_test

-- CL-73 (claim f2616baab6ea47b8a426ebe79a81fb80): accepted candidate FiveProbeQuantitative.lean, body verbatim (import line omitted), appended after the existing #print axioms lines.

/-!
# CL-73 — quantitative five-probe bound (P91)

For the quadratic energy ray `x(s) = c + s l + s² q` of `Phase3_0196.GenesisDRPPolynomialBudget`
and an affine comparator ray `c' + s l'`, five energy probes at `0, ±1, ±t` control the curvature
energy: if every probe differs from the comparator by at most `ε` in the relevant direction and
`0 ≤ 1 - t²`, then `t² (1 - t²) E(q) ≤ 2ε`.  The exact rigidity theorem
`ff_rp_five_probe_rigidity` is the case `ε = 0` with `t² ≠ 0, 1`.  Only one side of each probe
difference is used.  The parameter `t` is any element of the native real field; `t = 1/2`
(coefficient `3/16`, i.e. `E(q) ≤ 32ε/3`) and `t² = 1/2` (coefficient `1/4`, i.e. `E(q) ≤ 8ε`)
are instances.
-/

open CSR CRing TField TOField TreeR LocalStar.PolyId

namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "Z" => omegaHaarCompletion_zero
local notation "E" => omegaHaarCompletion_energy

private def j0 : TreeN := TreeN.zero
private def j1 : TreeN := TreeN.succ j0
private def j2 : TreeN := TreeN.succ j1
private def j3 : TreeN := TreeN.succ j2
private def j4 : TreeN := TreeN.succ j3
private def j5 : TreeN := TreeN.succ j4
private def j6 : TreeN := TreeN.succ j5
private def j7 : TreeN := TreeN.succ j6
private def j8 : TreeN := TreeN.succ j7
private def j9 : TreeN := TreeN.succ j8

private def cl73Evt : PE := (PE.var j4 + PE.var j8 * (PE.var j6 + -(PE.var j4))) + PE.var j9
private def cl73Evt' : PE := PE.var j5 + PE.var j8 * (PE.var j7 + -(PE.var j5))
private def cl73Em : PE := (cl73Evt + cl73Evt) + -(PE.var j0)
private def cl73Fm : PE := (cl73Evt' + cl73Evt') + -(PE.var j2)
private def cl73E1m : PE := (PE.var j6 + PE.var j6) + -(PE.var j1)
private def cl73F1m : PE := (PE.var j7 + PE.var j7) + -(PE.var j3)
private def cl73Rhs : PE :=
  ((PE.var j2 + -(PE.var j0)) + (cl73Fm + -cl73Em)) +
    (((PE.one + -(PE.var j8)) * (PE.var j4 + -(PE.var j5))) +
      ((PE.one + -(PE.var j8)) * (PE.var j4 + -(PE.var j5)))) +
    PE.var j8 * ((PE.var j1 + -(PE.var j3)) + (cl73E1m + -cl73F1m))

private theorem cl73_solve_add {K : Type} [CRing K] {a b s : K} (h : a + b = s) :
    b = s + -a := by
  rw [← h]
  exact polyCheck_sound (ρ := lookup [a,b])
    (show polyCheck (PE.var j1) ((PE.var j0 + PE.var j1) + -(PE.var j0)) = true from by
      decide +kernel)

private theorem cl73_solve_sub {K : Type} [CRing K] {x y k : K} (h : x + -y = k) :
    x = y + k := by
  rw [← h]
  exact polyCheck_sound (ρ := lookup [x,y])
    (show polyCheck (PE.var j0) (PE.var j1 + (PE.var j0 + -(PE.var j1))) = true from by
      decide +kernel)

/-- The exact linear identity behind the five-probe estimate: twice the negated curvature term is
the signed combination of the five probe differences.  Pure commutative-ring algebra. -/
private theorem cl73_probe_identity {K : Type} [CRing K]
    (et em e1 e1m ft fm f1 f1m ec ec' evt ev1 evt' ev1' t2 k : K)
    (r1 : et + em = evt + evt) (r2 : e1 + e1m = ev1 + ev1)
    (r3 : ft + fm = evt' + evt') (r4 : f1 + f1m = ev1' + ev1')
    (c1 : evt + -(ec + t2 * (ev1 + -ec)) = k)
    (c2 : evt' + -(ec' + t2 * (ev1' + -ec')) = 𝟘) :
    -k + -k =
      ((ft + -et) + (fm + -em)) +
        (((𝟙 + -t2) * (ec + -ec')) + ((𝟙 + -t2) * (ec + -ec'))) +
          t2 * ((e1 + -f1) + (e1m + -f1m)) := by
  have hem := cl73_solve_add r1
  have he1m := cl73_solve_add r2
  have hfm := cl73_solve_add r3
  have hf1m := cl73_solve_add r4
  have hevt := cl73_solve_sub c1
  have hevt' : evt' = ec' + t2 * (ev1' + -ec') := by
    have h := cl73_solve_sub c2
    rw [h, add_zero]
  subst hem he1m hfm hf1m
  subst hevt hevt'
  exact polyCheck_sound (ρ := lookup [et,e1,ft,f1,ec,ec',ev1,ev1',t2,k])
    (show polyCheck (-(PE.var j9) + -(PE.var j9)) cl73Rhs = true from by decide +kernel)

private theorem cl73_neg_curv {K : Type} [CRing K] (t2 x : K) :
    -((t2 * (t2 + -𝟙)) * x) = (t2 * (𝟙 + -t2)) * x :=
  polyCheck_sound (ρ := lookup [t2,x])
    (show polyCheck (-((PE.var j0 * (PE.var j0 + -PE.one)) * PE.var j1))
      ((PE.var j0 * (PE.one + -(PE.var j0))) * PE.var j1) = true from by decide +kernel)

private theorem cl73_budget {K : Type} [CRing K] (t2 e : K) :
    (e + e) + (((𝟙 + -t2) * e) + ((𝟙 + -t2) * e)) + t2 * (e + e) = (e + e) + (e + e) :=
  polyCheck_sound (ρ := lookup [t2,e])
    (show polyCheck
      ((PE.var j1 + PE.var j1) + (((PE.one + -(PE.var j0)) * PE.var j1) +
        ((PE.one + -(PE.var j0)) * PE.var j1)) + PE.var j0 * (PE.var j1 + PE.var j1))
      ((PE.var j1 + PE.var j1) + (PE.var j1 + PE.var j1)) = true from by decide +kernel)

private theorem cl73_half_le {x y : F} (h : x + x ≤ y + y) : x ≤ y := by
  apply TreeR.le_of_not_lt
  intro hyx
  have h1 : y + y < x + x :=
    TreeR.lt_of_lt_of_le (TreeR.add_lt_add_right y hyx) (TreeR.add_le_add_left x (TreeR.le_of_lt hyx))
  exact TreeR.lt_irrefl _ (TreeR.lt_of_lt_of_le h1 h)

/-- **Quantitative five-probe bound (CL-73).**  Five energy probes of the quadratic ray at
`0, ±1, ±t`, each within `ε` of an affine comparator ray in the stated direction, bound the
curvature energy: `t² (1 - t²) E(q) ≤ 2ε` whenever `0 ≤ 1 - t²`. -/
theorem ff_rp_five_probe_quantitative (p : N) (c l q c' l' : H p) (t ε : F)
    (ht : (𝟘 : F) ≤ 𝟙 + -(t*t))
    (h0 : E p c + -E p c' ≤ ε)
    (h1p : E p (ffResponseQuadraticRay p c l q 𝟙) +
      -E p (ffResponseQuadraticRay p c' l' (Z p) 𝟙) ≤ ε)
    (h1m : E p (ffResponseQuadraticRay p c l q (-𝟙)) +
      -E p (ffResponseQuadraticRay p c' l' (Z p) (-𝟙)) ≤ ε)
    (htp : E p (ffResponseQuadraticRay p c' l' (Z p) t) +
      -E p (ffResponseQuadraticRay p c l q t) ≤ ε)
    (htm : E p (ffResponseQuadraticRay p c' l' (Z p) (-t)) +
      -E p (ffResponseQuadraticRay p c l q (-t)) ≤ ε) :
    ((t*t) * (𝟙 + -(t*t))) * E p q ≤ ε + ε := by
  have hid := cl73_probe_identity
    (E p (ffResponseQuadraticRay p c l q t)) (E p (ffResponseQuadraticRay p c l q (-t)))
    (E p (ffResponseQuadraticRay p c l q 𝟙)) (E p (ffResponseQuadraticRay p c l q (-𝟙)))
    (E p (ffResponseQuadraticRay p c' l' (Z p) t)) (E p (ffResponseQuadraticRay p c' l' (Z p) (-t)))
    (E p (ffResponseQuadraticRay p c' l' (Z p) 𝟙)) (E p (ffResponseQuadraticRay p c' l' (Z p) (-𝟙)))
    (E p c) (E p c')
    (ffResponseRayEven p c l q t) (ffResponseRayEven p c l q 𝟙)
    (ffResponseRayEven p c' l' (Z p) t) (ffResponseRayEven p c' l' (Z p) 𝟙)
    (t*t) (((t*t) * (t*t + -𝟙)) * E p q)
    (ff_rp_ray_even_reads p c l q t) (ff_rp_ray_even_reads p c l q 𝟙)
    (ff_rp_ray_even_reads p c' l' (Z p) t) (ff_rp_ray_even_reads p c' l' (Z p) 𝟙)
    (ff_rp_ray_even_curvature p c l q t) (ff_rp_affine_even_curvature_zero p c' l' t)
  rw [cl73_neg_curv] at hid
  have ht2 : (𝟘 : F) ≤ t*t := omegaReal_square_nonneg t
  have hsum :=
    TreeR.add_le_add (TreeR.add_le_add (TreeR.add_le_add htp htm)
      (TreeR.add_le_add (TreeR.mul_le_mul_of_nonneg_left ht h0)
        (TreeR.mul_le_mul_of_nonneg_left ht h0)))
      (TreeR.mul_le_mul_of_nonneg_left ht2 (TreeR.add_le_add h1p h1m))
  rw [← hid, cl73_budget] at hsum
  exact cl73_half_le hsum

/-- Symmetric form: all five probe differences bounded by `ε` in absolute value. -/
theorem ff_rp_five_probe_quantitative_symm (p : N) (c l q c' l' : H p) (t ε : F)
    (ht : (𝟘 : F) ≤ 𝟙 + -(t*t))
    (h0 : E p c + -E p c' ≤ ε ∧ E p c' + -E p c ≤ ε)
    (h1p : E p (ffResponseQuadraticRay p c l q 𝟙) + -E p (ffResponseQuadraticRay p c' l' (Z p) 𝟙) ≤ ε ∧
      E p (ffResponseQuadraticRay p c' l' (Z p) 𝟙) + -E p (ffResponseQuadraticRay p c l q 𝟙) ≤ ε)
    (h1m : E p (ffResponseQuadraticRay p c l q (-𝟙)) + -E p (ffResponseQuadraticRay p c' l' (Z p) (-𝟙)) ≤ ε ∧
      E p (ffResponseQuadraticRay p c' l' (Z p) (-𝟙)) + -E p (ffResponseQuadraticRay p c l q (-𝟙)) ≤ ε)
    (htp : E p (ffResponseQuadraticRay p c l q t) + -E p (ffResponseQuadraticRay p c' l' (Z p) t) ≤ ε ∧
      E p (ffResponseQuadraticRay p c' l' (Z p) t) + -E p (ffResponseQuadraticRay p c l q t) ≤ ε)
    (htm : E p (ffResponseQuadraticRay p c l q (-t)) + -E p (ffResponseQuadraticRay p c' l' (Z p) (-t)) ≤ ε ∧
      E p (ffResponseQuadraticRay p c' l' (Z p) (-t)) + -E p (ffResponseQuadraticRay p c l q (-t)) ≤ ε) :
    ((t*t) * (𝟙 + -(t*t))) * E p q ≤ ε + ε :=
  ff_rp_five_probe_quantitative p c l q c' l' t ε ht h0.1 h1p.1 h1m.1 htp.2 htm.2

/-- The rational probe `t = 1/2`: coefficient `(1/4)(3/4) = 3/16`, so `3 E(q) ≤ 32 ε`
in the form `(3/16) E(q) ≤ 2ε`. -/
theorem ff_rp_five_probe_half (p : N) (c l q c' l' : H p) (ε : F)
    (h0 : E p c + -E p c' ≤ ε)
    (h1p : E p (ffResponseQuadraticRay p c l q 𝟙) +
      -E p (ffResponseQuadraticRay p c' l' (Z p) 𝟙) ≤ ε)
    (h1m : E p (ffResponseQuadraticRay p c l q (-𝟙)) +
      -E p (ffResponseQuadraticRay p c' l' (Z p) (-𝟙)) ≤ ε)
    (htp : E p (ffResponseQuadraticRay p c' l' (Z p) (TreeR.ofQ (eps (K := QStar) TreeN.one))) +
      -E p (ffResponseQuadraticRay p c l q (TreeR.ofQ (eps (K := QStar) TreeN.one))) ≤ ε)
    (htm : E p (ffResponseQuadraticRay p c' l' (Z p) (-(TreeR.ofQ (eps (K := QStar) TreeN.one)))) +
      -E p (ffResponseQuadraticRay p c l q (-(TreeR.ofQ (eps (K := QStar) TreeN.one)))) ≤ ε) :
    TreeR.ofQ (eps (K := QStar) TreeN.one * eps (K := QStar) TreeN.one *
        (𝟙 + -(eps (K := QStar) TreeN.one * eps (K := QStar) TreeN.one))) * E p q ≤ ε + ε := by
  have hq : (𝟘 : QStar) ≤ 𝟙 + -(eps (K := QStar) TreeN.one * eps (K := QStar) TreeN.one) := by
    decide +kernel
  have ht := TreeR.ofQ_le_ofQ hq
  simp only [TreeR.ofQ_zero, TreeR.ofQ_add, TreeR.ofQ_one, TreeR.ofQ_neg, TreeR.ofQ_mul] at ht
  have h := ff_rp_five_probe_quantitative p c l q c' l' _ ε ht h0 h1p h1m htp htm
  simp only [TreeR.ofQ_add, TreeR.ofQ_one, TreeR.ofQ_neg, TreeR.ofQ_mul]
  exact h

/-- The coefficient of the rational probe `t = 1/2` is `3/16`: `16 · (1/4)(3/4) = 3`. -/
theorem ff_rp_five_probe_half_coeff :
    (((𝟙+𝟙)*(𝟙+𝟙))*((𝟙+𝟙)*(𝟙+𝟙)) : QStar) *
      (eps (K := QStar) TreeN.one * eps (K := QStar) TreeN.one *
        (𝟙 + -(eps (K := QStar) TreeN.one * eps (K := QStar) TreeN.one))) = 𝟙+𝟙+𝟙 :=
  @of_decide_eq_true _ (LocalStar.decEqK _ _) rfl

end LocalStar.Rootless
