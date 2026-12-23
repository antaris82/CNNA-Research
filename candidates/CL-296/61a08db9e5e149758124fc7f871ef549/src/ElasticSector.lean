import ElasticCondition

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.Elastic CNNA.ElasticCondition CNNA.OmegaLiftTreeN CNNA.SixArm
open CNNA.ContactTreeN (rtag ltag)
namespace CNNA.ElasticSector

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "D" => r173RotationNorm
local notation "S" => r179ComplexScale
local notation "rt" => r84C_sqrtR
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode TreeN.zero

theorem scaled_unit (a : F) (z : C) (hz : r173RotationUnit z) : D (S a z) = a*a := by
    change D z = 𝟙 at hz
    rw [norm_scale,hz,mul_one]

theorem scale_scale (a b : F) (z : C) : S a (S b z) = S (a*b) z := by
    unfold r179ComplexScale
    dsimp only
    rw [mul_assoc,mul_assoc]

theorem normalized_exists (z : C) (h : 𝟘 < D z) :
        ∃ e : C, r173RotationUnit e ∧ S (rt (D z)) e = z := by
    have hp := root_pos h
    obtain ⟨i,hi⟩ := TreeR.exists_inv_of_apart (Or.inr hp)
    let e := S i z
    have he : S (rt (D z)) e = z := by
        unfold e
        rw [scale_scale,hi]
        exact Prod.ext (one_mul _) (one_mul _)
    have hnorm := congrArg D he
    rw [norm_scale,r84C_sqrtR_square _ (TreeR.le_of_lt h)] at hnorm
    have hunit : r173RotationUnit e := TreeR.mul_left_cancel_of_apart (Or.inr h)
        (hnorm.trans (mul_one _).symm)
    exact ⟨e,hunit,he⟩

theorem scaled_swap {r l z e f : C} {a b : F}
        (ha : 𝟘 < a) (hb : 𝟘 < b) (he : r173RotationUnit e) (hf : r173RotationUnit f)
        (hr : r = S a e) (hl : l = S b f) (hn : normalizes r l z) :
        mix z r = S a f ∧ mix z l = S b e := by
    have h₁ : D r = a*a := by rw [hr,scaled_unit a e he]
    have h₂ : D l = b*b := by rw [hl,scaled_unit b f hf]
    have hd : rt (D r*D l) = a*b := by
        rw [h₁,h₂,r85D_sqrt_mul _ _ (c109_mul_self_nonneg a) (c109_mul_self_nonneg b)]
        have ra : rt (a*a) = a := (r84C_sqrtR_unique _ _ (c109_mul_self_nonneg a) (TreeR.le_of_lt ha) rfl).symm
        have rb : rt (b*b) = b := (r84C_sqrtR_unique _ _ (c109_mul_self_nonneg b) (TreeR.le_of_lt hb) rfl).symm
        rw [ra,rb]
    obtain ⟨u,v⟩ := scatter_image hn
    rw [hd,h₁,hl,scale_scale] at u
    rw [hd,h₂,hr,scale_scale] at v
    have e₁ := scale_cancel (TreeR.mul_pos ha hb) (show S (a*b) (mix z r) = S (a*b) (S a f) from by
        rw [scale_scale,mul_assoc a b a,mul_comm b a,← mul_assoc]
        exact u)
    have e₂ := scale_cancel (TreeR.mul_pos ha hb) (show S (a*b) (mix z l) = S (a*b) (S b e) from by
        rw [scale_scale]
        have h : a*b*b = b*b*a := by rw [mul_comm (a*b) b,mul_comm a b,← mul_assoc]
        rw [h]
        exact v)
    exact ⟨e₁,e₂⟩

def markedDistance (r l u v : C) : F := D (diff r u)+D (diff l v)

theorem radius_angle (a b u v : F) (e f g h : C)
        (he : r173RotationUnit e) (hf : r173RotationUnit f)
        (hg : r173RotationUnit g) (hh : r173RotationUnit h) :
        markedDistance (S a e) (S b f) (S u g) (S v h) =
            ((a+ -u)*(a+ -u)+(b+ -v)*(b+ -v))+
            (a*u*D (diff e g)+b*v*D (diff f h)) := by
    unfold markedDistance
    rw [scaled_difference _ _ _ _ he hg,scaled_difference _ _ _ _ hf hh,
        add_add_add_comm]

theorem swap_bound (a b u v K : F) (e f g h : C)
        (he : r173RotationUnit e) (hf : r173RotationUnit f)
        (hg : r173RotationUnit g) (hh : r173RotationUnit h)
        (hK : 𝟙 ≤ K) (h₁ : a*u ≤ K*(b*v)) (h₂ : b*v ≤ K*(a*u)) :
        markedDistance (S a f) (S b e) (S u h) (S v g) ≤
            K*markedDistance (S a e) (S b f) (S u g) (S v h) := by
    rw [radius_angle _ _ _ _ _ _ _ _ hf he hh hg,
        radius_angle _ _ _ _ _ _ _ _ he hf hg hh]
    let R := (a+ -u)*(a+ -u)+(b+ -v)*(b+ -v)
    have hR := TreeR.add_le_add (c109_mul_self_nonneg (a+ -u)) (c109_mul_self_nonneg (b+ -v))
    rw [zero_add] at hR
    have hr := TreeR.mul_le_mul_of_nonneg_left hR hK
    rw [mul_one,mul_comm R K] at hr
    have ha := TreeR.mul_le_mul_of_nonneg_left (norm_nonneg (diff f h)) h₁
    have hb := TreeR.mul_le_mul_of_nonneg_left (norm_nonneg (diff e g)) h₂
    rw [mul_comm (D (diff f h)) (a*u),mul_comm (D (diff f h)) (K*(b*v)),mul_assoc K (b*v)] at ha
    rw [mul_comm (D (diff e g)) (b*v),mul_comm (D (diff e g)) (K*(a*u)),mul_assoc K (a*u)] at hb
    have hab := TreeR.add_le_add ha hb
    rw [← left_distrib,add_comm ((b*v)*D (diff f h))] at hab
    have ht := TreeR.add_le_add hr hab
    rw [← left_distrib] at ht
    exact ht


variable (p : N) (c : Site) (center : TreeZ)
local notation "R" => rtag p c center
local notation "L" => ltag p c center

def rightRadius (v : State p c center) := rt (D (R v.x))
def leftRadius (v : State p c center) := rt (D (L v.x))
def marked (v w : State p c center) := markedDistance (R v.x) (L v.x) (R w.x) (L w.x)

theorem sector_bound (v w : State p c center) (K : F) (hK : 𝟙 ≤ K)
        (h₁ : rightRadius p c center v*rightRadius p c center w ≤
            K*(leftRadius p c center v*leftRadius p c center w))
        (h₂ : leftRadius p c center v*leftRadius p c center w ≤
            K*(rightRadius p c center v*rightRadius p c center w)) :
        marked p c center (step p c center v) (step p c center w) ≤ K*marked p c center v w := by
    obtain ⟨e,he,hev⟩ := normalized_exists (R v.x) v.pos.1
    obtain ⟨f,hf,hfv⟩ := normalized_exists (L v.x) v.pos.2
    obtain ⟨g,hg,hgw⟩ := normalized_exists (R w.x) w.pos.1
    obtain ⟨h,hh,hhw⟩ := normalized_exists (L w.x) w.pos.2
    obtain ⟨hv₁,hv₂⟩ := scaled_swap (root_pos v.pos.1) (root_pos v.pos.2)
        he hf hev.symm hfv.symm (coeff_spec p c center v)
    obtain ⟨hw₁,hw₂⟩ := scaled_swap (root_pos w.pos.1) (root_pos w.pos.2)
        hg hh hgw.symm hhw.symm (coeff_spec p c center w)
    unfold marked
    rw [(read p c center v).1,(read p c center v).2,
        (read p c center w).1,(read p c center w).2,hv₁,hv₂,hw₁,hw₂,
        ← hev,← hfv,← hgw,← hhw]
    exact swap_bound _ _ _ _ K e f g h he hf hg hh hK h₁ h₂

theorem sector_invariant (v : State p c center) :
        rightRadius p c center (step p c center v) = rightRadius p c center v ∧
        leftRadius p c center (step p c center v) = leftRadius p c center v := by
    unfold rightRadius leftRadius
    rw [(read p c center v).1,(read p c center v).2,
        mix_norm _ (coeff_unit p c center v),mix_norm _ (coeff_unit p c center v)]
    exact ⟨rfl,rfl⟩

theorem sector_two_sided (v w : State p c center) (K : F) (hK : 𝟙 ≤ K)
        (h₁ : rightRadius p c center v*rightRadius p c center w ≤
            K*(leftRadius p c center v*leftRadius p c center w))
        (h₂ : leftRadius p c center v*leftRadius p c center w ≤
            K*(rightRadius p c center v*rightRadius p c center w)) :
        marked p c center (step p c center v) (step p c center w) ≤ K*marked p c center v w ∧
        marked p c center v w ≤ K*marked p c center (step p c center v) (step p c center w) := by
    refine ⟨sector_bound p c center v w K hK h₁ h₂,?_⟩
    have hi := sector_invariant p c center v
    have hj := sector_invariant p c center w
    have h' := sector_bound p c center (step p c center v) (step p c center w) K hK
        (by rw [hi.1,hj.1,hi.2,hj.2]; exact h₁)
        (by rw [hi.1,hj.1,hi.2,hj.2]; exact h₂)
    rw [step_step,step_step] at h'
    exact h'

end CNNA.ElasticSector

