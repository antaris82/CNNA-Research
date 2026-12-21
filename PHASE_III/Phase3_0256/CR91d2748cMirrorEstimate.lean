import Phase3_0256.CR91d2748cCoherentTurns
import Phase3_0256.CR91d2748cMirrorScale

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.MarkCoupling

namespace CNNA.MirrorEstimate

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "K" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "Q" => r73HaarSqDist
local notation "W" => omegaRealTwo
local notation "M" => ffOutletRankReflection
set_option maxHeartbeats 1700000
set_option maxRecDepth 8192
variable (p : N)

theorem scalar (a b c d t i j z : K) (h : a*c=𝟙+𝟙) (g : b*d=𝟙+𝟙) :
    (z + -(z + -((b*j)*j) + -((a*i)*(i + -((b*j)*t))))) +
      -((z + -((b*j)*j) + -((a*i)*(i + -((b*j)*t)))) + -z) =
    (a*b)*((i*(i*d) + -(i*(j*t))) + -(i*(j*t) + -(j*(j*c)))) := by
    let l := PE.var o
    let r := PE.var (s o)
    let e := PE.var (s (s o))
    let f := PE.var (s (s (s o)))
    let m := PE.var (s (s (s (s o))))
    let x := PE.var (s (s (s (s (s o)))))
    let y := PE.var (s (s (s (s (s (s o))))))
    let w := PE.var (s (s (s (s (s (s (s o)))))))
    have eq : (a*b)*((i*(i*d) + -(i*(j*t))) + -(i*(j*t) + -(j*(j*c)))) =
        ((b*d)*(a*i)*i + (a*c)*(b*j)*j) + -((𝟙+𝟙)*(a*i)*(b*j)*t) := by
        exact polyCheck_sound (lookup [a,b,c,d,t,i,j]) (show polyCheck
          ((l*r)*((x*(x*f) + -(x*(y*m))) + -(x*(y*m) + -(y*(y*e)))))
          (((r*f)*(l*x)*x + (l*e)*(r*y)*y) + -((PE.one+PE.one)*(l*x)*(r*y)*m)) = true from by decide +kernel)
    rw [eq,h,g]
    exact polyCheck_sound (lookup [a,b,c,d,t,i,j,z]) (show polyCheck
        ((w + -(w + -((r*y)*y) + -((l*x)*(x + -((r*y)*m))))) +
          -((w + -((r*y)*y) + -((l*x)*(x + -((r*y)*m)))) + -w))
        (((PE.one+PE.one)*(l*x)*x + (PE.one+PE.one)*(r*y)*y) + -((PE.one+PE.one)*(l*x)*(r*y)*m)) = true from by decide +kernel)

theorem swap (i j c d t : K) :
    ((j*(j*c) + -(j*(i*t))) + -(j*(i*t) + -(i*(i*d)))) =
    ((i*(i*d) + -(j*(i*t))) + -(j*(i*t) + -(j*(j*c)))) := by
    rw [neg_add,neg_neg,neg_add,neg_neg]
    exact NormBarrier.mirror _ _ _

theorem exchange (u v x : V p) (a b : K) (h : a*B p u u=𝟙+𝟙) (g : b*B p v v=𝟙+𝟙) :
    Q p (M p a u x) (M p b v x) = (a*b)*Q p (rank p u v x) (rank p v u x) := by
    rw [MarkGap.sq,ff_outlet_rank_pair p _ _ _ _ h,ff_outlet_rank_pair p _ _ _ _ g,
        MarkGap.sq p (rank p u v x)]
    simp only [ffOutletRankReflection,rank,omegaHaarCompletion_pair_difference_left,
        omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_comm p x v,
        omegaHaarCompletion_pair_comm p x u,omegaHaarCompletion_pair_comm p v u]
    rw [mul_comm a b]
    rw [← swap (B p u x) (B p v x) (B p u u) (B p v v) (B p u v)]
    exact scalar _ _ _ _ _ _ _ _ g h

theorem wedge (u v x : V p) :
    Q p (rank p u v x) (rank p v u x) ≤
      (W * (Q p u v * E p u * E p x) + W * (Q p u v * E p u * E p x)) := by
    apply TreeR.le_trans (p3j_sqdist_triangle_bound p _ (rank p u u x) _)
    rw [p3g_sqdist_symm p (rank p u v x)]
    exact TreeR.add_le_add (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg
        (right_error p u u v x)) (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg
        (left_error p u u v x))

def cost (a t : K) := (W*a)*(a*W)*(W*t + W*t)

theorem rearrange (a t d e : K) :
    W*a*(a*W)*(W*(d*t*e) + W*(d*t*e)) = d*cost a t*e := by
    unfold cost
    rw [← right_distrib,← right_distrib]
    simp only [mul_assoc]
    rw [mul_left_comm (W+W) d,mul_left_comm W d,mul_left_comm a d,
        mul_left_comm a d,mul_left_comm W d]

theorem estimate (u v x : V p) (a b : K) (h : a*B p u u=𝟙+𝟙) (g : b*B p v v=𝟙+𝟙)
    (hv : 𝟙 ≤ W*a*E p v) :
    Q p (M p a u x) (M p b v x) ≤ Q p u v * cost a (E p u) * E p x := by
    have d := right_le (NormBarrier.metric_nonneg p (M p a u x) (M p b v x)) hv
    have he : b*E p v=W := by rw [← omegaHaarCompletion_pair_self,g]; rfl
    have hm : W*a*E p v*(a*b) = W*a*(a*W) := by
        rw [mul_assoc (W*a),mul_left_comm (E p v) a,mul_comm (E p v),he]
    rw [one_mul,exchange p u v x a b h g,← mul_assoc,hm] at d
    have hp : 𝟘 < W := r177Positive_add _ _ TreeR.zero_lt_one TreeR.zero_lt_one
    have ha := MirrorScale.positive p u a h
    rw [← rearrange]
    rw [exchange p u v x a b h g]
    exact TreeR.le_trans d (TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt
        (TreeR.mul_pos (TreeR.mul_pos hp ha) (TreeR.mul_pos ha hp))) (wedge p u v x))

theorem approx (u : V p) (a : K) (h : a*B p u u=𝟙+𝟙) (k : TreeN) :
    ∃ (v : V p) (b : K), Mix p v ∧ b*B p v v=𝟙+𝟙 ∧
        ∀ x, Q p (M p a u x) (M p b v x) ≤ tol k * E p x := by
    obtain ⟨j,hj⟩ := MarkCoupling.shrink (cost a (E p u)) k
    obtain ⟨v,b,hm,hb,hv,hd⟩ := MirrorScale.choose p u a h j
    have hp : 𝟘 < W := r177Positive_add _ _ TreeR.zero_lt_one TreeR.zero_lt_one
    have ha := MirrorScale.positive p u a h
    have hc : 𝟘 ≤ cost a (E p u) := by
        have hn := TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg
          (omegaHaarCompletion_energy_nonneg p u)
        rw [mul_zero] at hn
        have he := TreeR.add_le_add hn hn
        rw [zero_add] at he
        have hg := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt
            (TreeR.mul_pos (TreeR.mul_pos hp ha) (TreeR.mul_pos ha hp))) he
        rw [mul_zero] at hg
        exact hg
    exact ⟨v,b,hm,hb,fun x => TreeR.le_trans (estimate p u v x a b h hb hv)
        (right_le (omegaHaarCompletion_energy_nonneg p x)
            (TreeR.le_trans (right_le hc hd) hj))⟩

end CNNA.MirrorEstimate
