import Phase3_0264.PortAfterglow
import Phase3_0212.NativeRingCertificate

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.CNNA27 CNNA.PortDischarge CNNA.PortAfterglow

namespace CNNA.PairedRelease

local notation "F" => TreeR QStar
local notation "N" => OmegaNode TreeN.zero
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ

def signalStock (g : FFLateralSite) (f : TreeN) (a : F) : F :=
    (a*(-omegaRealTwo))*(a*(-omegaRealTwo))*ffDRPLoadWeight g f

private theorem pair_square (x y w : F) :
    (x+y)*(x+y)*w+(-x+y)*(-x+y)*w =
      (y*y*w+y*y*w)+(x*x*w+x*x*w) := by
    let X := PE.var o
    let Y := PE.var (s o)
    let W := PE.var (s (s o))
    exact fast_sound (lookup [x,y,w]) (show fastCheck
      ((X+Y)*(X+Y)*W+(-X+Y)*(-X+Y)*W)
      ((Y*Y*W+Y*Y*W)+(X*X*W+X*X*W)) = true from by decide +kernel)

theorem stock_pair (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (xs : List F) (a : F) :
    stock p g f xs a + stock p g f xs (-a) =
      (stock p g f xs 𝟘 + stock p g f xs 𝟘) +
      (signalStock g f a + signalStock g f a) := by
    rw [stock_exact p g f hf xs a,stock_exact p g f hf xs (-a),
        stock_exact p g f hf xs 𝟘]
    unfold signalStock ffDRPNext
    rw [zero_mul,zero_add,neg_mul]
    exact pair_square _ _ _

theorem prompt_pair (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (xs : List F) (a : F) :
    extra p g f xs a + extra p g f xs (-a) =
      -(signalStock g f a + signalStock g f a) := by
    have h : (extra p g f xs a + stock p g f xs a) +
      (extra p g f xs (-a) + stock p g f xs (-a)) =
      stock p g f xs 𝟘 + stock p g f xs 𝟘 := by
      rw [causal_difference p g f hf xs a,causal_difference p g f hf xs (-a)]
    rw [add_add_add_comm,stock_pair p g f hf] at h
    rw [add_comm (stock p g f xs 𝟘+stock p g f xs 𝟘),← add_assoc] at h
    have hzero : (extra p g f xs a + extra p g f xs (-a)) +
      (signalStock g f a + signalStock g f a) = 𝟘 :=
      add_right_cancel (h.trans (zero_add _).symm)
    apply add_right_cancel (c := signalStock g f a + signalStock g f a)
    rw [hzero,neg_add_cancel]

theorem excess_pair (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (xs : List F) (a : F) (n : TreeN) :
    excess p g f xs a n + excess p g f xs (-a) n =
      -(retention g f n*(signalStock g f a + signalStock g f a)) := by
    rw [cumulative p g f hf,cumulative p g f hf,← left_distrib,
      prompt_pair p g f hf,mul_neg]

theorem pair_nonpositive (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (xs : List F) (a : F) (n : TreeN) :
    excess p g f xs a n + excess p g f xs (-a) n ≤ 𝟘 := by
    have hq : 𝟘 ≤ ffDRPLoadWeight g f := by
        rw [show ffDRPLoadWeight g f = omegaHaarCompletion_energy p (ffRecordTransverse p g f) from
            (ff_record_foreign_transverse_energy p g f hf).symm]
        exact omegaHaarCompletion_energy_nonneg p _
    have hd : 𝟘 ≤ signalStock g f a :=
        r84C_mul_nonneg (omegaReal_square_nonneg _) hq
    have hs := TreeR.add_le_add hd hd
    rw [zero_add] at hs
    have hr := r84C_mul_nonneg (retention_nonneg g f n) hs
    rw [excess_pair p g f hf]
    rw [TreeR.le_def,neg_neg,zero_add]
    rw [TreeR.le_def,neg_zero,add_zero] at hr
    exact hr

end CNNA.PairedRelease
