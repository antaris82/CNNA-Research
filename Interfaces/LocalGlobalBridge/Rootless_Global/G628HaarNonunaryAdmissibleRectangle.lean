import Rootless_Global.G627HaarMarkedIntersectionTransport

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def r171LeftAdmissible (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds es : List TreeN) (k : QStar) : Prop :=
  let B := r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds (r163EdgeUnit p (v,c))
  let X := r168Residual p (r165ShellMode p v c cs) B (𝟙 + -r164MarkedShellReciprocal cs)
  let Y := r168Residual p (r165ShellMode p v c es) B (𝟙 + -r164MarkedShellReciprocal es)
  r171IntersectionIsometry p B X Y (r169LeftChange p v c cs ds es (TreeR.ofQ k))

def r171RightAdmissible (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds es : List TreeN) (k : QStar) : Prop :=
  let A := r165ShellMode p v c cs
  let X := r168Residual p (r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds (r163EdgeUnit p (v,c))) A (𝟙 + -r164MarkedShellReciprocal ds)
  let Y := r168Residual p (r164MarkedShellProjector p (omegaStep TreeN.zero v c) es (r163EdgeUnit p (v,c))) A (𝟙 + -r164MarkedShellReciprocal es)
  r171IntersectionIsometry p A X Y (r169RightChange p v c cs ds es (TreeR.ofQ k))

theorem r171LeftAdmissible_of_norm (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds es : List TreeN) (k : QStar)
    (hc : NodupL cs) (hd : NodupL ds) (he : NodupL es) (hv : InL c cs)
    (hsub : ∀ j, InL j cs → InL j es) (hne : countL cs ≠ countL es)
    (ha : TreeN.PathLT TreeN.zero (countL cs)) (hm : TreeN.PathLT TreeN.zero (countL ds))
    (hb : TreeN.PathLT TreeN.zero (countL es)) (hp : 𝟘 < k)
    (hk : (k*k)*r168ResidualWeightQ (countL ds) (countL es)=r168ResidualWeightQ (countL ds) (countL cs)) :
    r171LeftAdmissible p v c cs ds es k :=
  (r171MarkedLeft_intersection_characterization p v c cs ds es k hc hd he hv hsub hne ha hm hb hp hk _).mpr (fun _ _ => rfl)

theorem r171RightAdmissible_of_norm (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds es : List TreeN) (k : QStar)
    (hc : NodupL cs) (hd : NodupL ds) (he : NodupL es) (hv : InL c cs)
    (hsub : ∀ j, InL j ds → InL j es) (hne : countL ds ≠ countL es)
    (ha : TreeN.PathLT TreeN.zero (countL cs)) (hm : TreeN.PathLT TreeN.zero (countL ds))
    (hb : TreeN.PathLT TreeN.zero (countL es)) (hp : 𝟘 < k)
    (hk : (k*k)*r168ResidualWeightQ (countL cs) (countL es)=r168ResidualWeightQ (countL cs) (countL ds)) :
    r171RightAdmissible p v c cs ds es k :=
  (r171MarkedRight_intersection_characterization p v c cs ds es k hc hd he hv hsub hne ha hm hb hp hk _).mpr (fun _ _ => rfl)

local notation "nₓ5" => (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))
local notation "nₓ21" => (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))))))))))))))))))
local notation "nₓ25" => (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))))))))))))))))))))))
local notation "nₓ49" => (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))))))))))))))))))))))))))))))))))))))))))))))
local notation "nₓ63" => (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
local notation "nₓ125" => (nₓ25 * nₓ5)

theorem r171NonunaryRectangle_admissible_nonflat (p v : OmegaNode TreeN.zero) (c : TreeN) (cs es ds fs : List TreeN)
    (hc : NodupL cs) (he : NodupL es) (hd : NodupL ds) (hf : NodupL fs) (hv : InL c cs)
    (hl : ∀ j, InL j cs → InL j es) (hr : ∀ j, InL j ds → InL j fs)
    (hleft : countL cs=nₓ5) (hleft' : countL es=nₓ49) (hright : countL ds=nₓ5) (hright' : countL fs=nₓ49) :
    let k := r169RatioQ nₓ25 nₓ21
    let l := r169RatioQ nₓ125 nₓ63
    r171LeftAdmissible p v c cs ds es k ∧
    r171RightAdmissible p v c es ds fs l ∧
    r171RightAdmissible p v c cs ds fs k ∧
    r171LeftAdmissible p v c cs fs es l ∧
    r169RectanglePathLR p v c cs es ds fs (TreeR.ofQ k) (TreeR.ofQ l) (r165ShellMode p v c cs) ≠
      r169RectanglePathRL p v c cs es ds fs (TreeR.ofQ k) (TreeR.ofQ l) (r165ShellMode p v c cs) := by
  dsimp only
  have hcp : TreeN.PathLT TreeN.zero (countL cs) := by rw [hleft]; exact TreeN.zero_lt_succ _
  have hep : TreeN.PathLT TreeN.zero (countL es) := by rw [hleft']; exact TreeN.zero_lt_succ _
  have hdp : TreeN.PathLT TreeN.zero (countL ds) := by rw [hright]; exact TreeN.zero_lt_succ _
  have hfp : TreeN.PathLT TreeN.zero (countL fs) := by rw [hright']; exact TreeN.zero_lt_succ _
  have hcn : countL cs ≠ countL es := by rw [hleft,hleft']; decide +kernel
  have hdn : countL ds ≠ countL fs := by rw [hright,hright']; decide +kernel
  have hp := r170Ratio_pos nₓ25 nₓ21 (TreeN.zero_lt_succ _) (TreeN.zero_lt_succ _)
  have hq := r170Ratio_pos nₓ125 nₓ63 (by decide +kernel) (TreeN.zero_lt_succ _)
  refine ⟨?_,?_,?_,?_,r170NonunaryRectangle_nonflat p v c cs es ds fs hc he hd hf hv (hl c hv) hleft hleft' hright hright'⟩
  · apply r171LeftAdmissible_of_norm p v c cs ds es _ hc hd he hv hl hcn hcp hdp hep hp
    rw [hright,hleft',hleft]
    exact r170_nonunaryLow_normQ
  · apply r171RightAdmissible_of_norm p v c es ds fs _ he hd hf (hl c hv) hr hdn hep hdp hfp hq
    rw [hleft',hright',hright]
    exact r170_nonunaryHigh_normQ
  · apply r171RightAdmissible_of_norm p v c cs ds fs _ hc hd hf hv hr hdn hcp hdp hfp hp
    rw [hleft,hright',hright]
    exact r170_nonunaryLow_normQ
  · apply r171LeftAdmissible_of_norm p v c cs fs es _ hc hf he hv hl hcn hcp hfp hep hq
    rw [hright',hleft',hleft]
    exact r170_nonunaryHigh_normQ

end Rootless
end LocalStar
