import LocalStar.FiveNonSquare
import TreeAnalysis.FoundationsClosure
import Rootless_Global.G565HaarResponseIteration
import Rootless_Global.G637HaarRotationCoordinates
import ConsolidatedR96.P55Closed
import Rootless_Global.G568HaarResponseCovariance
import Rootless_Ends.H1cForwardSeparation
import Rootless_Global.G0tPrimitiveEdgeCut
import Rootless_Global.G569HaarAngleCompression
import LocalStar.PolyIdentity
import Rootless_Global.G590HaarConcreteNormalizerBridge
import Rootless_Global.G420IntrinsicShiftedHaarMode
import Rootless_Global.G573HaarAngleSpectralDefect
import Rootless_Global.G657HaarHolonomyLieOperatorConnection
import Rootless_Global.G615HaarPolarFrameTransport
import Rootless_Global.G572HaarSpectralCliffordPlane
import ConsolidatedRun2.B05DoubledResponseAction
import Rootless_Global.G604MarkedShellRationalRotor
import Rootless_Global.G564HaarReversibleResponseStep
import Rootless_Global.G0dPrimitiveTranslation
import Rootless_Global.G735GreenMedianReconstruction
import Rootless_Global.G440SelectedConeLaminarity
import Rootless_Global.G249ResponseClockVersusHeight
import Rootless_Global.G581HaarReflectionTwistedPair
import ConsolidatedR84.SqrtTotal
import Rootless_Global.G457HaarCommonCutDtN
import LocalStar.NormalFormCompatibility

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

private theorem r250_coprime_swap (a d : TreeN) (h : LocalStar.RatNF.CoprimeN a d) :
    LocalStar.RatNF.CoprimeN d a := fun g hd ha => h g ha hd

private theorem r250_coprime_reduce (a d : TreeN) (h : LocalStar.RatNF.CoprimeN (a+d) d) :
    LocalStar.RatNF.CoprimeN a d := by
  intro g ha hd
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hd
  apply h g _ ⟨v,hv⟩
  exact ⟨u+v,by rw [TreeN.right_distrib,← hu,← hv]⟩

open PolyId

private theorem r250_cert_bezout_lift : polyCheck
  (((PE.var TreeN.zero + PE.var TreeN.one)*PE.var (TreeN.succ TreeN.one)) +
    PE.var TreeN.one*(PE.var (TreeN.succ (TreeN.succ TreeN.one)) + -PE.var (TreeN.succ TreeN.one)))
  (PE.var TreeN.zero*PE.var (TreeN.succ TreeN.one) + PE.var TreeN.one*PE.var (TreeN.succ (TreeN.succ TreeN.one))) = true := by decide +kernel

private theorem r250_bezout_lift (a d : TreeN) (u v : TreeZ)
    (h : TreeZ.ofN a*u+TreeZ.ofN d*v = 𝟙) :
    TreeZ.ofN (a+d)*u+TreeZ.ofN d*(v + -u) = 𝟙 := by
  rw [TreeZ.ofN_add]
  exact (polyCheck_sound (ρ := lookup [TreeZ.ofN a,TreeZ.ofN d,u,v]) r250_cert_bezout_lift).trans h

private theorem r250_bezout_zero (d : TreeN) (h : LocalStar.RatNF.CoprimeN TreeN.zero d) :
    ∃ u v : TreeZ, TreeZ.ofN TreeN.zero*u+TreeZ.ofN d*v = 𝟙 := by
  have hd := h d (LocalStar.RatNF.dvdN_zero d) (LocalStar.RatNF.dvdN_refl d)
  refine ⟨𝟘,𝟙,?_⟩
  rw [hd,TreeZ.ofN_zero,TreeZ.ofN_one,zero_mul,zero_add,mul_one]

private theorem r250_bezout_bounded (fuel : TreeN) : ∀ a d : TreeN,
    TreeN.PathLE (a+d) fuel → LocalStar.RatNF.CoprimeN a d →
    ∃ u v : TreeZ, TreeZ.ofN a*u+TreeZ.ofN d*v = 𝟙 := by
  induction fuel with
  | nil =>
    intro a d h hc
    have hz : a+d = TreeN.zero := LocalStar.RatNF.le_zero_eq h
    have ha := TreeN.eq_zero_of_add_eq_zero_left hz
    subst a
    exact r250_bezout_zero d hc
  | cons c fuel ih =>
    cases c
    intro a d h hc
    cases a with
    | nil => exact r250_bezout_zero d hc
    | cons c a =>
      cases c
      cases d with
      | nil =>
        obtain ⟨v,u,he⟩ := r250_bezout_zero (TreeN.succ a) (r250_coprime_swap _ _ hc)
        exact ⟨u,v,(add_comm _ _).trans he⟩
      | cons c d =>
        cases c
        let m := TreeN.succ a
        let n := TreeN.succ d
        change TreeN.PathLE (m+n) (TreeN.succ fuel) at h
        change LocalStar.RatNF.CoprimeN m n at hc
        change ∃ u v : TreeZ, TreeZ.ofN m*u+TreeZ.ofN n*v = 𝟙
        rcases TreeN.le_or_lt n m with hnm | hmn
        · obtain ⟨r,hr⟩ := TreeN.exists_of_le hnm
          have hr' : m = r+n := hr.trans (TreeN.add_comm n r)
          have hred : TreeN.PathLE (r+n) fuel := by
            apply TreeN.le_of_lt_succ
            rw [← hr']
            exact TreeN.lt_of_lt_of_le (TreeN.lt_add_of_pos (TreeN.zero_lt_succ d)) h
          have hcp : LocalStar.RatNF.CoprimeN (r+n) n := by rw [← hr']; exact hc
          obtain ⟨u,v,he⟩ := ih r n hred (r250_coprime_reduce r n hcp)
          exact ⟨u,v + -u,by rw [hr']; exact r250_bezout_lift r n u v he⟩
        · obtain ⟨r,hr⟩ := TreeN.exists_of_le (TreeN.le_of_lt hmn)
          have hr' : n = r+m := hr.trans (TreeN.add_comm m r)
          have hred : TreeN.PathLE (r+m) fuel := by
            apply TreeN.le_of_lt_succ
            rw [← hr']
            have hh : TreeN.PathLT n (n+m) := TreeN.lt_add_of_pos (TreeN.zero_lt_succ a)
            rw [TreeN.add_comm n m] at hh
            exact TreeN.lt_of_lt_of_le hh h
          have hcp : LocalStar.RatNF.CoprimeN (r+m) m := by rw [← hr']; exact r250_coprime_swap m n hc
          obtain ⟨v,u,he⟩ := ih r m hred (r250_coprime_reduce r m hcp)
          have hh : TreeZ.ofN n*v+TreeZ.ofN m*(u + -v) = 𝟙 := by rw [hr']; exact r250_bezout_lift r m v u he
          exact ⟨u + -v,v,(add_comm _ _).trans hh⟩

theorem r250_bezout_nat (a d : TreeN) (h : LocalStar.RatNF.CoprimeN a d) :
    ∃ u v : TreeZ, TreeZ.ofN a*u+TreeZ.ofN d*v = 𝟙 :=
  r250_bezout_bounded (a+d) a d (TreeN.le_refl _) h

theorem r250_bezout_signed (a : TreeZ) (d : TreeN) (h : LocalStar.RatNF.CoprimeN (TreeZ.absN a) d) :
    ∃ u v : TreeZ, a*u+TreeZ.ofN d*v = 𝟙 := by
  cases TreeZ.sign a with
  | zero hz =>
    rw [hz,show TreeZ.absN (𝟘 : TreeZ) = TreeN.zero from rfl] at h
    obtain ⟨u,v,he⟩ := r250_bezout_nat TreeN.zero d h
    exact ⟨u,v,by rw [hz]; exact he⟩
  | pos n hz =>
    rw [hz,TreeZ.absN_ofN] at h
    obtain ⟨u,v,he⟩ := r250_bezout_nat (TreeN.succ n) d h
    exact ⟨u,v,by rw [hz]; exact he⟩
  | neg n hz =>
    rw [hz,TreeZ.absN_neg,TreeZ.absN_ofN] at h
    obtain ⟨u,v,he⟩ := r250_bezout_nat (TreeN.succ n) d h
    exact ⟨-u,v,by rw [hz,neg_mul_neg]; exact he⟩

theorem r250_canonical_bezout (x : QStar) :
    ∃ u v : TreeZ, (LocalStar.RatNF.canonQ x).num*u+TreeZ.ofN (LocalStar.RatNF.canonQ x).den*v = 𝟙 :=
  r250_bezout_signed _ _ (LocalStar.RatNF.canonQ_coprime x)

theorem r250_canonical_cross (x : QStar) :
    TreeQ.ofZ (TreeZ.ofN (LocalStar.RatNF.canonQ x).den)*x = TreeQ.ofZ (LocalStar.RatNF.canonQ x).num := by
  let f := LocalStar.RatNF.canonQ x
  calc
    _ = TreeQ.ofZ (TreeZ.ofN f.den)*TreeQ.ofF f := congrArg (fun y : QStar => TreeQ.ofZ (TreeZ.ofN f.den)*y) (LocalStar.RatNF.ofF_canonQ x).symm
    _ = _ := by
      unfold TreeQ.ofZ
      rw [TreeQ.mul_ofF]
      apply TreeQ.ofF_sound
      change (TreeZ.ofN f.den*f.num)*TreeZ.ofN TreeN.one = f.num*TreeZ.ofN (TreeN.one*f.den)
      rw [TreeN.one_mul,TreeZ.ofN_one,mul_one,mul_comm]

theorem r250_canonical_den_one (x : QStar) (h : (LocalStar.RatNF.canonQ x).den = TreeN.one) :
    x = TreeQ.ofZ (LocalStar.RatNF.canonQ x).num := by
  have he := r250_canonical_cross x
  rw [h,TreeZ.ofN_one] at he
  change (𝟙 : QStar)*x = _ at he
  rw [one_mul] at he
  exact he

end LocalStar.Rootless
