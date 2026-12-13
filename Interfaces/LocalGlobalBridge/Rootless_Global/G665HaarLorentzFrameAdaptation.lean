import Rootless_Global.G664HaarMarkedSignedPrincipalChart

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy PolyId Zorn

def r177RotateFrame (p : OmegaNode TreeN.zero) (F : R175Frame p) (u v : R175Scalar)
    (hu : u*u+v*v=𝟙) : R175Frame p := by
  refine ⟨r169Frame p F.a F.b u v,r169Frame p F.a F.b (-v) u,F.c,F.d,?_,F.cd,?_,?_,?_,?_⟩
  · constructor
    · rw [r169Frame_pair p F.a F.b 𝟙 𝟙 F.ab.1 F.ab.2.1 F.ab.2.2,one_mul,one_mul,hu]
    · constructor
      · rw [r169Frame_pair p F.a F.b 𝟙 𝟙 F.ab.1 F.ab.2.1 F.ab.2.2,one_mul,one_mul,neg_mul_neg,add_comm,hu]
      · rw [r169Frame_pair p F.a F.b 𝟙 𝟙 F.ab.1 F.ab.2.1 F.ab.2.2,one_mul,one_mul,neg_mul,mul_comm v u,neg_add_cancel]
  · rw [r169Frame_pair_left,F.ac,F.bc,mul_zero,mul_zero,zero_add]
  · rw [r169Frame_pair_left,F.ad,F.bd,mul_zero,mul_zero,zero_add]
  · rw [r169Frame_pair_left,F.ac,F.bc,mul_zero,mul_zero,zero_add]
  · rw [r169Frame_pair_left,F.ad,F.bd,mul_zero,mul_zero,zero_add]

def r177RotateCoordinates {K : Type} [Add K] [Mul K] [Neg K] (u v : K) (x : Cliff.V4 K) : Cliff.V4 K :=
  ⟨u*x.y1 + -(v*x.y2),v*x.y1+u*x.y2,x.y3,x.y4⟩

theorem r177RotateEmbed_cert : polyCheck
    (((vv i2*(vv i0*vv i6+vv i1*vv i7)+vv i3*((-vv i1)*vv i6+vv i0*vv i7)))+
      (vv i4*vv i8+vv i5*vv i9))
    (((vv i0*vv i2 + -(vv i1*vv i3))*vv i6+(vv i1*vv i2+vv i0*vv i3)*vv i7)+
      (vv i4*vv i8+vv i5*vv i9))=true := by decide +kernel

theorem r177RotateEmbed (p : OmegaNode TreeN.zero) (F : R175Frame p) (u v : R175Scalar)
    (hu : u*u+v*v=𝟙) (x : R175Coordinates) :
    r175Embed p (r177RotateFrame p F u v hu) x=r175Embed p F (r177RotateCoordinates u v x) := by
  apply omegaHaarCompletion_pair_ext p
  intro V
  rw [omegaHaarCompletion_pair_comm p V (r175Embed p (r177RotateFrame p F u v hu) x),
    omegaHaarCompletion_pair_comm p V (r175Embed p F (r177RotateCoordinates u v x)),
    r175Embed_pair_left,r175Embed_pair_left]
  change (x.y1*omegaHaarCompletion_pair p (r169Frame p F.a F.b u v) V+
    x.y2*omegaHaarCompletion_pair p (r169Frame p F.a F.b (-v) u) V)+
    (x.y3*omegaHaarCompletion_pair p F.c V+x.y4*omegaHaarCompletion_pair p F.d V)=_
  rw [r169Frame_pair_left,r169Frame_pair_left]
  exact polyCheck_sound (lookup [u,v,x.y1,x.y2,x.y3,x.y4,
    omegaHaarCompletion_pair p F.a V,omegaHaarCompletion_pair p F.b V,
    omegaHaarCompletion_pair p F.c V,omegaHaarCompletion_pair p F.d V]) r177RotateEmbed_cert

theorem r177RotateRecover13_cert : Cliff.checkV
    (r177RotateCoordinates (vv i0) (vv i1) ⟨vv i0*vv i2,-(vv i1*vv i2),vv i3,PE.zero⟩)
    ⟨(vv i0*vv i0+vv i1*vv i1)*vv i2,PE.zero,vv i3,PE.zero⟩=true := by decide +kernel

theorem r177RotateRecover13 (u v r s : R175Scalar) (hu : u*u+v*v=𝟙) :
    r177RotateCoordinates u v ⟨u*r,-(v*r),s,𝟘⟩=⟨r,𝟘,s,𝟘⟩ := by
  have h : r177RotateCoordinates u v ⟨u*r,-(v*r),s,𝟘⟩=⟨(u*u+v*v)*r,𝟘,s,𝟘⟩ := by
    have he := Cliff.eqV_of_check (lookup [u,v,r,s]) r177RotateRecover13_cert
    exact he
  rw [h,hu,one_mul]

theorem r177RotateRecover24_cert : Cliff.checkV
    (r177RotateCoordinates (vv i0) (vv i1) ⟨vv i1*vv i2,vv i0*vv i2,PE.zero,vv i3⟩)
    ⟨PE.zero,(vv i0*vv i0+vv i1*vv i1)*vv i2,PE.zero,vv i3⟩=true := by decide +kernel

theorem r177RotateRecover24 (u v r s : R175Scalar) (hu : u*u+v*v=𝟙) :
    r177RotateCoordinates u v ⟨v*r,u*r,𝟘,s⟩=⟨𝟘,r,𝟘,s⟩ := by
  have h : r177RotateCoordinates u v ⟨v*r,u*r,𝟘,s⟩=⟨𝟘,(u*u+v*v)*r,𝟘,s⟩ := by
    have he := Cliff.eqV_of_check (lookup [u,v,r,s]) r177RotateRecover24_cert
    exact he
  rw [h,hu,one_mul]

theorem r177RotateFirstWedge_cert : Cliff.checkB
    (r175Wedge ⟨vv i0,-vv i1,PE.zero,PE.zero⟩ ⟨vv i1,vv i0,PE.zero,PE.zero⟩)
    (Cliff.smulB (vv i0*vv i0+vv i1*vv i1) r175PEE12)=true := by decide +kernel

theorem r177RotateFirstWedge (u v : R175Scalar) (hu : u*u+v*v=𝟙) :
    r175Wedge (⟨u,-v,𝟘,𝟘⟩ : R175Coordinates) ⟨v,u,𝟘,𝟘⟩=r175E12 := by
  have h : r175Wedge (⟨u,-v,𝟘,𝟘⟩ : R175Coordinates) ⟨v,u,𝟘,𝟘⟩=Cliff.smulB (u*u+v*v) r175E12 := by
    have he := Cliff.eqB_of_check (lookup [u,v]) r177RotateFirstWedge_cert
    exact he
  rw [h,hu,r175Scale_one]

theorem r177RotateAction_first (p : OmegaNode TreeN.zero) (F : R175Frame p) (u v : R175Scalar)
    (hu : u*u+v*v=𝟙) (U : R174Vector p) :
    r175BivAction p (r177RotateFrame p F u v hu) r175E12 U=r175BivAction p F r175E12 U := by
  let G := r177RotateFrame p F u v hu
  have h13 := r177RotateRecover13 u v 𝟙 𝟘 hu
  have h24 := r177RotateRecover24 u v 𝟙 𝟘 hu
  rw [mul_one,mul_one] at h13
  rw [mul_one,mul_one] at h24
  calc
    _ = r175SimpleAction p (r175Embed p G ⟨u,-v,𝟘,𝟘⟩) (r175Embed p G ⟨v,u,𝟘,𝟘⟩) U := by
      rw [← r177RotateFirstWedge u v hu,r175SimpleAction_bridge]
    _ = r175SimpleAction p (r175Embed p F ⟨𝟙,𝟘,𝟘,𝟘⟩) (r175Embed p F ⟨𝟘,𝟙,𝟘,𝟘⟩) U := by
      unfold G
      rw [r177RotateEmbed,r177RotateEmbed,h13,h24]
    _ = _ := by rw [← r175FirstWedge,r175SimpleAction_bridge]

theorem r177RotateAction_second (p : OmegaNode TreeN.zero) (F : R175Frame p) (u v r t s w : R175Scalar)
    (hu : u*u+v*v=𝟙) (U : R174Vector p) :
    r175BivAction p (r177RotateFrame p F u v hu) (r175Wedge ⟨u*r,-(v*r),s,𝟘⟩ ⟨v*t,u*t,𝟘,w⟩) U=
      r175BivAction p F (r175Second (r*t) (r*w) (-(s*t)) (s*w)) U := by
  rw [r175SimpleAction_bridge,r177RotateEmbed,r177RotateEmbed,r177RotateRecover13 u v r s hu,
    r177RotateRecover24 u v t w hu,← r175SecondWedge r t s w,r175SimpleAction_bridge]

theorem r177Lorentz_adapted_frame_classification (p : OmegaNode TreeN.zero) (F : R175Frame p)
    (P : R165Endo p) (hP : R165SelfAdjoint p P) (u v r t s w : R175Scalar) (hu : u*u+v*v=𝟙)
    (hr : 𝟘 < r) (ht : 𝟘 < t) (hs : 𝟘 < s) (hw : 𝟘 < w)
    (ha : P (r169Frame p F.a F.b u v)=r169Frame p F.a F.b u v)
    (hb : P (r169Frame p F.a F.b (-v) u)=omegaHaarCompletion_zero p)
    (hc : P F.c=omegaHaarCompletion_zero p) (hd : P F.d=omegaHaarCompletion_zero p) :
    let G := r177RotateFrame p F u v hu
    let L := r177SignBiv r177LorentzSigns r175E12
    let M := r177SignBiv r177LorentzSigns (r175Wedge ⟨u*r,-(v*r),s,𝟘⟩ ⟨v*t,u*t,𝟘,w⟩)
    (∀ U, r177SignedAction p G r177LorentzSigns L U=
      r165ProjectorReflection p P (r175BivAction p F r175E12 U)) ∧
    (∀ U, r177SignedAction p G r177LorentzSigns M U=
      r165ProjectorReflection p P (r175BivAction p F (r175Second (r*t) (r*w) (-(s*t)) (s*w)) U)) ∧
    (∀ B, r177Generated r177LorentzSigns L M B) := by
  dsimp only
  let G := r177RotateFrame p F u v hu
  refine ⟨?_,?_,?_⟩
  · intro U
    rw [r177Lorentz_action_eq p G P hP ha hb hc hd,r177RotateAction_first]
  · intro U
    rw [r177Lorentz_action_eq p G P hP ha hb hc hd,r177RotateAction_second]
  · intro B
    exact r177Lorentz_twistedPair_generates r t s w u v hr ht hs hw hu B

end Rootless
end LocalStar
