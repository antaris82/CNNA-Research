import D3FiniteReturn
import D3ProfilePhaseLipschitz
import D3LateHit

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperETemporal CNNA.PaperELimit
open CNNA.PaperELag CNNA.PaperEWaiting CNNA.PaperEWaiting.FiniteReturn
open CNNA.PaperEWaiting.DoseProfile CNNA.PaperEWaiting.ActualIntervals
open CNNA.PaperEWaiting.NativeTurnMetric CNNA.PaperEWaiting.EarlyLocal
open CNNA.PaperEWaiting.Crossing CNNA.PaperEWaiting.Transverse CNNA.PaperEWaiting.ContactCross
open CNNA.PaperEWaiting.CrossIncrement CNNA.PaperEWaiting.ProfilePhaseLipschitz
open CNNA.PaperEWaiting.Schedule CNNA.PaperEPrototype.ReturnStep

namespace CNNA.PaperEWaiting.NearEvenReturn

local notation "F" => TreeR QStar
local notation "Q" => QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "L" => TreeN.PathLE
local notation "T" => TreeN.PathLT
local notation "num" => (TreeR.natR : TreeN → F)
local notation "child" => Child (r248Arity o)
local notation "S" => r162SqrtSevenReal
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

theorem phase_zero : phaseX o=𝟙 ∧ phaseY o=𝟘 := by
  constructor
  · change ofQ (𝟙:Q)=𝟙
    exact ofQ_one
  · change ofQ (𝟘:Q)*S=𝟘
    rw [ofQ_zero,zero_mul]

theorem back_step (j : child) (k : TreeN) :
    phaseX k = phaseX (s k)*phaseX u+phaseY (s k)*phaseY u ∧
    phaseY k = phaseY (s k)*phaseX u+ -(phaseX (s k)*phaseY u) := by
  have h:=rotation_shift k u
  rw [TreeN.add_one] at h
  rw [h.1,h.2]
  unfold rotX rotY
  let A:=PE.var o
  let B:=PE.var (s o)
  let C:=PE.var (s (s o))
  let D:=PE.var (s (s (s o)))
  let vals:List F := [phaseX k,phaseY k,phaseX u,phaseY u]
  have e:=polyCheck_sound (lookup vals) (show polyCheck
    ((C*A+ -(D*B))*C+(D*A+C*B)*D) (A*(C*C+D*D))=true from by decide +kernel)
  have f:=polyCheck_sound (lookup vals) (show polyCheck
    ((D*A+C*B)*C+ -((C*A+ -(D*B))*D)) (B*(C*C+D*D))=true from by decide +kernel)
  change _=phaseX k*(phaseX u*phaseX u+phaseY u*phaseY u) at e
  change _=phaseY k*(phaseX u*phaseX u+phaseY u*phaseY u) at f
  rw [phase_unit_actual j u,mul_one] at e f
  exact ⟨e.symm,f.symm⟩

private theorem unit_coords (j : child) (k : TreeN) : Tiny (phaseX k) 𝟙 ∧ Tiny (phaseY k) 𝟙 := by
  obtain ⟨a,b,c,d⟩:=CNNA.PaperFNativeSampling.unit_coord_bounds (phaseX k,phaseY k) (phase_unit_actual j k)
  have b':=TreeR.neg_le_neg b
  have d':=TreeR.neg_le_neg d
  rw [neg_neg] at b' d'
  exact ⟨⟨b',a⟩,⟨d',c⟩⟩

theorem backward_close (j : child) (k : TreeN) (δ : F)
    (hx : Tiny (phaseX (s k)+ -𝟙) δ) (hy : Tiny (phaseY (s k)) δ) :
    Tiny (phaseX k+ -phaseX u) (δ+δ) ∧ Tiny (phaseY k+phaseY u) (δ+δ) := by
  obtain ⟨a,b⟩:=unit_coords j u
  have h1:=(hx.times a).plus (hy.times b)
  have h2:=(hy.times a).minus (hx.times b)
  rw [(back_step j k).1,(back_step j k).2]
  let X:=PE.var o
  let Y:=PE.var (s o)
  let A:=PE.var (s (s o))
  let B:=PE.var (s (s (s o)))
  let U:=PE.one
  let vals:List F := [phaseX (s k),phaseY (s k),phaseX u,phaseY u]
  have h:=polyCheck_sound (lookup vals) (show polyCheck
    ((X*A+Y*B)+ -A) ((X+ -U)*A+Y*B)=true from by decide +kernel)
  have h':=polyCheck_sound (lookup vals) (show polyCheck
    ((Y*A+ -(X*B))+B) (Y*A+ -((X+ -U)*B))=true from by decide +kernel)
  change phaseX (s k)*phaseX u+phaseY (s k)*phaseY u+ -phaseX u =
    (phaseX (s k)+ -𝟙)*phaseX u+phaseY (s k)*phaseY u at h
  change phaseY (s k)*phaseX u+ -(phaseX (s k)*phaseY u)+phaseY u =
    phaseY (s k)*phaseX u+ -((phaseX (s k)+ -𝟙)*phaseY u) at h'
  exact ⟨h.symm ▸ h1,h'.symm ▸ h2⟩

private theorem qcross (i : Bool) : offset i * C u + -(sign i quarterQ * Y u) = offset i := by
  have a : C u = phaseC*phaseC + -(r162SevenQ*quarterQ*quarterQ) := by
    unfold C
    have h:= (CNNA.PaperECarry.phase_add u u).1
    have e : CNNA.PaperECarry.abscissa u=phaseC := by
      change phaseC*𝟙 + -(quarterQ*r162SevenQ*𝟘)=phaseC
      rw [mul_one,mul_zero,neg_zero,add_zero]
    have f : CNNA.PaperELagCoding.ordinate u=quarterQ := by
      change quarterQ*𝟙+phaseC*𝟘=quarterQ
      rw [mul_one,mul_zero,add_zero]
    rw [e,f] at h
    exact h
  have b : Y u = (𝟙+𝟙)*(phaseC*quarterQ) := by
    unfold Y
    have h:= CNNA.PaperECarry.doubled u
    have e : CNNA.PaperECarry.abscissa u=phaseC := by
      change phaseC*𝟙 + -(quarterQ*r162SevenQ*𝟘)=phaseC
      rw [mul_one,mul_zero,neg_zero,add_zero]
    have f : CNNA.PaperELagCoding.ordinate u=quarterQ := by
      change quarterQ*𝟙+phaseC*𝟘=quarterQ
      rw [mul_one,mul_zero,add_zero]
    rw [e,f] at h
    exact h
  have norm:=phase_coeff_norm
  have a' : C u=𝟙 + -((𝟙+𝟙)*(r162SevenQ*quarterQ*quarterQ)) := by
    rw [a]
    have n:=congrArg (fun z : Q => z + -(quarterQ*quarterQ*r162SevenQ)) norm
    rw [add_assoc,add_neg_cancel,add_zero] at n
    rw [n,mul_comm (quarterQ*quarterQ) r162SevenQ,← mul_assoc,add_assoc,← neg_add,← right_distrib]
    rw [right_distrib (𝟙:Q) 𝟙 _,one_mul,right_distrib]
  have c : offset false * r162SevenQ = -phaseC := by
    unfold offset sevenInv phaseC
    rw [ite_eq_right (by decide : ¬ false = true),mul_assoc,inv_mul_cancel' (LocalStar.ne_zero_of_pos r162SevenQ_pos),mul_one,neg_neg]
  rw [a',b]
  let A:=PE.var o
  let Cc:=PE.var (s o)
  let Tt:=PE.var (s (s o))
  let W:=PE.var (s (s (s o)))
  let U:=PE.one
  have elim : offset false*(𝟙 + -((𝟙+𝟙)*(r162SevenQ*quarterQ*quarterQ))) +
      -(quarterQ*((𝟙+𝟙)*(phaseC*quarterQ))) = offset false + -((𝟙+𝟙)*(offset false*r162SevenQ+phaseC)*(quarterQ*quarterQ)) :=
    polyCheck_sound (lookup [offset false,phaseC,quarterQ,r162SevenQ]) (show polyCheck
      (A*(U + -((U+U)*(W*Tt*Tt))) + -(Tt*((U+U)*(Cc*Tt))))
      (A + -((U+U)*(A*W+Cc)*(Tt*Tt)))=true from by decide +kernel)
  rw [c,neg_add_cancel,mul_zero,zero_mul,neg_zero,add_zero] at elim
  cases i
  · exact elim
  · have e : offset true= -offset false := rfl
    rw [e,show sign true quarterQ= -quarterQ from rfl,neg_mul,neg_mul,neg_neg]
    have h:=congrArg Neg.neg elim
    rw [neg_add,neg_neg] at h
    exact h

theorem return_cross (i : Bool) : profile i 𝟙 𝟙 (phaseX u) (-phaseY u)=𝟙 := by
  have e : halfQ*((𝟙:Q)+𝟙)=𝟙 := by rw [left_distrib,mul_one,half_double]
  have q:=qcross i
  unfold profile center Transverse.signal cA cB phaseX phaseY
  have h : halfQ*(𝟙:Q)+ -quarterQ=quarterQ := by
    rw [mul_one,← quarter_double,add_assoc,add_neg_cancel,add_zero]
  rw [e,ofQ_one,h]
  have a := congrArg (fun x : Q => ofQ x * S) q
  rw [ofQ_add,ofQ_neg,ofQ_mul,ofQ_mul,right_distrib,neg_mul] at a
  have b: ofQ (offset i)*S*ofQ (C u)+ofQ (sign i quarterQ)*(-(ofQ (Y u)*S))=ofQ (offset i)*S := by
    rw [mul_comm (ofQ (offset i)) S,mul_assoc S,mul_comm S,
      mul_neg,← mul_assoc]
    rw [mul_comm S]
    exact a
  rw [b,add_assoc,neg_add_cancel,add_zero]

theorem return_margin (j : child) (i : Bool) :
    ∃ m : F, 𝟘<m ∧ profile i 𝟙 earlyQ (phaseX u) (-phaseY u)+m=𝟙 := by
  have hn:phaseX u*phaseX u+(-phaseY u)*(-phaseY u)=𝟙 := by
    rw [neg_mul_neg]
    exact phase_unit_actual j u
  have hc:=return_cross i
  have hw:=crossing_weight i 𝟙 (halfQ*(𝟙+𝟙)) 𝟙 (phaseX u) (-phaseY u) hn
    (by rw [ofQ_one]; exact hc)
  let m:=ofQ lateQ*unitWeight i (-phaseY u)
  have hm:=ofQ_lt_ofQ splitQ_pos.2
  rw [ofQ_zero] at hm
  have e:=profile_increment i 𝟙 𝟙 earlyQ (phaseX u) (-phaseY u)
  have eq : (𝟙:Q)+ -earlyQ=lateQ := by
    rw [← splitQ,add_right_comm,add_neg_cancel,zero_add]
  rw [hc,eq] at e
  have z := congrArg (fun x : F => x+profile i 𝟙 earlyQ (phaseX u) (-phaseY u)) e
  rw [add_assoc,neg_add_cancel,add_zero] at z
  exact ⟨m,TreeR.mul_pos hm hw.1,by rw [add_comm]; exact z.symm⟩


theorem profile_constants (j : child) (i : Bool) :
    ∃ T₀ m : F, 𝟘<T₀ ∧ 𝟘<m ∧ ∀ k : TreeN, ∀ d : F,
    𝟘≤d → Tiny (phaseX k+ -phaseX u) d → Tiny (phaseY k+phaseY u) d →
    Tiny (profile i 𝟙 𝟙 (phaseX k) (phaseY k)+ -𝟙) (T₀*d) ∧
    profile i 𝟙 earlyQ (phaseX k) (phaseY k) + m ≤ 𝟙+T₀*d := by
  obtain ⟨a,ha,ha'⟩:=profile_lip i 𝟙 𝟙
  obtain ⟨b,hb,hb'⟩:=profile_lip i 𝟙 earlyQ
  obtain ⟨m,hm,hme⟩:=return_margin j i
  refine ⟨a+b,m,TreeR.lt_trans ha (above hb),hm,?_⟩
  intro k d hd hx hy
  have hy' : Tiny (phaseY k+ -(-phaseY u)) d := by rw [neg_neg]; exact hy
  have hA:=ha' _ _ _ _ d hx hy'
  have hB:=hb' _ _ _ _ d hx hy'
  have l1:=TreeR.mul_le_mul_of_nonneg_left hd (TreeR.le_of_lt (above (x:=a) hb))
  have l2:=TreeR.mul_le_mul_of_nonneg_left hd (TreeR.le_of_lt (show b<a+b from by rw [add_comm]; exact above ha))
  rw [mul_comm d a,mul_comm d (a+b)] at l1
  rw [mul_comm d b,mul_comm d (a+b)] at l2
  rw [return_cross] at hA
  have hB' := (from_small hB).1
  have hB'' := TreeR.add_le_add_right m hB'
  rw [add_right_comm, hme] at hB''
  exact ⟨hA.widen l1,TreeR.le_trans hB'' (TreeR.add_le_add_left 𝟙 l2)⟩

private theorem num_next (n : TreeN) : num (s n)=num n+𝟙 := by
  rw [← TreeN.add_one,TreeR.natR_add,TreeR.natR_one]

theorem uniform_near_even (j : child) :
    ∃ C₀ m : F, 𝟘<C₀ ∧ 𝟘<m ∧ ∀ t : TreeN, ∀ d : F,
      𝟘<d → (C₀*d+C₀*d)+(C₀*d+C₀*d)≤m →
      Tiny (phaseX (s (t+t))+ -phaseX u) d →
      Tiny (phaseY (s (t+t))+phaseY u) d →
      NearEven (s (t+t)) (s t) (C₀*d+C₀*d) := by
  obtain ⟨a,m,ha,hm,hA⟩:=profile_constants j false
  obtain ⟨b,n,hb,hn,hB⟩:=profile_constants j true
  obtain ⟨δ,hδ,hδm,hδn⟩:=smaller hm hn
  let C₀:=a+b
  refine ⟨C₀,δ,TreeR.lt_trans ha (above hb),hδ,?_⟩
  intro t d hd hsmall hx hy
  let k:=s (t+t)
  let z:=C₀*d
  have hz : 𝟘<z := TreeR.mul_pos (TreeR.lt_trans ha (above hb)) hd
  have h4 : z+z+(z+z)≤δ:=hsmall
  have hA' := hA k d (TreeR.le_of_lt hd) hx hy
  have hB' := hB k d (TreeR.le_of_lt hd) hx hy
  have l1:=TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hd) (TreeR.le_of_lt (above (x:=a) hb))
  have l2:=TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hd) (TreeR.le_of_lt (show b<a+b from by rw [add_comm]; exact above ha))
  change 𝟘<d at hd
  rw [mul_comm d a,mul_comm d (a+b)] at l1
  rw [mul_comm d b,mul_comm d (a+b)] at l2
  have hpair : ∀ i : Bool, Tiny (profile i 𝟙 𝟙 (phaseX k) (phaseY k)+ -𝟙) z ∧
      profile i 𝟙 earlyQ (phaseX k) (phaseY k)+δ≤𝟙+z := by
    intro i
    cases i
    · exact ⟨hA'.1.widen l1,TreeR.le_trans (TreeR.add_le_add_left _ (TreeR.le_of_lt hδm))
        (TreeR.le_trans hA'.2 (TreeR.add_le_add_left 𝟙 l1))⟩
    · exact ⟨hB'.1.widen l2,TreeR.le_trans (TreeR.add_le_add_left _ (TreeR.le_of_lt hδn))
        (TreeR.le_trans hB'.2 (TreeR.add_le_add_left 𝟙 l2))⟩
  constructor
  · rw [TreeN.succ_add,TreeN.add_succ]
  · intro i
    have hf:=parity_contact j i true false t
    have he:=parity_contact j i true true t
    change eval (input i false k)=num t+profile i 𝟙 𝟙 (phaseX k) (phaseY k) at hf
    change eval (input i true k)=num t+profile i 𝟙 earlyQ (phaseX k) (phaseY k) at he
    obtain ⟨hF,hE⟩:=hpair i
    obtain ⟨hFhi,hFlo⟩:=from_small hF
    change eval (input i false k)<num (s t)+(z+z) ∧
      eval (input i true k)+(z+z)≤eval (input i false k)
    rw [hf,he,num_next,add_assoc]
    have hb : (𝟙:F)+z<𝟙+(z+z) := by
      have h:=TreeR.add_lt_add_right (𝟙:F) (above (x:=z) hz)
      rwa [add_comm z 𝟙,add_comm (z+z) 𝟙] at h
    have hh:=TreeR.add_lt_add_right (num t) (TreeR.lt_of_le_of_lt hFhi hb)
    rw [add_comm (profile i 𝟙 𝟙 (phaseX k) (phaseY k)),add_comm (𝟙+(z+z))] at hh
    refine ⟨hh,?_⟩
    have hEδ : profile i 𝟙 earlyQ (phaseX k) (phaseY k)+(z+z+(z+z))≤𝟙+z :=
      TreeR.le_trans (TreeR.add_le_add_left _ h4) hE
    have hE' : profile i 𝟙 earlyQ (phaseX k) (phaseY k)+(z+z)+z≤𝟙 := by
      apply remove_r (z:=z)
      rw [add_assoc,add_assoc]
      exact hEδ
    rw [add_assoc]
    apply TreeR.add_le_add_left
    apply remove_r (z:=z)
    exact TreeR.le_trans hE' hFlo

end CNNA.PaperEWaiting.NearEvenReturn
