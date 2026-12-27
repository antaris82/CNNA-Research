import Phase3_0271.D3LowerCrossMargin
import Phase3_0271.D3NativePointDensity

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperETemporal CNNA.PaperELag CNNA.PaperEWaiting
open CNNA.PaperEWaiting.DoseProfile CNNA.PaperEWaiting.EarlyBox CNNA.PaperEPrototype.ReturnStep
open CNNA.PaperEWaiting.PhaseLipschitz CNNA.PaperEWaiting.ActualIntervals CNNA.PaperEWaiting.LowerCrossMargin
open CNNA.PaperEWaiting.PhaseParameter CNNA.PaperEAngle CNNA.PaperEWaiting.EarlyLocal

open CNNA.PaperEWaiting.ActualCross CNNA.PaperEWaiting.ContactCross CNNA.PaperEWaiting.Transverse
namespace CNNA.PaperEWaiting.ProfilePhaseLipschitz
local notation "F" => TreeR QStar
local notation "Q" => QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
set_option maxRecDepth 4096
set_option maxHeartbeats 200000
private theorem bounded (x : F) : ∃ b : F, 𝟘 < b ∧ Tiny x b := by
  obtain ⟨n,h1,h2⟩ := TreeR.archimedean_abs x
  let B : F := 𝟙+TreeR.natR n
  have hp : 𝟘 < B := TreeR.lt_of_lt_of_le TreeR.zero_lt_one (by
    have h := TreeR.add_le_add_left (𝟙:F) (CNNA.PaperECompletion.num_nonneg n)
    rwa [add_zero] at h)
  have hB : TreeR.natR n ≤ B := by
    have h := TreeR.add_le_add_right (TreeR.natR n) (TreeR.le_of_lt (TreeR.zero_lt_one (K:=QStar)))
    rwa [zero_add] at h
  exact ⟨B,hp,(show Tiny x (TreeR.natR n) from ⟨TreeR.le_of_lt h2,TreeR.le_of_lt h1⟩).widen hB⟩


theorem profile_lip (i : Bool) (p f : Q) : ∃ T : F, 𝟘<T ∧
    ∀ x y X Y δ : F, Tiny (x+ -X) δ → Tiny (y+ -Y) δ →
      Tiny (profile i p f x y+ -profile i p f X Y) (T*δ) := by
  obtain ⟨a,ha,hA⟩:=bounded (cA i)
  obtain ⟨b,hb,hB⟩:=bounded (cB i f)
  refine ⟨a+b,TreeR.lt_trans ha (above hb),?_⟩
  intro x y X Y δ hx hy
  have h:=(tiny_product hA hx).plus (tiny_product hB hy)
  rw [← right_distrib] at h
  have e : profile i p f x y+ -profile i p f X Y = cA i*(x+ -X)+cB i f*(y+ -Y) := by
    unfold profile signal
    let A := PE.var o
    let B := PE.var (s o)
    let C := PE.var (s (s o))
    let Xv := PE.var (s (s (s o)))
    let Yv := PE.var (s (s (s (s o))))
    let Xr := PE.var (s (s (s (s (s o)))))
    let Yr := PE.var (s (s (s (s (s (s o))))))
    exact polyCheck_sound (lookup [cA i,cB i f,center i (halfQ*(p+f)),x,y,X,Y]) (show polyCheck
      (C+(A*Xv+B*Yv)+ -(C+(A*Xr+B*Yr))) (A*(Xv+ -Xr)+B*(Yv+ -Yr))=true from by decide +kernel)
  rwa [← e] at h


theorem joint_profile_lip (j : Child (r248Arity o)) (i e : Bool) :
    ∃ T : F, 𝟘<T ∧ ∀ k l : TreeN, ∀ δ : F, 𝟘≤δ → δ<ofQ quarterQ →
      Tiny (D l+ -D k) δ →
      Tiny (preValue i e (phaseX l) (phaseY l)+ -(preValue i e (phaseX k) (phaseY k))) (T*δ) ∧
      Tiny (postValue i e (phaseX l) (phaseY l)+ -(postValue i e (phaseX k) (phaseY k))) (T*δ) := by
  obtain ⟨M,hM,hl⟩:=phase_lipschitz j
  obtain ⟨a,ha,hA⟩:=profile_lip i (parity (contactParity i e)) (preFrac e)
  obtain ⟨b,hb,hB⟩:=profile_lip i (parity (contactParity i e)) (share e)
  have hab:=TreeR.lt_trans ha (above hb)
  refine ⟨(a+b)*M,TreeR.mul_pos hab hM,?_⟩
  intro k l δ hd hq ht
  obtain ⟨hx,hy⟩:=hl k l δ hd hq ht
  have h1:=hA _ _ _ _ _ hx hy
  have h2:=hB _ _ _ _ _ hx hy
  have hδ:=TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hM) hd
  rw [mul_zero] at hδ
  have ha':=TreeR.mul_le_mul_of_nonneg_left hδ (TreeR.le_of_lt (above (x:=a) hb))
  have hb':=TreeR.mul_le_mul_of_nonneg_left hδ (TreeR.le_of_lt (show b<a+b from by rw [add_comm]; exact above ha))
  rw [mul_comm (M*δ) a,mul_comm (M*δ) (a+b),← mul_assoc (a+b) M δ] at ha'
  rw [mul_comm (M*δ) b,mul_comm (M*δ) (a+b),← mul_assoc (a+b) M δ] at hb'
  exact ⟨h1.widen ha',h2.widen hb'⟩

end CNNA.PaperEWaiting.ProfilePhaseLipschitz
