import Phase3_0271.D3RealAngle

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeBinary CNNA.PaperEAngle
open CNNA.PaperEWaiting.AngleHolder CNNA.PaperEWaiting.RealAngle
open CNNA.PaperEPrototype.ReturnStep CNNA.PaperELag

namespace CNNA.PaperEWaiting.RealAngleModulus

local notation "F" => TreeR QStar
local notation "Q" => QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
set_option maxRecDepth 2048
set_option maxHeartbeats 50000

def modulus (k : TreeN) : TreeN := s (s (angleMod (s (s k))))

theorem real_angle_modulus (x y : F) (hx : -(𝟙:F)≤x ∧ x≤𝟙)
    (hy : -(𝟙:F)≤y ∧ y≤𝟙) (k : TreeN) (h : RClose x y (eps (modulus k))) :
    RClose (normalizedAngle x) (normalizedAngle y) (eps k) := by
  obtain ⟨c,hc⟩:=exists_rep x
  obtain ⟨d,hd⟩:=exists_rep y
  have hC : clipped c=x := by unfold clipped; rw [hc,clamp_inside _ hx]
  have hD : clipped d=y := by unfold clipped; rw [hd,clamp_inside _ hy]
  have ccon : ConvergesTo (fun n=>ofQ (clip (c.seq n))) x := hC ▸ clip_converges c
  have dcon : ConvergesTo (fun n=>ofQ (clip (d.seq n))) y := hD ▸ clip_converges d
  have acon : ConvergesTo (fun n=>A (qconst (clip (c.seq n)))) (normalizedAngle x) := by
    rw [← hc,normalizedAngle_mk]; exact angle_converges c
  have bcon : ConvergesTo (fun n=>A (qconst (clip (d.seq n)))) (normalizedAngle y) := by
    rw [← hd,normalizedAngle_mk]; exact angle_converges d
  let t:=s (s k)
  let u:=modulus k
  obtain ⟨ci,hci⟩:=ccon u
  obtain ⟨di,hdi⟩:=dcon u
  obtain ⟨ai,hai⟩:=acon t
  obtain ⟨bi,hbi⟩:=bcon t
  let i:=TreeN.maxN ci ai
  let j:=TreeN.maxN di bi
  have hci' : RClose (ofQ (clip (c.seq i))) x (eps u) := hci i (TreeN.le_maxN_left _ _)
  have hdi' : RClose (ofQ (clip (d.seq j))) y (eps u) := hdi j (TreeN.le_maxN_left _ _)
  have hai' : RClose (A (qconst (clip (c.seq i)))) (normalizedAngle x) (eps t) := hai i (TreeN.le_maxN_right _ _)
  have hbi' : RClose (A (qconst (clip (d.seq j)))) (normalizedAngle y) (eps t) := hbi j (TreeN.le_maxN_right _ _)
  have hR := rclose_mono (rclose_trans (rclose_trans hci' h) (rclose_symm hdi')) (three_eps_le (angleMod t))
  have hab:=abs_le_of_rclose_ofQ hR
  have hv : Tiny (eval (qconst (clip (c.seq i)))+ -eval (qconst (clip (d.seq j))))
      (ofQ (eps (angleMod t))) := by
    unfold Tiny
    rw [eval_const,eval_const,← ofQ_neg,← ofQ_neg,← ofQ_add]
    exact ⟨ofQ_le_ofQ (TOField.neg_le_of_abs_le hab),ofQ_le_ofQ (TOField.le_of_abs_le hab)⟩
  have hA := angle_modulus _ _ (clip_inside _) (clip_inside _) t hv
  exact rclose_mono (rclose_trans (rclose_trans (rclose_symm hai') hA) hbi') (three_eps_le k)

theorem real_angle_strict (x y : F) (hx : -(𝟙:F)≤x ∧ x≤𝟙)
    (hy : -(𝟙:F)≤y ∧ y≤𝟙) (h : x<y) : normalizedAngle y<normalizedAngle x := by
  obtain ⟨q,hq,hq'⟩:=TreeR.exists_rat_between h
  have hqI : Inside (qconst q) := by
    unfold Inside
    rw [eval_const]
    exact ⟨TreeR.le_trans hx.1 (TreeR.le_of_lt hq),TreeR.le_trans (TreeR.le_of_lt hq') hy.2⟩
  have hx' : x<eval (qconst q) := by rwa [eval_const]
  have hy' : eval (qconst q)<y := by rwa [eval_const]
  exact TreeR.lt_trans ((angle_strict_inside y hy _ hqI).1 hy') ((angle_strict_inside x hx _ hqI).2 hx')

theorem angle_strict_reflect (x y : F) (hx : -(𝟙:F)≤x ∧ x≤𝟙)
    (hy : -(𝟙:F)≤y ∧ y≤𝟙) (h : normalizedAngle y<normalizedAngle x) : x<y := by
  obtain ⟨q,hq,hq'⟩ := TreeR.exists_rat_between (CNNA.PaperELag.gap_pos h)
  have hq0 : 𝟘<q := by
    rcases TOField.lt_or_le 𝟘 q with u|u
    · exact u
    · have v:=ofQ_le_ofQ u
      rw [ofQ_zero] at v
      exact False.elim (TreeR.not_lt_of_le v hq)
  obtain ⟨k,hk⟩:= exists_eps_lt hq0
  have hgap := TreeR.add_lt_add_right (normalizedAngle y) (TreeR.lt_trans (ofQ_lt_ofQ hk) hq')
  rw [add_comm (ofQ (eps k)),add_assoc,neg_add_cancel,add_zero] at hgap
  let e : F:=ofQ (eps (modulus k))
  have he : 𝟘<e := by unfold e; rw [← ofQ_zero]; exact ofQ_lt_ofQ (eps_pos _)
  have hplus := TreeR.add_lt_add_right x he
  rw [zero_add,add_comm e x] at hplus
  have hminus := TreeR.add_lt_add_right x (show -e<𝟘 from by
    have z:=TreeR.add_lt_add_right (-e) he
    rwa [zero_add,add_neg_cancel] at z)
  rw [zero_add,add_comm (-e) x] at hminus
  rcases TreeR.lt_cotrans y hplus with hyx|hyx
  · exact hyx
  · rcases TreeR.lt_cotrans y hminus with hxy|hxy
    · have h1 := TreeR.add_le_add_right e (TreeR.le_of_lt hxy)
      rw [add_assoc,neg_add_cancel,add_zero] at h1
      have hc : RClose x y (eps (modulus k)) := ⟨h1,TreeR.le_of_lt hyx⟩
      exact False.elim (TreeR.not_lt_of_le (real_angle_modulus x y hx hy k hc).1 hgap)
    · exact False.elim (TreeR.not_lt_of_le (TreeR.le_of_lt (real_angle_strict y x hy hx hxy)) h)

theorem angle_strict_iff (x y : F) (hx : -(𝟙:F)≤x ∧ x≤𝟙)
    (hy : -(𝟙:F)≤y ∧ y≤𝟙) :
    normalizedAngle y<normalizedAngle x ↔ x<y :=
    ⟨angle_strict_reflect x y hx hy,real_angle_strict x y hx hy⟩

end CNNA.PaperEWaiting.RealAngleModulus
