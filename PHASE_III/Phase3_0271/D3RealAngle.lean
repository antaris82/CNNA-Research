import Phase3_0271.D3AngleHolder
import Phase3_0271.D3AngleStrict
import LocalStar.ScalarStrength

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeBinary CNNA.PaperEAngle CNNA.PaperEWaiting.AngleHolder
open CNNA.PaperEWaiting.AngleStrict CNNA.PaperEWaiting.AngleDefect CNNA.PaperELag CNNA.PaperEPrototype.ReturnStep

namespace CNNA.PaperEWaiting.RealAngle

local notation "F" => TreeR QStar
local notation "Q" => QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

def clip (v : Q) : Q := Scalar.clampQ (-𝟙) 𝟙 v

private theorem clip_range (v : Q) : -𝟙≤clip v ∧ clip v≤𝟙 := by
  have hn : -(𝟙:Q)≤𝟙 := TOField.le_trans
    (by rw [← neg_zero]; exact TOField.neg_le_neg (TOField.le_of_lt TOField.zero_lt_one))
    (TOField.le_of_lt TOField.zero_lt_one)
  exact ⟨Scalar.clampQ_ge hn v,Scalar.clampQ_le hn v⟩

theorem clip_inside (v : Q) : Inside (qconst (clip v)) := by
  unfold Inside
  rw [eval_const,← ofQ_one,← ofQ_neg]
  exact ⟨ofQ_le_ofQ (clip_range v).1,ofQ_le_ofQ (clip_range v).2⟩

private theorem clip_le_abs (v w : Q) : clip v≤clip w+abs (v+ -w) := by
  apply Scalar.clampQ_le_add_abs
  exact TOField.le_trans
    (by rw [← neg_zero]; exact TOField.neg_le_neg (TOField.le_of_lt TOField.zero_lt_one))
    (TOField.le_of_lt TOField.zero_lt_one)

theorem clip_mod (c : CSeq Q) : IsModulus (fun n => clip (c.seq n)) c.mod := by
  intro k i j hi hj
  apply TOField.abs_le_of
  · have h := TOField.le_trans (clip_le_abs (c.seq j) (c.seq i))
      (TOField.add_le_add_left _ (c.isMod k j i hj hi))
    have z := TOField.add_le_add_right (-clip (c.seq i)) h
    rw [add_right_comm,add_neg_cancel,zero_add] at z
    have t := TOField.neg_le_neg z
    rwa [neg_add,neg_neg,add_comm] at t
  · have h := TOField.le_trans (clip_le_abs (c.seq i) (c.seq j))
      (TOField.add_le_add_left _ (c.isMod k i j hi hj))
    have z := TOField.add_le_add_right (-clip (c.seq j)) h
    rwa [add_right_comm,add_neg_cancel,zero_add] at z

def tower (c : CSeq Q) : TrackedCauchyTower Q where
  r i := name (qconst (clip (c.seq i)))
  ν k := c.mod (angleMod k)
  cauchy k i j hi hj := by
    have hm := clip_mod c (angleMod k) i j hi hj
    have h := And.intro (TOField.neg_le_of_abs_le hm) (TOField.le_of_abs_le hm)
    have hv : Tiny (eval (qconst (clip (c.seq i)))+ -eval (qconst (clip (c.seq j))))
      (ofQ (eps (angleMod k))) := by
      unfold Tiny
      rw [eval_const,eval_const,← ofQ_neg,← ofQ_neg,← ofQ_add]
      exact ⟨ofQ_le_ofQ h.1,ofQ_le_ofQ h.2⟩
    exact (angle_modulus _ _ (clip_inside _) (clip_inside _) k hv).1

def angle (c : CSeq Q) : F := (tower c).limit

theorem angle_converges (c : CSeq Q) : ConvergesTo
    (fun n => A (qconst (clip (c.seq n)))) (angle c) := (tower c).tower_converges

theorem angle_range (c : CSeq Q) : 𝟘≤angle c ∧ angle c≤𝟙 := by
  constructor <;> apply TreeR.le_of_forall_le_add_eps <;> intro k
  · obtain ⟨n,hn⟩ := angle_converges c k
    exact TreeR.le_trans (CNNA.PaperEAngle.range _).1 (hn n (TreeN.le_refl _)).1
  · obtain ⟨n,hn⟩ := angle_converges c k
    exact TreeR.le_trans (hn n (TreeN.le_refl _)).2
      (TreeR.add_le_add_right _ (CNNA.PaperEAngle.range _).2)

private theorem clip_order : -(𝟙:Q)≤𝟙 := TOField.le_trans
    (by rw [← neg_zero]; exact TOField.neg_le_neg (TOField.le_of_lt TOField.zero_lt_one))
    (TOField.le_of_lt TOField.zero_lt_one)

def clipped (c : CSeq Q) : F := Scalar.clampR clip_order (mkR c)

theorem clip_converges (c : CSeq Q) : ConvergesTo
    (fun n => ofQ (clip (c.seq n))) (clipped c) := ofQ_seq_converges (Scalar.clampSeq clip_order c)

private theorem eventual_le_of_limit {f : TreeN→F} {a z : F} (hf : ConvergesTo f a)
    (h : a<z) : ∃ n : TreeN, ∀ i, TreeN.PathLE n i → f i≤z := by
  obtain ⟨q,hq,hqz⟩ := TreeR.exists_rat_between (CNNA.PaperELag.gap_pos h)
  have hq0 : 𝟘<q := by
    rcases TOField.lt_or_le 𝟘 q with t|t
    · exact t
    · have v := ofQ_le_ofQ t
      rw [ofQ_zero] at v
      exact False.elim (TreeR.not_lt_of_le v hq)
  obtain ⟨k,hk⟩ := exists_eps_lt hq0
  have he := TreeR.add_lt_add_right a (TreeR.lt_trans (ofQ_lt_ofQ hk) hqz)
  rw [add_comm (ofQ (eps k)),add_assoc,neg_add_cancel,add_zero] at he
  obtain ⟨n,hn⟩ := hf k
  exact ⟨n,fun i hi => TreeR.le_trans (hn i hi).1 (TreeR.le_of_lt he)⟩

private theorem eventual_ge_of_limit {f : TreeN→F} {a z : F} (hf : ConvergesTo f a)
    (h : z<a) : ∃ n : TreeN, ∀ i, TreeN.PathLE n i → z≤f i := by
  obtain ⟨q,hq,hqz⟩ := TreeR.exists_rat_between (CNNA.PaperELag.gap_pos h)
  have hq0 : 𝟘<q := by
    rcases TOField.lt_or_le 𝟘 q with t|t
    · exact t
    · have v := ofQ_le_ofQ t
      rw [ofQ_zero] at v
      exact False.elim (TreeR.not_lt_of_le v hq)
  obtain ⟨k,hk⟩ := exists_eps_lt hq0
  have he := TreeR.add_lt_add_right z (TreeR.lt_trans (ofQ_lt_ofQ hk) hqz)
  rw [add_comm (ofQ (eps k)),add_assoc,neg_add_cancel,add_zero] at he
  obtain ⟨n,hn⟩ := hf k
  refine ⟨n,fun i hi => ?_⟩
  have hb := TreeR.le_trans (TreeR.le_of_lt he) (hn i hi).2
  have u := TreeR.add_le_add_right (-ofQ (eps k)) hb
  rwa [add_assoc,add_neg_cancel,add_zero,add_assoc,add_neg_cancel,add_zero] at u

private theorem limit_le_of_eventual {f : TreeN→F} {a z : F}
    (hf : ConvergesTo f a) (n : TreeN) (h : ∀ i, TreeN.PathLE n i → f i≤z) : a≤z := by
  apply TreeR.le_of_forall_le_add_eps
  intro k
  obtain ⟨m,hm⟩ := hf k
  let j := TreeN.maxN n m
  exact TreeR.le_trans (hm j (TreeN.le_maxN_right _ _)).2
    (TreeR.add_le_add_right _ (h j (TreeN.le_maxN_left _ _)))

private theorem le_limit_of_eventual {f : TreeN→F} {a z : F}
    (hf : ConvergesTo f a) (n : TreeN) (h : ∀ i, TreeN.PathLE n i → z≤f i) : z≤a := by
  apply TreeR.le_of_forall_le_add_eps
  intro k
  obtain ⟨m,hm⟩ := hf k
  let j := TreeN.maxN n m
  exact TreeR.le_trans (h j (TreeN.le_maxN_left _ _)) (hm j (TreeN.le_maxN_right _ _)).1

theorem clipped_range (c : CSeq Q) : -(𝟙:F)≤clipped c ∧ clipped c≤𝟙 := by
  unfold clipped
  rw [← ofQ_one,← ofQ_neg]
  exact ⟨Scalar.ofQ_le_clampR clip_order _,Scalar.clampR_le_ofQ clip_order _⟩

theorem angle_strict_order (c : CSeq Q) (v : Quad) (hv : Inside v) :
    (eval v<clipped c → angle c<A v) ∧ (clipped c<eval v → A v<angle c) := by
  constructor
  · intro h
    obtain ⟨q,hq,hq'⟩ := TreeR.exists_rat_between h
    have hqI : Inside (qconst q) := by
      unfold Inside
      rw [eval_const]
      exact ⟨TreeR.le_trans hv.1 (TreeR.le_of_lt hq),
         TreeR.le_trans (TreeR.le_of_lt hq') (clipped_range c).2⟩
    obtain ⟨n,hn⟩ := eventual_ge_of_limit (clip_converges c) hq'
    have ha := limit_le_of_eventual (angle_converges c) n (fun i hi =>
      CNNA.PaperEAngle.antitone _ _ (by rw [eval_const,eval_const]; exact hn i hi))
    exact TreeR.lt_of_le_of_lt ha (strict_antitone v (qconst q) hv hqI (by rw [eval_const]; exact hq))
  · intro h
    obtain ⟨q,hq,hq'⟩ := TreeR.exists_rat_between h
    have hqI : Inside (qconst q) := by
      unfold Inside
      rw [eval_const]
      exact ⟨TreeR.le_trans (clipped_range c).1 (TreeR.le_of_lt hq),
         TreeR.le_trans (TreeR.le_of_lt hq') hv.2⟩
    obtain ⟨n,hn⟩ := eventual_le_of_limit (clip_converges c) hq
    have ha := le_limit_of_eventual (angle_converges c) n (fun i hi =>
      CNNA.PaperEAngle.antitone _ _ (by rw [eval_const,eval_const]; exact hn i hi))
    exact TreeR.lt_of_lt_of_le (strict_antitone (qconst q) v hqI hv (by rw [eval_const]; exact hq')) ha

private theorem angle_compare (c d : CSeq Q) (h : SeqEquiv c.seq d.seq) : angle c≤angle d := by
  apply TreeR.le_of_forall_le_add_eps
  intro k
  let t := s (s k)
  obtain ⟨N,hN⟩ := h (angleMod t)
  obtain ⟨i,hi⟩ := angle_converges c t
  obtain ⟨j,hj⟩ := angle_converges d t
  let n := TreeN.maxN N (TreeN.maxN i j)
  have hnN : TreeN.PathLE N n := TreeN.le_maxN_left _ _
  have hni : TreeN.PathLE i n := TreeN.le_of_maxN_le_left (TreeN.le_maxN_right _ _)
  have hnj : TreeN.PathLE j n := TreeN.le_of_maxN_le_right (TreeN.le_maxN_right _ _)
  have hclip := TOField.le_trans (Scalar.abs_clampQ_sub clip_order (c.seq n) (d.seq n)) (hN n hnN)
  have hv : Tiny (eval (qconst (clip (c.seq n)))+ -eval (qconst (clip (d.seq n)))) (ofQ (eps (angleMod t))) := by
    unfold Tiny
    rw [eval_const,eval_const,← ofQ_neg,← ofQ_neg,← ofQ_add]
    exact ⟨ofQ_le_ofQ (TOField.neg_le_of_abs_le hclip),ofQ_le_ofQ (TOField.le_of_abs_le hclip)⟩
  have hA := (angle_modulus _ _ (clip_inside _) (clip_inside _) t hv).1
  have ha:=TreeR.le_trans (hi n hni).2 (TreeR.add_le_add_right _ hA)
  have hb:=TreeR.le_trans ha (TreeR.add_le_add_right (ofQ (eps t)) (TreeR.add_le_add_right _ (hj n hnj).1))
  rw [add_assoc (angle d),← ofQ_add,add_assoc (angle d),← ofQ_add] at hb
  exact TreeR.le_trans hb (TreeR.add_le_add_left _ (ofQ_le_ofQ (three_eps_le k)))

theorem angle_resp (c d : CSeq Q) (h : SeqEquiv c.seq d.seq) : angle c=angle d :=
  TreeR.le_antisymm (angle_compare c d h) (angle_compare d c (seqEquiv_symm h))

def normalizedAngle : F→F :=
  lift1 (fun c => (tower c).diagSeq) (fun c d h => mkR_exact (angle_resp c d h))

theorem normalizedAngle_mk (c : CSeq Q) : normalizedAngle (mkR c)=angle c := rfl

theorem normalizedAngle_range (x : F) : 𝟘≤normalizedAngle x ∧ normalizedAngle x≤𝟙 := by
  induction x using ind_mkR with | h c => ?_
  rw [normalizedAngle_mk]
  exact angle_range c

theorem normalizedAngle_strict (x : F) (v : Quad) (hv : Inside v) :
    (eval v<Scalar.clampR clip_order x → normalizedAngle x<A v) ∧
    (Scalar.clampR clip_order x<eval v → A v<normalizedAngle x) := by
  induction x using ind_mkR with | h c => ?_
  rw [normalizedAngle_mk]
  exact angle_strict_order c v hv

theorem clamp_inside (x : F) (hx : -(𝟙:F)≤x ∧ x≤𝟙) :
    Scalar.clampR clip_order x=x := by
  apply TreeR.le_antisymm
  · apply TreeR.le_of_not_lt
    intro ht
    obtain ⟨q,hq,hq'⟩ := TreeR.exists_rat_between ht
    have h0 : -(𝟙:Q)≤q := le_of_ofQ_le (by rw [ofQ_neg,ofQ_one]; exact TreeR.le_trans hx.1 (TreeR.le_of_lt hq))
    exact TreeR.not_lt_of_le (Scalar.clampR_le_of clip_order h0 (TreeR.le_of_lt hq)) hq'
  · apply TreeR.le_of_not_lt
    intro ht
    obtain ⟨q,hq,hq'⟩ := TreeR.exists_rat_between ht
    have h0 : q≤(𝟙:Q) := le_of_ofQ_le (by rw [ofQ_one]; exact TreeR.le_trans (TreeR.le_of_lt hq') hx.2)
    exact TreeR.not_lt_of_le (Scalar.le_clampR_of clip_order h0 (TreeR.le_of_lt hq')) hq

theorem angle_strict_inside (x : F) (hx : -(𝟙:F)≤x ∧ x≤𝟙) (v : Quad) (hv : Inside v) :
    (eval v<x → normalizedAngle x<A v) ∧ (x<eval v → A v<normalizedAngle x) := by
  have h:=normalizedAngle_strict x v hv
  rwa [clamp_inside x hx] at h

theorem agrees (v : Quad) (hv : Inside v) : normalizedAngle (eval v)=A v := by
  obtain ⟨c,hc⟩ := exists_rep (eval v)
  have hC : clipped c=eval v := by unfold clipped; rw [hc,clamp_inside _ hv]
  have hL : ConvergesTo (fun n => ofQ (clip (c.seq n))) (eval v) := hC ▸ clip_converges c
  have hA : ConvergesTo (fun n => A (qconst (clip (c.seq n)))) (A v) := by
    intro k
    obtain ⟨n,hn⟩ := hL (angleMod k)
    refine ⟨n,fun i hi => ?_⟩
    have h := hn i hi
    have hT : Tiny (eval (qconst (clip (c.seq i)))+ -eval v) (ofQ (eps (angleMod k))) := by
      unfold Tiny
      rw [eval_const]
      constructor
      · have z := TreeR.add_le_add_right (-eval v) h.2
        rw [add_neg_cancel,add_right_comm] at z
        have u := TreeR.add_le_add_right (-ofQ (eps (angleMod k))) z
        rwa [add_assoc,add_neg_cancel,add_zero,zero_add] at u
      · have z := TreeR.add_le_add_right (-eval v) h.1
        rwa [add_right_comm,add_neg_cancel,zero_add] at z
    exact angle_modulus _ _ (clip_inside _) hv k hT
  rw [← hc,normalizedAngle_mk]
  exact limit_unique (angle_converges c) hA

end CNNA.PaperEWaiting.RealAngle
