import Phase3_0271.D3ActualWaitLower

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeBinary CNNA.PaperELag CNNA.PaperEWaiting CNNA.PaperEWindow CNNA.DotActiveDetector
open CNNA.PaperECompletion CNNA.PaperERegeneration CNNA.PaperETemporal CNNA.PaperEPrototype.ReturnStep
open CNNA.PaperEWaiting.ActualCode CNNA.PaperEWaiting.ActualIntervals CNNA.PaperEWaiting.ActualWaitingMean
open CNNA.PaperEWaiting.LowerCrossMargin CNNA.PaperEWaiting.ActualWaitUpper CNNA.PaperEWaiting.ActualWaitLower
open CNNA.PaperEWaiting.CutoffRate CNNA.PaperEWaiting.LampCutoffLimit CNNA.PaperEWaiting.TransverseStability
open CNNA.PaperEWaiting.PhaseArc CNNA.PaperEWaiting.AllContactMean

namespace CNNA.PaperEWaiting.ActualWaitRate
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "H" => c109Half
local notation "N" => OmegaNode o
local notation "num" => (TreeR.natR : TreeN→F)
set_option maxRecDepth 4096
set_option maxHeartbeats 200000

variable (p : N) (g : FFLateralSite)

theorem cutoff_eventually_small (K G : Quad) (hk : 𝟙<eval K) (hg : 𝟙≤eval G) (ε : F) (he : 𝟘<ε) :
    ∃ n : TreeN, ∀ m : TreeN, n.PathLE m → cutoff p g K G m hk hg≤ε := by
  let κ:=eval K
  let Λ:=factor κ
  let d:=κ+ -𝟙
  have hd:=gap_pos hk
  have hΛ:=factor_gt hk
  have hl:=gap_pos hΛ
  have hedl:=TreeR.mul_pos (TreeR.mul_pos he hd) hl
  obtain ⟨n,hn⟩:=absorb hedl Λ
  refine ⟨n,?_⟩
  intro m hm
  let P:=amplifier Λ m
  have hP:=amplifier_pos hΛ m
  have hber:=bernoulli hΛ m
  have hlow : num m*(Λ+ -𝟙)≤P := by
    exact TreeR.le_trans (by
      have t:=TreeR.add_le_add_right (num m*(Λ+ -𝟙)) (TreeR.le_of_lt (TreeR.zero_lt_one (K:=QStar)))
      rwa [zero_add] at t) hber
  have hz:=TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt (TreeR.mul_pos he hd)) hlow
  have hΛP : Λ≤(ε*d)*P := by
    have h:=hn m hm
    change Λ≤num m*((ε*d)*(Λ+ -𝟙)) at h
    rw [← mul_assoc,mul_comm (num m) (ε*d),mul_assoc] at h
    exact TreeR.le_trans h hz
  let μ:=cutoff p g K G m hk hg
  have hcut: d*(P*μ)≤Λ:=(cutoff_sandwich p g K G m hk hg).2.2.2
  have hbound:=TreeR.le_trans hcut hΛP
  apply TreeR.le_of_not_lt
  intro ht
  have hp:=TreeR.mul_lt_mul_of_pos_left (TreeR.mul_pos hd hP) ht
  change (d*P)*ε<(d*P)*μ at hp
  rw [mul_comm (d*P) ε,← mul_assoc ε d P,mul_assoc d P μ] at hp
  exact TreeR.not_lt_of_le hbound hp

include p g
theorem parity_rate (j : Child (r248Arity o)) (i e : Bool) (K G : Quad)
    (hk : 𝟙<eval K) (hg : 𝟙≤eval G) :
    ∃ A B : F, 𝟘<A ∧ 𝟘<B ∧ ∃ M : TreeN, ∀ m : TreeN, M.PathLE m →
      ∃ x : F, Mean (fun n=>waitCode K G i e m (ActualIntervals.block (contactParity i e) n)) x ∧
        A≤amplifier (factor (eval K)) m*x ∧ amplifier (factor (eval K)) m*x≤B := by
  let b:=contactParity i e
  let κ:=eval K
  let Λ:=factor κ
  let d:=κ+ -𝟙
  have hd:=gap_pos hk
  have hG:=TreeR.lt_of_lt_of_le TreeR.zero_lt_one hg
  obtain ⟨εL,c,hεL,hc,hL⟩:=wait_lower_small p g j i e
  obtain ⟨εU,C,hεU,hC,hU⟩:=wait_upper_small p g j i b e
  obtain ⟨ε,hε,heL,heU⟩:=smaller hεL hεU
  obtain ⟨M,hM⟩:=cutoff_eventually_small p g K G hk hg ε hε
  let T:=(𝟙+𝟙:F)*eval G
  have hT:=TreeR.mul_pos twice_pos hG
  obtain ⟨u,hu,huT⟩:=positive_inverse T hT
  obtain ⟨v,hv,hvd⟩:=positive_inverse d hd
  have hΛ:=factor_gt hk
  have hΛ0:=TreeR.lt_trans TreeR.zero_lt_one hΛ
  let A:=c*u
  let B:=(C+𝟙)*(Λ*v)
  have hA:=TreeR.mul_pos hc hu
  have hC':𝟘<C+𝟙:=TreeR.lt_of_le_of_lt hC (above (x:=C) TreeR.zero_lt_one)
  have hB:=TreeR.mul_pos hC' (TreeR.mul_pos hΛ0 hv)
  refine ⟨A,B,hA,hB,M,?_⟩
  intro m hm
  let P:=amplifier Λ m
  let μ:=cutoff p g K G m hk hg
  have hp:=amplifier_pos hΛ m
  have hμε:=hM m hm
  obtain ⟨x,hx⟩:=wait_mean_parity p g j K G m hk hg i b e
  have xlo:=hL K G m hk hg (TreeR.le_trans hμε (TreeR.le_of_lt heL)) x hx
  have xhi:=hU K G m hk hg (TreeR.le_trans hμε (TreeR.le_of_lt heU)) x hx
  have hcut:=cutoff_sandwich p g K G m hk hg
  have low : 𝟙≤T*(P*μ) := by
    have h:=hcut.2.2.1
    rw [bound_eq] at h
    change 𝟙≤((𝟙+𝟙:F)*P)*(eval G*μ) at h
    rw [mul_assoc,mul_left_comm P (eval G),← mul_assoc] at h
    exact h
  have lo:=TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hu) low
  rw [mul_one,← mul_assoc,mul_comm u T,huT,one_mul] at lo
  have z:=TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hc) lo
  have z':=TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hp) xlo
  rw [mul_left_comm P c] at z'
  have high : d*(P*μ)≤Λ:=hcut.2.2.2
  have hi:=TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hv) high
  rw [← mul_assoc,mul_comm v d,hvd,one_mul,mul_comm v Λ] at hi
  have w:=TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hp) xhi
  rw [mul_left_comm P C] at w
  have w':=TreeR.mul_le_mul_of_nonneg_left hC hi
  have w'' := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt (TreeR.mul_pos hΛ0 hv)) (TreeR.le_of_lt (above (x:=C) TreeR.zero_lt_one))
  rw [mul_comm (Λ*v) C,mul_comm (Λ*v) (C+𝟙)] at w''
  exact ⟨x,hx,TreeR.le_trans z z',TreeR.le_trans w (TreeR.le_trans w' w'')⟩


theorem contact_rate (j : Child (r248Arity o)) (i e : Bool) (K G : Quad)
    (hk : 𝟙<eval K) (hg : 𝟙≤eval G) :
    ∃ A B : F, 𝟘<A ∧ 𝟘<B ∧ ∃ M : TreeN, ∀ m : TreeN, M.PathLE m →
      ∃ x : F, Mean (fun n=>waitCode K G i e m (streamIndex i e n)) x ∧
        TreeR.ConvergesTo (average (fun n=>waitCode K G i e m (streamIndex i e n))) x ∧
        A≤amplifier (factor (eval K)) m*x ∧ amplifier (factor (eval K)) m*x≤B := by
  obtain ⟨A,B,hA,hB,M,hM⟩:=parity_rate p g j i e K G hk hg
  refine ⟨A,B,hA,hB,M,?_⟩
  intro m hm
  obtain ⟨x,hx,hlo,hhi⟩:=hM m hm
  have q : Mean (fun n=>waitCode K G i e m (streamIndex i e n)) x := by
    cases e
    · exact hx
    · cases i
      · let f:=fun n=>waitCode K G false true m (ActualIntervals.block false n)
        have hb : Bdd f := fun n=>codes_bdd (wait_codes p g K G false true m) _
        apply hx.replace (K:=𝟙)
        intro n
        have h:=boundary hb (s o) n
        rw [show s o=TreeN.one from rfl,TreeR.natR_one] at h
        change Tiny (total (fun k=>f (s k)) n+ -total f n) 𝟙
        have eq : (fun k=>f (TreeN.one+k))=(fun k=>f (s k)) := by
          funext k
          rw [show TreeN.one=s o from rfl,TreeN.succ_add,TreeN.zero_add]
        rwa [eq] at h
      · exact hx
  exact ⟨x,q,q.converges,hlo,hhi⟩


theorem full_orbit_rate (j : Child (r248Arity o)) (i e : Bool) (K G : Quad)
    (hk : 𝟙<eval K) (hg : 𝟙≤eval G) :
    ∃ A B : F, 𝟘<A ∧ 𝟘<B ∧ ∃ M : TreeN, ∀ m : TreeN, M.PathLE m →
      ∃ x : F, Mean (waitCode K G i e m) x ∧ TreeR.ConvergesTo (average (waitCode K G i e m)) x ∧
        A≤amplifier (factor (eval K)) m*x ∧ amplifier (factor (eval K)) m*x≤B := by
  let b:=contactParity i e
  obtain ⟨A,B,hA,hB,M,hM⟩:=parity_rate p g j i e K G hk hg
  obtain ⟨ε,c,hε,hc,hU⟩:=wait_upper_small p g j i (!b) e
  obtain ⟨L,hL⟩:=cutoff_eventually_small p g K G hk hg ε hε
  let d:=eval K+ -𝟙
  have hd:=gap_pos hk
  obtain ⟨v,hv,hvd⟩:=positive_inverse d hd
  let Rfac:=factor (eval K)
  have hΛ:=factor_gt hk
  have hΛ0:=TreeR.lt_trans TreeR.zero_lt_one hΛ
  let U:=c*(Rfac*v)
  have hU0:𝟘≤U := by
    have z:=TreeR.mul_le_mul_of_nonneg_left hc (TreeR.le_of_lt (TreeR.mul_pos hΛ0 hv))
    rwa [mul_zero] at z
  have hBU:=TreeR.lt_of_lt_of_le hB (by
    have t:=TreeR.add_le_add_left B hU0
    rwa [add_zero] at t)
  refine ⟨H*A,H*(B+U),TreeR.mul_pos c109_half_pos hA,TreeR.mul_pos c109_half_pos hBU,M+L,?_⟩
  intro m hm
  have hmM : M.PathLE m:=TreeN.le_trans (TreeN.le_add_right M L) hm
  have hmL : L.PathLE m:=TreeN.le_trans (by rw [TreeN.add_comm]; exact TreeN.le_add_right L M) hm
  obtain ⟨x,hx,hlo,hhi⟩:=hM m hmM
  obtain ⟨y,hy⟩:=wait_mean_parity p g j K G m hk hg i (!b) e
  let P:=amplifier Rfac m
  let μ:=cutoff p g K G m hk hg
  have hP:=amplifier_pos hΛ m
  have hcut : d*(P*μ)≤Rfac := (cutoff_sandwich p g K G m hk hg).2.2.2
  have t:=TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hv) hcut
  rw [← mul_assoc,mul_comm v d,hvd,one_mul,mul_comm v Rfac] at t
  have yhi:=hU K G m hk hg (hL m hmL) y hy
  have yhi':=TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hP) yhi
  rw [mul_left_comm P c] at yhi'
  have yup : P*y≤U:=TreeR.le_trans yhi' (TreeR.mul_le_mul_of_nonneg_left hc t)
  have y0 : 𝟘≤y := mean_order (Mean.const 𝟘) hy (fun n=>(codes_bdd (wait_codes p g K G i e m) (ActualIntervals.block (!b) n)).1)
  have yp0:=TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hP) y0
  rw [mul_zero] at yp0
  have hlow := TreeR.add_le_add hlo yp0
  rw [add_zero] at hlow
  have hhigh := TreeR.add_le_add hhi yup
  rw [← left_distrib] at hlow hhigh
  have hlow':=TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt c109_half_pos) hlow
  have hhigh':=TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt c109_half_pos) hhigh
  rw [mul_left_comm H P] at hlow' hhigh'
  have hpair : Mean (paired (waitCode K G i e m)) (x+y) := by
    cases h : b
    · change b=false at h
      have h1:=hx.plus hy
      change Mean (fun n=>waitCode K G i e m (ActualIntervals.block b n)+waitCode K G i e m (ActualIntervals.block (!b) n)) (x+y) at h1
      rwa [h] at h1
    · have h1:=hy.plus hx
      change Mean (fun n=>waitCode K G i e m (ActualIntervals.block (!b) n)+waitCode K G i e m (ActualIntervals.block b n)) (y+x) at h1
      rw [h,add_comm y x] at h1
      exact h1
  have hm' := hpair.unpair (codes_bdd (wait_codes p g K G i e m))
  exact ⟨H*(x+y),hm',hm'.converges,hlow',hhigh'⟩

end CNNA.PaperEWaiting.ActualWaitRate
