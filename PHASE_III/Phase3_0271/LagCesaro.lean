import Phase3_0271.LagMeans

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEPrototype.ReturnStep
namespace CNNA.PaperELag

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "H" => c109Half
local notation "L" => TreeN.PathLE
local notation "Lt" => TreeN.PathLT
local notation "num" => (TreeR.natR : TreeN → F)

theorem parity (n : TreeN) : ∃ k, n=k+k ∨ n=s (k+k) := by
  induction n with
  | nil => exact ⟨o, Or.inl rfl⟩
  | cons d n ih =>
    cases d
    obtain ⟨k,h|h⟩ := ih
    · exact ⟨k,Or.inr (congrArg TreeN.succ h)⟩
    · refine ⟨s k,Or.inl ?_⟩
      change s n = _
      rw [h, TreeN.succ_add,TreeN.add_succ]

def even (f : TreeN → F) (n : TreeN) := f (n+n)
def odd (f : TreeN → F) (n : TreeN) := f (s (n+n))
def paired (f : TreeN → F) (n : TreeN) := even f n + odd f n

theorem total_paired (f : TreeN → F) (n : TreeN) :
    total (paired f) n = total f (n+n) := by
  induction n with
  | nil => rfl
  | cons d n ih =>
    cases d
    change total (paired f) n + (f (n+n) + f (s (n+n))) = total f (s n + s n)
    rw [TreeN.succ_add,TreeN.add_succ,total_next,total_next,ih,add_assoc]

theorem Mean.unpair {f : TreeN → F} {x : F} (h : Mean (paired f) x)
    (b : Bdd f) : Mean f (H*x) := by
  intro e he
  have a := TreeR.add_lt_add_right e he
  rw [zero_add] at a
  obtain ⟨K,hK⟩ := h (e+e) (TreeR.lt_trans he a)
  obtain ⟨m,hm,hl⟩ := TreeR.archimedean_abs (H*x)
  let r := 𝟙 + num m
  have hp := TreeR.le_of_lt (TreeR.zero_lt_one (K:=QStar))
  have hr : 𝟘 ≤ r := by
    have hh := TreeR.add_le_add hp (num_nonneg m)
    rwa [zero_add] at hh
  have allEven (n : TreeN) :
      Tiny (total f (n+n) + -(num (n+n)*(H*x))) (K + num (n+n)*e) := by
    have a := hK n
    rw [total_paired,left_distrib] at a
    rw [TreeR.natR_add,right_distrib,right_distrib,← left_distrib,half_split]
    exact a
  refine ⟨K+r,fun i => ?_⟩
  obtain ⟨n,h1|h1⟩ := parity i
  · rw [h1]
    apply (allEven n).widen
    rw [add_right_comm K r]
    have a := TreeR.add_le_add_left (K+num (n+n)*e) hr
    rwa [add_zero] at a
  · have hft : Tiny (f (n+n)) 𝟙 := by
      have hq := flip hp
      rw [neg_zero] at hq
      exact ⟨TreeR.le_trans hq (b _).1,(b _).2⟩
    have hxt : Tiny (H*x) (num m) := ⟨TreeR.le_of_lt hl,TreeR.le_of_lt hm⟩
    have a := (allEven n).plus (hft.minus hxt)
    rw [h1,total_next,next_num,right_distrib,right_distrib,one_mul,one_mul,neg_add,
        add_assoc,← add_assoc (f (n+n)),add_comm (f (n+n)) (-(num (n+n)*(H*x))),
        add_assoc (-(num (n+n)*(H*x))),← add_assoc]
    apply a.widen
    rw [← add_assoc (K+r),add_right_comm K r]
    have t := TreeR.add_le_add_left (K+num (n+n)*e + r) (TreeR.le_of_lt he)
    rwa [add_zero] at t

theorem paired_offset {f : TreeN → F} {x : F}
    (h : Mean (fun n => odd f n + even f (TreeN.two+n)) x) (b : Bdd f) :
    Mean (paired f) x := by
  apply Mean.replace (K:=num TreeN.two) h
  intro n
  unfold paired
  rw [total_add,total_add,add_comm (total (even f) n),add_sub_add_left]
  have q := (boundary (f:=even f) (fun i => b _) TreeN.two n).negate
  rw [neg_add,neg_neg,add_comm] at q
  exact q

def average (f : TreeN → F) (n : TreeN) := ofQ (Wired.binv n) * total f n

theorem from_small {x y e : F} (h : Tiny (x + -y) e) : x ≤ y+e ∧ y ≤ x+e := by
  have r := TreeR.add_le_add_right y h.2
  rw [add_assoc,neg_add_cancel,add_zero,add_comm e] at r
  have l := TreeR.add_le_add_left x h.negate.2
  rw [neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add] at l
  exact ⟨r,l⟩

theorem absorb {e : F} (he : 𝟘 < e) (K : F) :
    ∃ N : TreeN, ∀ n, L N n → K ≤ num n*e := by
  obtain ⟨d,hd⟩ := TreeR.exists_inv_of_apart (Or.inr he : RApart e 𝟘)
  obtain ⟨N,hN⟩ := TreeR.archimedean (d*K)
  refine ⟨N, fun n hn => ?_⟩
  have t := TreeR.mul_lt_mul_of_pos_left he (TreeR.lt_of_lt_of_le hN (ofQ_le_ofQ (TOField.natCast_le hn)))
  rw [← mul_assoc,hd,one_mul,mul_comm e] at t
  exact TreeR.le_of_lt t

theorem Mean.converges {f : TreeN → F} {x : F} (h : Mean f x) :
    TreeR.ConvergesTo (average f) x := by
  intro k
  let e : F := ofQ (eps k)
  have he : 𝟘 < e := by
    have t := TreeR.ofQ_lt_ofQ (eps_pos (K:=QStar) k)
    rwa [ofQ_zero] at t
  have ep := TreeR.mul_pos c109_half_pos he
  obtain ⟨K,hK⟩ := h (H*e) ep
  obtain ⟨N,hN⟩ := absorb ep K
  refine ⟨s N,fun n hn => ?_⟩
  have hn' := TreeN.le_trans (TreeN.le_succ N) hn
  have np := TreeN.lt_of_le_of_lt (TreeN.zero_le N) (TreeN.lt_of_succ_le hn)
  have hi := TreeR.ofQ_lt_ofQ (Wired.binv_pos np)
  rw [ofQ_zero] at hi
  have hi' := TreeR.le_of_lt hi
  have hv := congrArg (TreeR.ofQ (K:=QStar)) (Wired.binv_mul_natCast np)
  rw [ofQ_mul,ofQ_one] at hv
  have t := TreeR.add_le_add_right (num n*(H*e)) (hN n hn')
  rw [← left_distrib,half_split] at t
  obtain ⟨a,b⟩ := from_small ((hK n).widen t)
  have r := TreeR.mul_le_mul_of_nonneg_left hi' a
  have l := TreeR.mul_le_mul_of_nonneg_left hi' b
  change _ * num n = 𝟙 at hv
  rw [left_distrib,← mul_assoc,hv,one_mul,← mul_assoc,hv,one_mul] at r
  rw [left_distrib,← mul_assoc,hv,one_mul,← mul_assoc _ (num n),hv,one_mul] at l
  exact ⟨r,l⟩

end CNNA.PaperELag
