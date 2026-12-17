import Phase3_0212.NativeSixPfaffian
import Phase3_0212.NativeActualCarrier
-- CL-27 (claim 5552422826914b14a2b3864e80670f31): accepted candidate NativeHadamardBridge.lean, body verbatim, intra-candidate imports renamed to Phase3_0212; integrated as native module Phase3_0212.NativeHadamardBridge.

open CSR CRing TField TreeR
open LocalStar.Rootless

namespace LocalStar.CNNA27

private abbrev clCertA : PolyId.PE := PolyId.PE.var (TreeN.zero)
private abbrev clCertB : PolyId.PE := PolyId.PE.var (TreeN.succ (TreeN.zero))
private abbrev clCertC : PolyId.PE := PolyId.PE.var (TreeN.succ (TreeN.succ (TreeN.zero)))

set_option maxHeartbeats 6000000
set_option maxRecDepth 6000

private theorem act_add {n} (M : LocalStar.COp n) (x y : Child n → QStar) :
    LocalStar.cact M (fun i => x i+y i) = fun i => LocalStar.cact M x i+LocalStar.cact M y i :=
  funext (LocalStar.cact_add M x y)

private theorem act_sc {n} (r : QStar) (M : LocalStar.COp n) (x : Child n → QStar) :
    LocalStar.cact M (fun i => r*x i) = fun i => r*LocalStar.cact M x i :=
  funext (LocalStar.cact_smul M r x)

private theorem act_eye {n} (q : QStar) (x : Child n → QStar) :
    LocalStar.cact (eyeM q) x = fun i => q*x i := by
  funext i
  unfold LocalStar.cact
  simp only [eye_apply]
  rw [← FinSum.sumC_delta n i (q*x i)]
  apply congrArg (FinSum.sumC n)
  funext j
  by_cases h : i=j
  · subst j
    simp only [ite_true,FinSum.delta_self]
  · simp only [ite_eq_right h,zero_mul,FinSum.delta_ne _ (Ne.symm h)]

private theorem act_comp {n} (M N : LocalStar.COp n) (x : Child n → QStar) :
    LocalStar.cact M (LocalStar.cact N x) = LocalStar.cact (FullLie.mulC M N) x := by
  funext i
  unfold LocalStar.cact FullLie.mulC
  calc
    _ = FinSum.sumC n (fun j => FinSum.sumC n (fun l => M i j*(N j l*x l))) := by
      apply congrArg (FinSum.sumC n)
      funext j
      rw [FinSum.sumC_mul_left]
    _ = FinSum.sumC n (fun l => FinSum.sumC n (fun j => M i j*(N j l*x l))) := FinSum.sumC_swap _ _ _
    _ = _ := by
      apply congrArg (FinSum.sumC n)
      funext l
      rw [mul_comm _ (x l),← FinSum.sumC_mul_left]
      apply congrArg (FinSum.sumC n)
      funext j
      exact (fun a b c : QStar => show a*(b*c) = c*(a*b) by exact (PolyId.polyCheck_sound (ρ := PolyId.lookup [a, b, c]) (show PolyId.polyCheck (clCertA * (clCertB * clCertC)) (clCertC * (clCertA * clCertB)) = true from by decide +kernel))) _ _ _

private theorem dot_move {n} (M : LocalStar.COp n) (x y : Child n → QStar) :
    ChildModule.dot (LocalStar.cact M x) y = ChildModule.dot x (LocalStar.cact (trM M) y) := by
  unfold LocalStar.cact ChildModule.dot trM
  calc
    _ = FinSum.sumC n (fun i => FinSum.sumC n (fun j => y i*(M i j*x j))) := by
      apply congrArg (FinSum.sumC n)
      funext i
      rw [FinSum.sumC_mul_left,mul_comm]
    _ = FinSum.sumC n (fun j => FinSum.sumC n (fun i => y i*(M i j*x j))) := FinSum.sumC_swap _ _ _
    _ = _ := by
      apply congrArg (FinSum.sumC n)
      funext j
      rw [← FinSum.sumC_mul_left]
      apply congrArg (FinSum.sumC n)
      funext i
      exact (fun a b c : QStar => show c*(a*b) = b*(a*c) by exact (PolyId.polyCheck_sound (ρ := PolyId.lookup [c, a, b]) (show PolyId.polyCheck (clCertA * (clCertB * clCertC)) (clCertC * (clCertB * clCertA)) = true from by decide +kernel))) _ _ _

def had {n : TreeN} (i j : Child n) : QStar :=
  if ((pathBit [] i.idx && pathBit [] j.idx) ^^
      (pathBit (E []) i.idx && pathBit (E []) j.idx)) ^^
      (pathBit (E (E [])) i.idx && pathBit (E (E [])) j.idx) then -𝟙 else 𝟙

theorem had_symm (n : TreeN) : trM (had (n := n)) = had := by
  funext i j
  unfold trM had
  rw [Bool.and_comm (pathBit [] j.idx),Bool.and_comm (pathBit (E []) j.idx),
      Bool.and_comm (pathBit (E (E [])) j.idx)]

private theorem had0 {n : TreeN} (i : Child (E n)) : had (Z n) i = 𝟙 := rfl

def patch {n} (a : QStar) (x : Child (E n) → QStar) : Child (E n) → QStar :=
  selectC a (fun i => x (S i))

private theorem patch_id {n} (x : Child (E n) → QStar) : patch (x (Z n)) x = x := by
  funext i
  refine selectC (P := fun i => patch (x (Z n)) x i = x i) rfl (fun _ => rfl) i

private theorem patch_of_zero {n} {x : Child (E n) → QStar} (h : x (Z n) = 𝟘) : patch 𝟘 x = x := by
  rw [← h,patch_id]

private theorem act0 {n} (x : Child (E n) → QStar) : LocalStar.cact had x (Z n) = FinSum.sumC (E n) x := by
  unfold LocalStar.cact
  apply congrArg (FinSum.sumC (E n))
  funext i
  rw [had0,one_mul]

private theorem twiceH {n} {q : QStar} (h : FullLie.mulC (had (n := n)) had = eyeM q)
    (x : Child n → QStar) : LocalStar.cact had (LocalStar.cact had x) = fun i => q*x i := by
  rw [act_comp,h,act_eye]

abbrev Aug (n : TreeN) := QStar × {x : Child n → QStar // FinSum.sumC n x = 𝟘}

def toAug {n} {q : QStar} (h : FullLie.mulC (had (n := E n)) had = eyeM q)
    (x : Child (E n) → QStar) : Aug (E n) :=
  ⟨x (Z n),⟨LocalStar.cact had (patch 𝟘 x),by
    rw [← act0]
    exact (congrFun (twiceH h (patch 𝟘 x)) (Z n)).trans (mul_zero q)⟩⟩

def fromAug {n} (q : QStar) (y : Aug (E n)) : Child (E n) → QStar :=
  patch y.1 (fun i => inv q * LocalStar.cact had y.2.1 i)

private theorem left_inverse {n} {q : QStar} (hq : q ≠ 𝟘)
    (h : FullLie.mulC (had (n := E n)) had = eyeM q) (x : Child (E n) → QStar) :
    fromAug q (toAug h x) = x := by
  unfold fromAug toAug
  funext j
  refine selectC (P := fun j => fromAug q (toAug h x) j = x j) rfl (fun i => ?_) j
  change inv q * LocalStar.cact had (LocalStar.cact had (patch 𝟘 x)) (S i) = x (S i)
  rw [twiceH h,← mul_assoc,mul_comm (inv q) q,mul_inv_cancel' hq,one_mul]
  rfl

private theorem right_inverse {n} {q : QStar} (hq : q ≠ 𝟘)
    (h : FullLie.mulC (had (n := E n)) had = eyeM q) (y : Aug (E n)) :
    toAug h (fromAug q y) = y := by
  apply Prod.ext
  · rfl
  apply Subtype.ext
  change LocalStar.cact had (patch 𝟘 (patch y.1 (fun i => inv q*LocalStar.cact had y.2.1 i))) = y.2.1
  have he : patch 𝟘 (patch y.1 (fun i => inv q*LocalStar.cact had y.2.1 i)) =
      patch 𝟘 (fun i => inv q*LocalStar.cact had y.2.1 i) := by
    funext j
    exact selectC (P := fun j => patch 𝟘 (patch y.1 (fun i => inv q*LocalStar.cact had y.2.1 i)) j = patch 𝟘 (fun i => inv q*LocalStar.cact had y.2.1 i) j) rfl (fun _ => rfl) j
  rw [he,patch_of_zero (by rw [act0,y.2.2,mul_zero]),act_sc,twiceH h]
  funext i
  rw [← mul_assoc,mul_comm (inv q) q,mul_inv_cancel' hq,one_mul]

def addAug {n} (a b : Aug n) : Aug n :=
  ⟨a.1+b.1,⟨fun i => a.2.1 i+b.2.1 i,by rw [FinSum.sumC_add,a.2.2,b.2.2,zero_add]⟩⟩

private theorem to_add {n} {q : QStar} (h : FullLie.mulC (had (n := E n)) had = eyeM q)
    (x y : Child (E n) → QStar) : toAug h (fun i => x i+y i) = addAug (toAug h x) (toAug h y) := by
  apply Prod.ext
  · rfl
  apply Subtype.ext
  change LocalStar.cact had (patch 𝟘 (fun i => x i+y i)) = fun i => LocalStar.cact had (patch 𝟘 x) i+LocalStar.cact had (patch 𝟘 y) i
  rw [← act_add]
  apply congrArg (LocalStar.cact had)
  funext i
  exact selectC (P := fun i => patch 𝟘 (fun j => x j+y j) i = patch 𝟘 x i + patch 𝟘 y i) (zero_add _).symm (fun _ => rfl) i

def unitAug (n : TreeN) : Aug n := ⟨𝟙,⟨fun _ => 𝟘,FinSum.sumC_zero _⟩⟩

private theorem to_unit {n} {q : QStar} (h : FullLie.mulC (had (n := E n)) had = eyeM q) :
    toAug h (basisF (Z n)) = unitAug (E n) := by
  apply Prod.ext
  · rfl
  apply Subtype.ext
  have hz : patch 𝟘 (basisF (Z n)) = fun _ => 𝟘 := by
    funext i
    refine selectC (P := fun i => patch 𝟘 (basisF (Z n)) i = 𝟘) rfl (fun j => ?_) i
    exact FinSum.delta_ne 𝟙 (s_ne_z j)
  rw [show (toAug h (basisF (Z n))).2.1 = LocalStar.cact had (patch 𝟘 (basisF (Z n))) from rfl,hz]
  funext i
  simp only [LocalStar.cact,unitAug,mul_zero,FinSum.sumC_zero]

theorem had_dot {n} {q : QStar} (h : FullLie.mulC (had (n := n)) had = eyeM q)
    (x y : Child n → QStar) : ChildModule.dot (LocalStar.cact had x) (LocalStar.cact had y) = q*ChildModule.dot x y := by
  rw [dot_move,had_symm,twiceH h]
  unfold ChildModule.dot
  rw [← FinSum.sumC_mul_left]
  apply congrArg (FinSum.sumC n)
  funext i
  exact (fun a b c : QStar => show a*(b*c) = b*(a*c) by exact (PolyId.polyCheck_sound (ρ := PolyId.lookup [a, b, c]) (show PolyId.polyCheck (clCertA * (clCertB * clCertC)) (clCertB * (clCertA * clCertC)) = true from by decide +kernel))) _ _ _

private theorem dot_patch {n} (x : Child (E n) → QStar) :
    ChildModule.dot (patch 𝟘 x) (patch 𝟘 x) = ChildModule.dot (fun i => x (S i)) (fun i => x (S i)) := by
  unfold ChildModule.dot
  rw [FinSum.sumC_first]
  change 𝟘*𝟘 + ChildModule.dot (fun i : Child n => x (S i)) (fun i => x (S i)) = _
  rw [mul_zero,zero_add]
  rfl


def native_gram_chart_of_had (o : OmegaNode TreeN.zero) (b : TreeN) (w : R248Word b)
    (h : FullLie.mulC (had (n := E (E b))) had = eyeM (r249P b)) :
    NativeGramChart o b w := by
  let q := r249P b
  have hq : q ≠ 𝟘 := omegaNoteArity_ne_zero (TreeN.succ b)
  refine ⟨toAug h,fromAug q,left_inverse hq h,right_inverse hq h,to_unit h,to_add h,?_⟩
  intro x
  have hs : (𝟙 + -inv q)*q = r249M b := by
    rw [right_distrib,one_mul,neg_mul,mul_comm (inv q) q,mul_inv_cancel' hq]
    exact r249_p_minus_one b
  rw [actual_native_norm]
  have hh : x (Z (E b))*x (Z (E b)) +
        (𝟙 + -inv q)*ChildModule.dot (LocalStar.cact had (patch 𝟘 x)) (LocalStar.cact had (patch 𝟘 x)) = Q (r249M b) x := by
    rw [had_dot h,dot_patch,← mul_assoc,hs]
    rfl
  change TreeR.ofQ (x (Z (E b))*x (Z (E b)) +
    (𝟙 + -inv q)*ChildModule.dot (LocalStar.cact had (patch 𝟘 x)) (LocalStar.cact had (patch 𝟘 x))) = _
  rw [hh]

end LocalStar.CNNA27
