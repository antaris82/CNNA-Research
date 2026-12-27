import Phase3_0269.QuietTerminal
import Phase3_0269.RealProtectedDecision

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.RealProtectedDecision CNNA.QuietTerminal
open CNNA.JointStep (rotor rotor_unit plus minus grow)
namespace CNNA.QuietDecisionLogic

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "G" => r173RotationUnit
local notation "M" => r173RotationMul
local notation "D" => r173RotationNorm
local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "R" => nativeOutletSurvival

theorem gap_probe (b : TreeN) (v : C) (hv : MomentSpec (R b) (rotor b) v) (a : F) :
        ∃ x : C, G x ∧ (RApart (gap x v) 𝟘 ↔ RApart a 𝟘) := by
    let z : C := (𝟙,a)
    have hd : 𝟘 < D z := by
        change 𝟘 < (𝟙 : F)*𝟙 + a*a
        rw [one_mul,add_comm]
        exact c109_pos_add (c109_mul_self_nonneg _) TreeR.zero_lt_one
    obtain ⟨k,hk,_,hu⟩ := normalize z hd
    have hu' : k*k + k*a*(k*a) = 𝟙 := by
        rw [creal_scale] at hu
        change k*𝟙*(k*𝟙) + k*a*(k*a) = 𝟙 at hu
        rwa [mul_one] at hu
    have hl := TreeR.add_le_add_right (k*a*(k*a)) (c109_mul_self_nonneg k)
    rw [zero_add,hu'] at hl
    obtain ⟨m,hm,hs,_⟩ := max_gap_attained b v hv
    have hi := TreeR.mul_le_mul_of_nonneg_left (c109_mul_self_nonneg m) hl
    rw [mul_one,mul_mul_mul_comm m m (k*a),hs,← mul_assoc m k a] at hi
    obtain ⟨x,hx,he⟩ := (gap_image_iff b v hv (m*k*a)).mpr hi
    refine ⟨x,hx,?_⟩
    rw [he]
    exact ⟨TreeR.apart_of_apart_mul_right,TreeR.apart_mul (Or.inr (TreeR.mul_pos hm hk))⟩

variable (p : N) (c : CNNA.SixArm.Site) (b : TreeN)

def Fires (x : C) : Prop :=
    ∃ n, Locked (CNNA.SixArm.score p c b (rotor b) plus (CNNA.SixArm.prepare p c x) n)
        (CNNA.SixArm.score p c b (rotor b) minus (CNNA.SixArm.prepare p c x) n) (cl104Pow (R b) n)

def Tied (x : C) : Prop :=
    ∃ L, ConvergesTo (CNNA.SixArm.score p c b (rotor b) plus (CNNA.SixArm.prepare p c x)) L ∧
        ConvergesTo (CNNA.SixArm.score p c b (rotor b) minus (CNNA.SixArm.prepare p c x)) L

def accounts (x : C) (hx : G x) : Ledger 𝟙 where
    left := CNNA.SixArm.score p c b (rotor b) plus (CNNA.SixArm.prepare p c x)
    right := CNNA.SixArm.score p c b (rotor b) minus (CNNA.SixArm.prepare p c x)
    rest := cl104Pow (R b)
    balance := CNNA.SixArm.joint_ledger p c b _ (rotor_unit b) x hx
    nonnegativeRest := by
        intro n
        induction n with
        | nil => exact TreeR.le_of_lt TreeR.zero_lt_one
        | cons d n ih =>
            cases d
            exact c109_mul_nonneg (TreeR.le_of_lt (native_outlet_survival_interval b).1) ih
    keepL := by
        intro n
        rw [CNNA.SixArm.score_eq p c b (rotor b) (rotor_unit b),CNNA.SixArm.score_eq p c b (rotor b) (rotor_unit b)]
        exact grow _ _ _ plus (fun _ => c109_mul_nonneg (c109_mul_self_nonneg _) (TreeR.le_of_lt c109_half_pos)) n
    keepR := by
        intro n
        rw [CNNA.SixArm.score_eq p c b (rotor b) (rotor_unit b),CNNA.SixArm.score_eq p c b (rotor b) (rotor_unit b)]
        exact grow _ _ _ minus (fun _ => c109_mul_nonneg (c109_mul_self_nonneg _) (TreeR.le_of_lt c109_half_pos)) n

private theorem apart_sub (l r : F) :
        (r < l ∨ l < r) ↔ RApart (l + -r) 𝟘 := by
    constructor
    · rintro (h|h)
      · have ht := TreeR.add_lt_add_right (-r) h
        rw [add_neg_cancel] at ht
        exact Or.inr ht
      · have ht := TreeR.add_lt_add_right (-r) h
        rw [add_neg_cancel] at ht
        exact Or.inl ht
    · rintro (h|h)
      · have ht := TreeR.add_lt_add_right r h
        rw [add_assoc,neg_add_cancel,add_zero,zero_add] at ht
        exact Or.inr ht
      · have ht := TreeR.add_lt_add_right r h
        rw [add_assoc,neg_add_cancel,add_zero,zero_add] at ht
        exact Or.inl ht

theorem fires_iff_gap (x v : C) (hx : G x) (hv : MomentSpec (R b) (rotor b) v) :
        Fires p c b x ↔ RApart (gap x v) 𝟘 := by
    let a := accounts p c b x hx
    obtain ⟨hl,hr⟩ := quiet_scores_limit p c b x v hx hv
    have hL := TreeR.lub_of_monotone_converges (f:=a.left)
        (fun _ _ h => (a.accounts_monotone h).1) hl
    have hR := TreeR.lub_of_monotone_converges (f:=a.right)
        (fun _ _ h => (a.accounts_monotone h).2) hr
    have ht : a.Terminal (leftEnd x v) (rightEnd x v) :=
        ⟨end_sum x v,fun n => ⟨hL.1 _ ⟨n,rfl⟩,hR.1 _ ⟨n,rfl⟩⟩⟩
    rw [← end_gap,← apart_sub]
    exact a.fire_iff_terminal_apart ht (fixed_tail_limit b)

theorem tied_iff_zero (x v : C) (hx : G x) (hv : MomentSpec (R b) (rotor b) v) :
        Tied p c b x ↔ gap x v = 𝟘 := by
    obtain ⟨hl,hr⟩ := quiet_scores_limit p c b x v hx hv
    change ConvergesTo _ (leftEnd x v) at hl
    change ConvergesTo _ (rightEnd x v) at hr
    rw [← end_tie_iff]
    constructor
    · rintro ⟨L,hL,hR⟩
      exact (TreeR.limit_unique hl hL).trans (TreeR.limit_unique hR hr)
    · intro he
      rw [he] at hl
      exact ⟨rightEnd x v,hl,hr⟩

theorem nonfire_iff_tied (x : C) (hx : G x) :
        ¬Fires p c b x ↔ Tied p c b x := by
    obtain ⟨v,hv⟩ := moment_exists_native b
    rw [fires_iff_gap p c b x v hx hv,tied_iff_zero p c b x v hx hv]
    exact ⟨TreeR.eq_of_not_apart,fun he h => TreeR.ne_of_apart h he⟩

theorem actual_no_lock :
        ∃ x : C, G x ∧ Tied p c b x ∧ ¬ Fires p c b x := by
    obtain ⟨x,hx,hl,hr⟩ := actual_quiet_tie p c b
    have ht : Tied p c b x := ⟨c109Half,hl,hr⟩
    exact ⟨x,hx,ht,(nonfire_iff_tied p c b x hx).mpr ht⟩

theorem encode (a : F) :
        ∃ x : C, G x ∧ (Fires p c b x ↔ RApart a 𝟘) ∧ (Tied p c b x ↔ a = 𝟘) := by
    obtain ⟨v,hv⟩ := moment_exists_native b
    obtain ⟨x,hx,hg⟩ := gap_probe b v hv a
    have hf := (fires_iff_gap p c b x v hx hv).trans hg
    refine ⟨x,hx,hf,?_⟩
    rw [← nonfire_iff_tied p c b x hx,hf]
    exact ⟨TreeR.eq_of_not_apart,fun he h => TreeR.ne_of_apart h he⟩

theorem classify_iff_lpo :
        (∀ x : C, G x → Tied p c b x ∨ Fires p c b x) ↔ TreeR.LPO := by
    constructor
    · intro h
      apply (TreeR.zeroOrApart_iff_lpo (K:=QStar)).mp
      intro a
      obtain ⟨x,hx,hf,ht⟩ := encode p c b a
      exact (h x hx).imp ht.mp hf.mp
    · intro h x hx
      obtain ⟨v,hv⟩ := moment_exists_native b
      rw [fires_iff_gap p c b x v hx hv,tied_iff_zero p c b x v hx hv]
      exact (TreeR.zeroOrApart_iff_lpo (K:=QStar)).mpr h _

theorem decide_fire_iff_lpo :
        (∀ x : C, G x → Fires p c b x ∨ ¬ Fires p c b x) ↔ TreeR.LPO := by
    rw [← classify_iff_lpo p c b]
    constructor
    · intro h x hx
      exact (h x hx).elim Or.inr (fun hn => Or.inl ((nonfire_iff_tied p c b x hx).mp hn))
    · intro h x hx
      exact (h x hx).elim (fun ht => Or.inr ((nonfire_iff_tied p c b x hx).mpr ht)) Or.inl

theorem nontie_to_fire_iff_markov :
        (∀ x : C, G x → ¬ Tied p c b x → Fires p c b x) ↔ TreeR.MarkovPrinciple := by
    constructor
    · intro h
      apply (TreeR.neImpliesApart_iff_markov (K:=QStar)).mp
      intro a ha
      obtain ⟨x,hx,hf,ht⟩ := encode p c b a
      exact hf.mp (h x hx (fun z => ha (ht.mp z)))
    · intro h x hx
      obtain ⟨v,hv⟩ := moment_exists_native b
      rw [fires_iff_gap p c b x v hx hv,tied_iff_zero p c b x v hx hv]
      exact (TreeR.neImpliesApart_iff_markov (K:=QStar)).mpr h _

end CNNA.QuietDecisionLogic
