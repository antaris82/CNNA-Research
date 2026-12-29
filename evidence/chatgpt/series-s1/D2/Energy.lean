import D2.Window

open Std Lean.Grind
open Lean.Grind.OrderedRing
attribute [local instance] Lean.Grind.Semiring.natCast
namespace CNNA.D2

set_option linter.unusedSectionVars false

set_option maxHeartbeats 1600000

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R] [DecidableLE R]

attribute [local instance] decEqFromOrder decLtFromOrder

def Width (x : R) : Prop := 0 < x ∧ 2*x ≤ 1

def lam (x : R) := x*x*(1-x)
def rate (x : R) := 8*((1-x)*(1-lam x))
def keep (x : R) := 1-x*x*rate x
def density (x : R) := rate x*(1+keep x)
def loss (x : R) := x*x*density x
def time (x : R) (n : Nat) := (n:R)*(x*x)

theorem rate_bounds {x : R} (h : Width x) :
        2 ≤ rate x ∧ rate x ≤ 8 ∧ 1 ≤ 8*keep x ∧ keep x ≤ 1 := by
    obtain ⟨hp,hq⟩ := h
    have hl : 0 ≤ lam x := nn (sq x) (by (refine proveDec (fun hcontra => ?_); grind))
    have hu : 8*lam x ≤ 1 := by
        have a := sq (1-2*x)
        rw [show (1-2*x)*(1-2*x)=1-4*(x*(1-x)) by (refine proveDec (fun hcontra => ?_); grind)] at a
        have b := scaleL (show 4*(x*(1-x)) ≤ 1 by (refine proveDec (fun hcontra => ?_); grind)) (Preorder.le_of_lt hp)
        rw [show x*(4*(x*(1-x)))=4*lam x by unfold lam; (refine proveDec (fun hcontra => ?_); grind)] at b
        (refine proveDec (fun hcontra => ?_); grind)
    have lo := prod_order (show (0:R) ≤ 1 by (refine proveDec (fun hcontra => ?_); grind)) (show 1 ≤ 2*(1-x) by (refine proveDec (fun hcontra => ?_); grind))
        (show (0:R) ≤ 1 by (refine proveDec (fun hcontra => ?_); grind)) (show 1 ≤ 2*(1-lam x) by (refine proveDec (fun hcontra => ?_); grind))
    have hi := prod_order (show 0 ≤ 1-x by (refine proveDec (fun hcontra => ?_); grind)) (show 1-x ≤ 1 by (refine proveDec (fun hcontra => ?_); grind))
        (show 0 ≤ 1-lam x by (refine proveDec (fun hcontra => ?_); grind)) (show 1-lam x ≤ 1 by (refine proveDec (fun hcontra => ?_); grind))
    have rr : 2 ≤ rate x ∧ rate x ≤ 8 := by
        rw [show 2*(1-x)*(2*(1-lam x))=4*((1-x)*(1-lam x)) by (refine proveDec (fun hcontra => ?_); grind)] at lo
        unfold rate
        (refine proveDec (fun hcontra => ?_); grind)
    have k : keep x = 1-8*(lam x*(1-lam x)) := by unfold keep rate lam; (refine proveDec (fun hcontra => ?_); grind)
    have hm := nn (show 0 ≤ 1-8*lam x by (refine proveDec (fun hcontra => ?_); grind)) (show 0 ≤ 7-8*lam x by (refine proveDec (fun hcontra => ?_); grind))
    rw [show (1-8*lam x)*(7-8*lam x)=7-64*(lam x*(1-lam x)) by (refine proveDec (fun hcontra => ?_); grind)] at hm
    have hn := nn hl (show 0 ≤ 1-lam x by (refine proveDec (fun hcontra => ?_); grind))
    (refine proveDec (fun hcontra => ?_); grind)

theorem density_bounds {x : R} (h : Width x) :
        1 ≤ density x ∧ density x ≤ 16 := by
    have r := rate_bounds h
    have l := prod_order (show (0:R) ≤ 2 by (refine proveDec (fun hcontra => ?_); grind)) r.1 zero_le_one
        (show 1 ≤ 1+keep x by (refine proveDec (fun hcontra => ?_); grind))
    have u := prod_order (show 0 ≤ rate x by (refine proveDec (fun hcontra => ?_); grind)) r.2.1
        (show 0 ≤ 1+keep x by (refine proveDec (fun hcontra => ?_); grind)) (show 1+keep x ≤ 2 by (refine proveDec (fun hcontra => ?_); grind))
    unfold density
    (refine proveDec (fun hcontra => ?_); grind)

theorem loss_formula (x : R) :
        loss x = 1-keep x*keep x ∧
        loss x = 16*lam x*(1-lam x)*(1-2*lam x)*(1-2*lam x) := by
    have k : x*x*rate x = 8*lam x*(1-lam x) := by unfold rate lam; (refine proveDec (fun hcontra => ?_); grind)
    unfold loss density keep
    rw [← Semiring.mul_assoc, k]
    constructor <;> (refine proveDec (fun hcontra => ?_); grind)

theorem loss_band {x : R} (h : Width x) : UnitBand (loss x) := by
    have p := density_bounds h
    have l : 0 ≤ loss x := nn (sq x) (by (refine proveDec (fun hcontra => ?_); grind))
    have u := (loss_formula x).1
    have := sq (keep x)
    exact ⟨l,by (refine proveDec (fun hcontra => ?_); grind)⟩

theorem coefficients {x : Nat → R} (h : Tends x 0) :
        Tends (fun i => rate (x i)) 8 ∧ Tends (fun i => keep (x i)) 1 ∧
        Tends (fun i => density (x i)) 16 ∧ Tends (fun i => loss (x i)) 0 := by
    have u := (fixed (1:R)).minus h
    have l := (h.times h).times u
    have r := (fixed (8:R)).times (u.times ((fixed (1:R)).minus l))
    rw [show (8:R)*((1-0)*(1-0*0*(1-0))) = 8 by (refine proveDec (fun hcontra => ?_); grind)] at r
    have k := (fixed (1:R)).minus ((h.times h).times r)
    rw [show (1:R)-0*0*8=1 by (refine proveDec (fun hcontra => ?_); grind)] at k
    have d := r.times ((fixed (1:R)).plus k)
    rw [show (8:R)*(1+1)=16 by (refine proveDec (fun hcontra => ?_); grind)] at d
    have a := (h.times h).times d
    rw [show (0:R)*0*16=0 by (refine proveDec (fun hcontra => ?_); grind)] at a
    exact ⟨r,k,d,a⟩

variable {x : Nat → R} {n : Nat → Nat} {t : R}

theorem theorem8 (H : Complete R) (hw : ∀ i, Width (x i)) (hx : Tends x 0)
        (ht : Tends (fun i => time (x i) (n i)) t) (ht0 : 0 ≤ t) :
        Tends (fun i => emission (loss (x i)) (n i)) (1-expNeg H (16*t)) := by
    obtain ⟨_,_,hd,hl⟩ := coefficients hx
    have a := ht.times hd
    rw [CommSemiring.mul_comm t 16] at a
    have b : Tends (fun i => (n i:R)*loss (x i)) (16*t) := by
        apply a.same
        intro i
        unfold time loss
        rw [Semiring.mul_assoc]
    have c := b.error.plus (b.times hl)
    rw [show (0:R)+16*t*0=0 by (refine proveDec (fun hcontra => ?_); grind)] at c
    exact Tends.squeeze c (fun i => window_error H (loss_band (hw i)) (n i)
        (nn (by (refine proveDec (fun hcontra => ?_); grind)) ht0))

def budget (x T S : R) := (T * (rate x * rate x) + keep x * S) / density x

def relative (x : R) (n : Nat) (D : R) :=
    ((n:R)*((1-keep x)*(1-keep x)) + keep x*D) / loss x

theorem positive_density {x : R} (h : Width x) : 0 < density x := by
    have := density_bounds h
    (refine proveDec (fun hcontra => ?_); grind)

theorem positive_loss {x : R} (h : Width x) : 0 < loss x :=
    mul_pos (mul_pos h.1 h.1) (positive_density h)

theorem change_scale {x S D : R} (h : Width x) (m : Nat) (e : S*(x*x)=D) :
        relative x m D = budget x (time x m) S := by
    unfold relative
    symm
    apply quotient (positive_loss h)
    have u : 1-keep x = x*x*rate x := by unfold keep; (refine proveDec (fun hcontra => ?_); grind)
    rw [u, ← e, loss, CommSemiring.mul_comm (x*x) (density x), ← Semiring.mul_assoc]
    unfold budget time
    rw [div_cancel (positive_density h)]
    (refine proveDec (fun hcontra => ?_); grind)

theorem budget_bounds {x T S : R} (h : Width x) (ht : 0 ≤ T) (hs : 0 ≤ S) :
        0 ≤ budget x T S ∧ budget x T S ≤ 64*T+S ∧ S ≤ 128*budget x T S := by
    have rr := rate_bounds h
    have dd := density_bounds h
    have dr := positive_density h
    have r0 : 0 ≤ rate x := by (refine proveDec (fun hcontra => ?_); grind)
    have a0 : 0 ≤ keep x := by (refine proveDec (fun hcontra => ?_); grind)
    have lo := nn ht (sq (rate x))
    have ls := nn a0 hs
    have b0 : 0 ≤ budget x T S := by
        unfold budget
        rw [Field.div_eq_mul_inv]
        exact nn (by (refine proveDec (fun hcontra => ?_); grind)) (Preorder.le_of_lt (invPositive dr))
    have b : budget x T S * density x = T*(rate x*rate x)+keep x*S :=
        div_cancel dr _
    have pl := scaleL dd.1 b0
    have pu := scaleL dd.2 b0
    have r8 := prod_order r0 rr.2.1 r0 rr.2.1
    have k8 := scaleL r8 ht
    have up := scaleR rr.2.2.2 hs
    have low := scaleR rr.2.2.1 hs
    rw [Semiring.mul_assoc (8:R) (keep x) S] at low
    rw [show T*((8:R)*8) = 64*T by (refine proveDec (fun hcontra => ?_); grind)] at k8
    (refine proveDec (fun hcontra => ?_); grind)

theorem corollary11_bounded {s : Nat → R}
        (hw : ∀ i, Width (x i)) (ht : Tends (fun i => time (x i) (n i)) t)
        (hs : ∀ i, 0 ≤ s i) :
        Bounded (fun i => budget (x i) (time (x i) (n i)) (s i)) ↔ Bounded s := by
    have h i := budget_bounds (hw i) (T := time (x i) (n i))
        (nn natCast_nonneg (sq (x i))) (hs i)
    constructor
    · rintro ⟨b,hb⟩
      refine ⟨128*b, ?_⟩
      intro i
      have u := hb i
      rw [mag_of_nonneg (h i).1] at u
      rw [mag_of_nonneg (hs i)]
      have := (h i).2.2
      (refine proveDec (fun hcontra => ?_); grind)
    · rintro ⟨b,hb⟩
      obtain ⟨k,hk⟩ := ht.bounded
      refine ⟨64*k+b, ?_⟩
      intro i
      rw [mag_of_nonneg (h i).1]
      have := (h i).2.1
      have := mag_bounds (time (x i) (n i))
      have := mag_bounds (s i)
      have := hk i
      have := hb i
      (refine proveDec (fun hcontra => ?_); grind)

theorem corollary11 {s : Nat → R} {L : R}
        (hw : ∀ i, Width (x i)) (hx : Tends x 0)
        (ht : Tends (fun i => time (x i) (n i)) t) (hs : Tends s L) :
        Tends (fun i => budget (x i) (time (x i) (n i)) (s i)) (4*t+L/16) := by
    obtain ⟨hr,ha,hd,_⟩ := coefficients hx
    have p := ((ht.times (hr.times hr)).plus (ha.times hs)).divided hd
        (by (refine proveDec (fun hcontra => ?_); grind)) (fun i => positive_density (hw i))
    have id : (t*(8*8)+1*L)/16 = 4*t+L/16 := by
        symm
        apply quotient (by (refine proveDec (fun hcontra => ?_); grind))
        have a := div_cancel (show (0:R)<16 by (refine proveDec (fun hcontra => ?_); grind)) L
        rw [show (4*t+L/16)*16=64*t+(L/16)*16 by (refine proveDec (fun hcontra => ?_); grind),a]
        (refine proveDec (fun hcontra => ?_); grind)
    rw [id] at p
    exact p

theorem relative_limit {s D : Nat → R} {L : R}
        (hw : ∀ i, Width (x i)) (hx : Tends x 0)
        (ht : Tends (fun i => time (x i) (n i)) t) (hs : Tends s L)
        (hd : ∀ i, s i*(x i*x i)=D i) :
        Tends (fun i => relative (x i) (n i) (D i)) (4*t+L/16) :=
    (corollary11 hw hx ht hs).same (fun i => (change_scale (hw i) (n i) (hd i)).symm)

end CNNA.D2
