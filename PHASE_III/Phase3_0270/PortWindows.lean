import Phase3_0270.WarmStart

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant
open CNNA.PaperETemporal CNNA.PaperETemporal.ElasticPort
open LocalStar.Rootless.PortBridge
namespace CNNA.PaperELimit.PortWindows

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "cn" => (natCast : TreeN → QStar)
local notation "N" => OmegaNode o

def halfLength (n : TreeN) : F := ofQ (cn n)*c109Half

def offset (m n : TreeN) : F :=
    eval (weightPrefix (stream (s m) false) n) + -halfLength n

def windowLaw (x y u v d : F) : Prop := gain*d = (u+v) + -(x+y)

private theorem half_sum (m n : TreeN) : midpoint (m+n) = midpoint m + halfLength n := by
  unfold midpoint halfLength
  rw [← TreeN.succ_add,natCast_add,ofQ_add,right_distrib]

theorem decomposition (m n : TreeN) :
    offset m n = shift (m+n) + -shift m := by
  have ht := difference (s m) n false
  rw [TreeN.succ_add] at ht
  change eval (weightPrefix weight (s m)) + eval (weightPrefix (stream (s m) false) n) =
    eval (weightPrefix weight (s (m+n))) at ht
  rw [(both_ledgers m).1,(both_ledgers (m+n)).1,half_sum,add_assoc,add_assoc] at ht
  have h := add_left_cancel ht
  apply add_left_cancel (a := shift m)
  unfold offset
  rw [← add_assoc,h,add_comm (halfLength n),add_assoc,add_neg_cancel,add_zero,
    add_left_comm (shift m),add_neg_cancel,add_zero]

theorem decode (p q : N) (m n : TreeN) :
    gain*offset m n =
      (portRead q (m+n) + portRead q (s (m+n))) + -(portRead p m + portRead p (s m)) := by
  have h := (endpoint_iff p m _).2 rfl
  have g := (endpoint_iff q (m+n) _).2 rfl
  rw [decomposition,left_distrib,mul_neg,h,g,add_sub_add_right]

theorem decode_iff (p q : N) (m n : TreeN) (d : F) :
    windowLaw (portRead p m) (portRead p (s m)) (portRead q (m+n))
      (portRead q (s (m+n))) d ↔ d = offset m n := by
  unfold windowLaw
  rw [← decode]
  have hn : gain ≠ 𝟘 := by
    intro he
    have hh := gain_pos
    rw [he] at hh
    exact TreeR.lt_irrefl _ hh
  exact ⟨TreeR.mul_left_cancel_of_ne hn,congrArg (fun x : F => gain*x)⟩

theorem ledgers (m n : TreeN) :
    eval (weightPrefix (stream (s m) false) n) = halfLength n + offset m n ∧
    eval (weightPrefix (stream (s m) true) n) = halfLength n + -offset m n := by
  have hh : halfLength n + halfLength n = ofQ (cn n) := by
    unfold halfLength
    rw [← left_distrib,← halfR_agree,← ofQ_add,half_double,ofQ_one,mul_one]
  have ha : eval (weightPrefix (stream (s m) false) n) = halfLength n + offset m n := by
    unfold offset
    rw [add_left_comm,add_neg_cancel,add_zero]
  refine ⟨ha,?_⟩
  apply add_left_cancel (a := eval (weightPrefix (stream (s m) false) n))
  rw [joint_prefix (translated_pair _),ha,add_add_add_comm,add_neg_cancel,add_zero,hh]

def account (r : TreeN) (i : Bool) (n : TreeN) : F :=
    let t := run 𝟘 (stream r i) n
    ofQ (cn t.1) + eval t.2

private theorem account_eq (r : TreeN) (i : Bool) (n : TreeN) :
    account r i n = eval (weightPrefix (stream r i) n) := by
  unfold account
  dsimp only
  rw [run_ledger,ofQ_zero,zero_add]

theorem cold (m n : TreeN) :
    account (s m) false n = halfLength n + offset m n ∧
    account (s m) true n = halfLength n + -offset m n := by
  rw [account_eq,account_eq]
  exact ledgers m n

theorem increment (r h n : TreeN) (i : Bool) :
    account r i (s h+n) + -account r i (s h) = account (s (r+h)) i n := by
  have hs := difference r (s h+n) i
  have hu := difference r (s h) i
  have hv := difference (r+s h) n i
  rw [TreeN.add_assoc] at hv
  rw [← hu,← hs,add_assoc] at hv
  have ha := add_left_cancel hv
  rw [TreeN.add_succ] at ha
  rw [account_eq,account_eq,account_eq,← ha,add_right_comm,add_neg_cancel,zero_add]

theorem counted (r n : TreeN) :
    countSum 𝟘 𝟘 (stream r false) (stream r true) (s n) = n := by
  have h := joint_ledger 𝟘 𝟘 (translated_pair r) (s n)
  rw [warm_balance,zero_add,add_zero,← TreeN.add_one,natCast_add,natCast_one,ofQ_add,ofQ_one] at h
  rw [TreeN.add_one] at h
  exact TOField.natCast_injective (ofQ_injective (add_right_cancel h))

theorem hidden (p q : N) (r h n : TreeN) (d : F)
    (hd : windowLaw (portRead p (r+h)) (portRead p (s (r+h)))
      (portRead q (r+h+n)) (portRead q (s (r+h+n))) d) :
    account r false (s h+n) + -account r false (s h) = halfLength n + d ∧
    account r true (s h+n) + -account r true (s h) = halfLength n + -d ∧
    residueSum 𝟘 𝟘 (stream r false) (stream r true) (s h+n) = 𝟙 ∧
    countSum 𝟘 𝟘 (stream r false) (stream r true) (s h+n) =
      countSum 𝟘 𝟘 (stream r false) (stream r true) (s h) + n ∧
    Exclusive 𝟘 𝟘 (stream r false) (stream r true) (s h+n) := by
  rw [(decode_iff p q (r+h) n d).mp hd,increment,increment,
    (cold (r+h) n).1,(cold (r+h) n).2,TreeN.succ_add,warm_balance,counted,counted]
  exact ⟨rfl,rfl,rfl,rfl,warm_selection r (h+n)⟩

theorem window_discrepancy {x y u v d X Y U V D : F}
    (h : windowLaw x y u v d) (g : windowLaw X Y U V D) :
    gain*d + -(gain*D) = ((u+ -U)+(v+ -V))+((X+ -x)+(Y+ -y)) := by
  rw [h,g,neg_add (U+V),neg_neg,add_add_add_comm,add_comm (-(x+y)),neg_add,neg_add,
    add_add_add_comm u v,add_add_add_comm X Y]

theorem window_stability {x y u v d X Y U V D e f j k : F}
    (h : windowLaw x y u v d) (g : windowLaw X Y U V D)
    (hx : band x X e) (hy : band y Y f) (hu : band u U j) (hv : band v V k) :
    band (gain*d) (gain*D) ((j+k)+(e+f)) := by
  unfold band
  rw [window_discrepancy h g,window_discrepancy g h]
  exact ⟨TreeR.add_le_add (TreeR.add_le_add hu.1 hv.1) (TreeR.add_le_add hx.2 hy.2),
    TreeR.add_le_add (TreeR.add_le_add hu.2 hv.2) (TreeR.add_le_add hx.1 hy.1)⟩

theorem four_errors (p q : N) (m n : TreeN) {x y u v d e : F}
    (h : windowLaw x y u v d)
    (hx : band x (portRead p m) e) (hy : band y (portRead p (s m)) e)
    (hu : band u (portRead q (m+n)) e) (hv : band v (portRead q (s (m+n))) e) :
    band (gain*d) (gain*offset m n) ((e+e)+(e+e)) := by
  exact window_stability h ((decode_iff p q m n _).2 rfl) hx hy hu hv

end CNNA.PaperELimit.PortWindows
