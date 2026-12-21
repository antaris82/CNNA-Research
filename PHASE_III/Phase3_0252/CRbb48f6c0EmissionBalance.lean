import Phase3_0251.CR270e0dabSwitchArea
import Phase3_0250.CL160NativeOutletLimit

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent CNNA.PairedRadiation CNNA.PaperFOutletLimit
namespace CNNA.EmissionBalance

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "Seq" => TreeN → Bool

set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable (p : N) (c : Ports) (b : TreeN)
local notation "U" => cl104U p c.g.first c.k
local notation "a" => cl104A b
local notation "q" => cl104Beta b
local notation "D" => cl104Pow (a*a)

def applyOrder (d : Bool) (z : V p) : V p :=
    match d with
    | false => run p c b z
    | true => run p (swap c) b z

def orbit (d : Seq) (z : V p) : TreeN → V p
    | [] => z
    | _ :: n => applyOrder p c b (d n) (orbit d z n)

def stock (z : V p) : F := B p U z * B p U z

def slot (z : V p) (j : TreeN) : F :=
    let v := atOut p c z j
    v.1*v.1 + v.2*v.2

def window : TreeN → (TreeN → F) → F
    | [], _ => 𝟘
    | _ :: n, f => f o + window n (fun i => f (s i))

def pulse (x : F) : F := (q*x)*(q*x) + (a*(q*x))*(a*(q*x))

theorem slot_is_energy (z : V p) (j : TreeN) :
    let w := write p c j (atOut p c z j)
    B p w w = slot p c z j :=
    gram p c j _ _

theorem transfer (d : Bool) (z : V p) (hz : emptySlots p c z) :
    let w := applyOrder p c b d z
    B p U w = a * (a * B p U z) ∧ slot p c w o = pulse b (B p U z) := by
    cases d with
    | false =>
        obtain ⟨hl,hu⟩ := forward p c b z hz
        refine ⟨hu,?_⟩
        dsimp only [applyOrder,slot]
        rw [hl]
        rfl
    | true =>
        obtain ⟨hl,hu⟩ := backward p c b z hz
        refine ⟨hu,?_⟩
        dsimp only [applyOrder,slot]
        rw [hl]
        exact add_comm _ _

theorem step_clean (d : Bool) (z : V p) (hz : clean p c z) :
    clean p c (applyOrder p c b d z) ∧ emptySlots p c (applyOrder p c b d z) := by
    cases d with
    | false => exact advance_clean p c b z hz
    | true =>
        obtain ⟨hc,he⟩ := advance_clean p (swap c) b z (swap_clean p c z hz)
        exact ⟨fun j => ⟨(hc j).2,(hc j).1⟩,he.2,he.1⟩

theorem shift (d : Bool) (z : V p) (j : TreeN) :
    slot p c (applyOrder p c b d z) (s j) = slot p c z j := by
    cases d <;> simp only [slot,applyOrder,out_stream,swap_out_stream]

theorem total (d : Seq) (z w : V p) (n : TreeN) :
    B p (orbit p c b d z n) (orbit p c b d w n) = B p z w := by
    induction n with
    | nil => rfl
    | cons h n ih =>
        rw [orbit,orbit]
        cases d n <;> simp only [applyOrder,preserved_pair,ih]

theorem history (d : Seq) (z : V p) (hc : clean p c z) (he : emptySlots p c z) (n : TreeN) :
    let w := orbit p c b d z n
    clean p c w ∧ emptySlots p c w ∧ B p U w = D n * B p U z := by
    induction n with
    | nil => exact ⟨hc,he,(one_mul _).symm⟩
    | cons h n ih =>
        cases h
        obtain ⟨h₁,h₂⟩ := step_clean p c b (d n) _ ih.1
        refine ⟨h₁,h₂,?_⟩
        change B p U (applyOrder p c b (d n) (orbit p c b d z n)) =
            ((a*a)*D n)*B p U z
        rw [(transfer p c b (d n) _ ih.2.1).1,ih.2.2,mul_assoc,mul_assoc]

theorem power_stock (d : Seq) (z : V p) (hc : clean p c z) (he : emptySlots p c z) (n : TreeN) :
    stock p c (orbit p c b d z n) = (D n*D n)*stock p c z := by
    unfold stock
    rw [(history p c b d z hc he n).2.2,mul_assoc,
        mul_left_comm (B p U z) (D n),← mul_assoc]

theorem emitted (d : Seq) (z : V p) (hc : clean p c z) (he : emptySlots p c z) (n : TreeN) :
    slot p c (orbit p c b d z (s n)) o = pulse b (D n * B p U z) := by
    have hh := history p c b d z hc he n
    exact (transfer p c b (d n) _ hh.2.1).2.trans (congrArg (pulse b) hh.2.2)

theorem one_component (x : F) : (q*x)*(q*x) + (a*x)*(a*x) = x*x := by
    rw [mul_assoc,mul_left_comm x q,← mul_assoc,mul_assoc a x,
        mul_left_comm x a,← mul_assoc a a,← right_distrib,cl104_beta_sq,one_mul]

theorem split_energy (x : F) : pulse b x + (a*(a*x))*(a*(a*x)) = x*x := by
    unfold pulse
    rw [add_assoc,mul_left_comm a q,one_component,one_component]

theorem one_round (d : Bool) (z : V p) (he : emptySlots p c z) :
    let w := applyOrder p c b d z
    slot p c w o + stock p c w = stock p c z := by
    obtain ⟨hu,hs⟩ := transfer p c b d z he
    dsimp only [stock]
    rw [hu,hs,split_energy]

theorem snapshot (d : Seq) (z : V p) (hc : clean p c z) (he : emptySlots p c z) (n : TreeN) :
    let w := orbit p c b d z n
    window n (slot p c w) + stock p c w = stock p c z := by
    induction n with
    | nil => exact zero_add _
    | cons h n ih =>
        cases h
        dsimp only [orbit,window]
        have e := one_round p c b (d n) _ (history p c b d z hc he n).2.1
        rw [funext (shift p c b (d n) (orbit p c b d z n)),add_comm (slot p c _ o),add_assoc,e]
        exact ih

theorem square_factor (u v : F) : (u*v)*(u*v) = (u*u)*(v*v) := by
    rw [mul_assoc,mul_left_comm v u,← mul_assoc]

theorem q_visible (x : F) (hx : 𝟘 < x*x) : 𝟘 < (q*x)*(q*x) := by
    rw [square_factor]
    have hq : (𝟘 : F) < q*q := by
        rw [cl104_beta_sq_rational,← ofQ_zero]
        exact TreeR.ofQ_lt_ofQ (cl104_beta_sq_pos b)
    exact TreeR.mul_pos hq hx

theorem pulse_pos (x : F) (hx : 𝟘 < x*x) : 𝟘 < pulse b x := by
    have hh := TreeR.add_lt_add_right ((a*(q*x))*(a*(q*x))) (q_visible b x hx)
    rw [zero_add] at hh
    exact TreeR.lt_of_le_of_lt (c109_mul_self_nonneg _) hh

theorem stock_pos (d : Seq) (z : V p) (hc : clean p c z) (he : emptySlots p c z)
    (hz : 𝟘 < stock p c z) (n : TreeN) :
    𝟘 < stock p c (orbit p c b d z n) := by
    rw [power_stock p c b d z hc he]
    exact TreeR.mul_pos (TreeR.mul_pos (power_pos b n) (power_pos b n)) hz

theorem strict_loss (d : Seq) (z : V p) (hc : clean p c z) (he : emptySlots p c z)
    (hz : 𝟘 < stock p c z) (n : TreeN) :
    𝟘 < slot p c (orbit p c b d z (s n)) o ∧
    stock p c (orbit p c b d z (s n)) < stock p c (orbit p c b d z n) := by
    have hh := history p c b d z hc he n
    have hp : 𝟘 < slot p c (orbit p c b d z (s n)) o := by
        change 𝟘 < slot p c (applyOrder p c b (d n) (orbit p c b d z n)) o
        rw [(transfer p c b (d n) _ hh.2.1).2]
        exact pulse_pos b _ (stock_pos p c b d z hc he hz n)
    have h := TreeR.add_lt_add_right (stock p c (orbit p c b d z (s n))) hp
    have bal : slot p c (orbit p c b d z (s n)) o + stock p c (orbit p c b d z (s n)) =
        stock p c (orbit p c b d z n) := one_round p c b (d n) _ hh.2.1
    rw [zero_add,bal] at h
    exact ⟨hp,h⟩

def firstEnergy (z : V p) : F := (atOut p c z o).1 * (atOut p c z o).1

theorem resolved_gap (z : V p) (he : emptySlots p c z) :
    let x := B p U z
    firstEnergy p c (run p c b z) =
        (q*(q*x))*(q*(q*x)) + firstEnergy p c (run p (swap c) b z) := by
    dsimp only [firstEnergy]
    rw [(forward p c b z he).1,(backward p c b z he).1]
    exact (one_component b (q*B p U z)).symm

theorem resolved_strict (z : V p) (he : emptySlots p c z) (hz : 𝟘 < stock p c z) :
    firstEnergy p c (run p (swap c) b z) < firstEnergy p c (run p c b z) := by
    have h := TreeR.add_lt_add_right (firstEnergy p c (run p (swap c) b z))
        (q_visible b _ (q_visible b _ hz))
    rw [zero_add,← resolved_gap p c b z he] at h
    exact h

theorem insensitive (d e : Seq) (z : V p) (hc : clean p c z) (he : emptySlots p c z)
    (n : TreeN) :
    stock p c (orbit p c b d z n) = stock p c (orbit p c b e z n) ∧
    slot p c (orbit p c b d z (s n)) o = slot p c (orbit p c b e z (s n)) o ∧
    window n (slot p c (orbit p c b d z n)) = window n (slot p c (orbit p c b e z n)) := by
    have u := (power_stock p c b d z hc he n).trans (power_stock p c b e z hc he n).symm
    have v := (emitted p c b d z hc he n).trans (emitted p c b e z hc he n).symm
    refine ⟨u,v,?_⟩
    have l := snapshot p c b d z hc he n
    dsimp only at l
    rw [u] at l
    exact add_right_cancel (l.trans (snapshot p c b e z hc he n).symm)

theorem stock_limit (d : Seq) (z : V p) (hc : clean p c z) (he : emptySlots p c z) :
    ConvergesTo (fun n => stock p c (orbit p c b d z n)) 𝟘 := by
    have h : ConvergesTo (fun n => D n) 𝟘 := fixed_tail_limit b
    have e := TreeR.converges_mul (TreeR.converges_mul h h) (omegaRealConverges_constant (stock p c z))
    rw [zero_mul,zero_mul] at e
    rw [funext (power_stock p c b d z hc he)]
    exact e

theorem window_limit (d : Seq) (z : V p) (hc : clean p c z) (he : emptySlots p c z) :
    ConvergesTo (fun n => window n (slot p c (orbit p c b d z n))) (stock p c z) := by
    have e := TreeR.converges_add (omegaRealConverges_constant (stock p c z))
        (TreeR.converges_neg (stock_limit p c b d z hc he))
    rw [neg_zero,add_zero] at e
    have h (n : TreeN) : window n (slot p c (orbit p c b d z n)) =
            stock p c z + -stock p c (orbit p c b d z n) := by
        have h₀ := snapshot p c b d z hc he n
        dsimp only at h₀
        rw [← h₀,add_assoc,add_neg_cancel,add_zero]
    rw [funext h]
    exact e

def firstWins (v : F × F) : Prop := v.2*v.2 < v.1*v.1

theorem single_order (d : Bool) (z : V p) (he : emptySlots p c z) (hz : 𝟘 < stock p c z) :
    firstWins (atOut p c (applyOrder p c b d z) o) ↔ d = false := by
    have h := resolved_strict p c b z he hz
    unfold firstEnergy at h
    rw [(forward p c b z he).1,(backward p c b z he).1] at h
    cases d with
    | false =>
        dsimp only [applyOrder]
        rw [(forward p c b z he).1]
        exact ⟨fun _ => rfl,fun _ => h⟩
    | true =>
        dsimp only [applyOrder]
        rw [(backward p c b z he).1]
        constructor
        · intro hh
          exact False.elim (TreeR.lt_irrefl _ (TreeR.lt_trans h hh))
        · intro hf
          cases hf

theorem travelled (d : Seq) (z : V p) (n j : TreeN) :
    atOut p c (orbit p c b d z (j + s n)) j = atOut p c (orbit p c b d z (s n)) o := by
    induction j with
    | nil => rfl
    | cons h j ih =>
        cases h
        change atOut p c (applyOrder p c b (d (j+s n)) (orbit p c b d z (j+s n))) (s j) = _
        cases d (j+s n) with
        | false => exact (out_stream p c b _ j).trans ih
        | true => exact (swap_out_stream p c b _ j).trans ih

theorem recover (d : Seq) (z : V p) (hc : clean p c z) (he : emptySlots p c z)
    (hz : 𝟘 < stock p c z) (n j : TreeN) :
    firstWins (atOut p c (orbit p c b d z (j + s n)) j) ↔ d n = false := by
    rw [travelled]
    exact single_order p c b (d n) _ (history p c b d z hc he n).2.1
        (stock_pos p c b d z hc he hz n)

theorem same_record (d e : Seq) (z w : V p)
    (hc : clean p c z) (he : emptySlots p c z) (hz : 𝟘 < stock p c z)
    (kc : clean p c w) (ke : emptySlots p c w) (kw : 𝟘 < stock p c w)
    (n j : TreeN)
    (hm : atOut p c (orbit p c b d z (j + s n)) j = atOut p c (orbit p c b e w (j + s n)) j) :
    d n = e n := by
    have h := recover p c b d z hc he hz n j
    rw [hm,recover p c b e w kc ke kw n j] at h
    cases hd : d n with
    | false => exact (h.mpr hd).symm
    | true =>
        cases hs : e n with
        | true => rfl
        | false =>
            have hh := h.mp hs
            rw [hd] at hh
            cases hh

end CNNA.EmissionBalance
