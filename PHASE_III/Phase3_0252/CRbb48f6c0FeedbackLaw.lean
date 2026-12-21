import Phase3_0252.CRbb48f6c0EmissionBalance

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent CNNA.PairedRadiation CNNA.EmissionBalance
namespace CNNA.FeedbackLaw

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
local notation "T" => run p c b
local notation "R" => run p (swap c) b

def stronger (z : V p) : Bool → Prop
    | false => firstWins (atOut p c z o)
    | true => firstWins (atOut p (swap c) z o)

def follow : Bool → Bool → Bool
    | false, e => e
    | true, e => !e

def priority (weak : Bool) (z : V p) (e : Bool) : Prop :=
    stronger p c z (follow weak e)

def moves (weak : Bool) (z w : V p) : Prop :=
    ∃ e, priority p c weak z e ∧ w = applyOrder p c b e z

def follows (weak : Bool) (z : V p) (d : Seq) : Prop :=
    ∀ n, priority p c weak (orbit p c b d z (s n)) (d (s n))

def orders (weak first : Bool) : Seq
    | [] => first
    | _ :: n => follow weak (orders weak first n)

theorem first_blank : atOut p c U o = (𝟘,𝟘) :=
    Prod.ext (cl104_gVU p c.g.first c.k c.ko _) (cl104_gVU p c.g.second c.k c.lo _)

theorem no_first_choice (weak d : Bool) : ¬priority p c weak U d := by
    unfold priority
    cases follow weak d with
    | false =>
        rw [stronger,first_blank]
        exact TreeR.lt_irrefl _
    | true =>
        have e : atOut p (swap c) U o = (𝟘,𝟘) := first_blank p (swap c)
        rw [stronger,e]
        exact TreeR.lt_irrefl _

theorem flip_twice (weak d : Bool) : follow weak (follow weak d) = d := by
    cases weak <;> cases d <;> rfl

theorem inverse_rule (weak d e : Bool) :
    follow weak e = d ↔ e = follow weak d := by
    constructor
    · intro h
      rw [← h,flip_twice]
    · intro h
      rw [h,flip_twice]

theorem stronger_unique (z : V p) (d e : Bool)
    (hd : stronger p c z d) (he : stronger p c z e) : d = e := by
    cases d <;> cases e
    · rfl
    · exact False.elim (TreeR.lt_irrefl _ (TreeR.lt_trans hd he))
    · exact False.elim (TreeR.lt_irrefl _ (TreeR.lt_trans hd he))
    · rfl

theorem moves_unique (weak : Bool) (z w v : V p)
    (hw : moves p c b weak z w) (hv : moves p c b weak z v) : w = v := by
    obtain ⟨d,hd,rfl⟩ := hw
    obtain ⟨e,he,rfl⟩ := hv
    have H := congrArg (follow weak) (stronger_unique p c z _ _ hd he)
    rw [flip_twice,flip_twice] at H
    rw [H]

theorem stronger_step (z : V p) (he : emptySlots p c z) (hz : 𝟘 < stock p c z)
    (d e : Bool) : stronger p c (applyOrder p c b d z) e ↔ e = d := by
    have h : stronger p c (applyOrder p c b d z) d := by
        cases d with
        | false => exact (single_order p c b false z he hz).mpr rfl
        | true => exact (single_order p (swap c) b false z (swap_empty p c z he) hz).mpr rfl
    exact ⟨fun h' => stronger_unique p c _ _ _ h' h,fun hh => hh.symm ▸ h⟩

theorem strict_next (weak : Bool) (z : V p) (he : emptySlots p c z) (hz : 𝟘 < stock p c z)
    (d e : Bool) : priority p c weak (applyOrder p c b d z) e ↔ e = follow weak d := by
    rw [priority,stronger_step p c b z he hz,inverse_rule]

theorem step_iff (weak : Bool) (d : Seq) (z : V p) (hc : clean p c z)
    (he : emptySlots p c z) (hz : 𝟘 < stock p c z) (n : TreeN) (e : Bool) :
    priority p c weak (orbit p c b d z (s n)) e ↔ e = follow weak (d n) :=
    strict_next p c b weak _ (history p c b d z hc he n).2.1
        (stock_pos p c b d z hc he hz n) (d n) e

theorem follows_iff (weak : Bool) (d : Seq) (z : V p) (hc : clean p c z)
    (he : emptySlots p c z) (hz : 𝟘 < stock p c z) :
    follows p c b weak z d ↔ ∀ n, d (s n) = follow weak (d n) := by
    exact ⟨fun h n => (step_iff p c b weak d z hc he hz n _).mp (h n),
        fun h n => (step_iff p c b weak d z hc he hz n _).mpr (h n)⟩

theorem weaker_iff (d : Seq) (z : V p) (hc : clean p c z)
    (he : emptySlots p c z) (hz : 𝟘 < stock p c z) :
    follows p c b true z d ↔ ∀ n, d (s n) = !(d n) :=
    follows_iff p c b true d z hc he hz

theorem stronger_iff (d : Seq) (z : V p) (hc : clean p c z)
    (he : emptySlots p c z) (hz : 𝟘 < stock p c z) :
    follows p c b false z d ↔ ∀ n, d (s n) = d n :=
    follows_iff p c b false d z hc he hz

theorem witness (weak first : Bool) (z : V p) (hc : clean p c z)
    (he : emptySlots p c z) (hz : 𝟘 < stock p c z) :
    follows p c b weak z (orders weak first) :=
    (follows_iff p c b weak _ z hc he hz).mpr (fun _ => rfl)

theorem unique (weak first : Bool) (d : Seq) (z : V p) (hc : clean p c z)
    (he : emptySlots p c z) (hz : 𝟘 < stock p c z) (h0 : d o = first)
    (hd : follows p c b weak z d) (n : TreeN) : d n = orders weak first n := by
    have h := (follows_iff p c b weak d z hc he hz).mp hd
    induction n with
    | nil => exact h0
    | cons i n ih =>
        cases i
        exact (h n).trans (congrArg (follow weak) ih)

theorem autonomous (weak first : Bool) (z : V p) (hc : clean p c z)
    (he : emptySlots p c z) (hz : 𝟘 < stock p c z) (n : TreeN) :
    let w := orbit p c b (orders weak first) z
    moves p c b weak (w (s n)) (w (s (s n))) :=
    ⟨orders weak first (s n),witness p c b weak first z hc he hz n,rfl⟩

theorem compares (first : Bool) (n : TreeN) :
    let x := orbit p c b (orders true first) U n
    let y := orbit p c b (orders false first) U n
    B p x x = 𝟙 ∧ B p y y = 𝟙 ∧ stock p c x = stock p c y ∧
        window n (slot p c x) = window n (slot p c y) := by
    obtain ⟨h,_,w⟩ := insensitive p c b (orders true first) (orders false first)
        U (bank_clean p c) (bank_empty p c) n
    exact ⟨(total p c b _ U U n).trans (cl104_gUU _ _ _),
        (total p c b _ U U n).trans (cl104_gUU _ _ _),h,w⟩

theorem two_signs :
    let x := orbit p c b (orders true false) U (s (s o))
    let y := orbit p c b (orders true true) U (s (s o))
    area p c x = (a*(q*q))*(a*(q*q)) ∧ 𝟘 < area p c x ∧ area p c y = -area p c x := by
    obtain ⟨h,hp,hn,_⟩ := switched_bank p c b
    exact ⟨h,hp,hn⟩


theorem mirror (weak d : Bool) (z : V p) :
    priority p (swap c) weak z (!d) ↔ priority p c weak z d := by
    cases weak <;> cases d <;> exact Iff.rfl

theorem steady (first : Bool) (n : TreeN) : orders false first n = first := by
    induction n with
    | nil => rfl
    | cons h n ih => exact ih

theorem repeat_left (z : V p) (hc : clean p c z) (he : emptySlots p c z) :
    area p c (T (T z)) = 𝟘 := by
    rw [area,out_stream]
    exact constant_order p c b z hc he o (s o)

theorem exchange (z : V p) : area p (swap c) z = -(area p c z) := by
    change (atOut p c z (s o)).2*(atOut p c z o).1 +
        -((atOut p c z (s o)).1*(atOut p c z o).2) = -(area p c z)
    rw [area,PairedRadiation.wedge,neg_add,neg_neg,add_comm]

theorem repeat_zero (z : V p) (hc : clean p c z) (he : emptySlots p c z) (d : Bool) :
    area p c (applyOrder p c b d (applyOrder p c b d z)) = 𝟘 := by
    cases d with
    | false => exact repeat_left p c b z hc he
    | true =>
        have h := repeat_left p (swap c) b z (swap_clean p c z hc) (swap_empty p c z he)
        rw [exchange] at h
        change area p c (R (R z)) = 𝟘
        rw [← neg_neg (area _ _ _),h,neg_zero]

theorem locked (d : Seq) (z : V p) (hc : clean p c z)
    (he : emptySlots p c z) (hz : 𝟘 < stock p c z) (hd : follows p c b false z d)
    (n : TreeN) : area p c (orbit p c b d z (s (s n))) = 𝟘 := by
    have hh := history p c b d z hc he n
    change area p c (applyOrder p c b (d (s n)) (applyOrder p c b (d n) (orbit p c b d z n))) = _
    rw [(stronger_iff p c b d z hc he hz).mp hd n]
    exact repeat_zero p c b _ hh.1 hh.2.1 _

def intensity (z : V p) : F := ((a*(q*q))*(a*(q*q))) * stock p c z

def signed : Bool → F → F
    | false, x => x
    | true, x => -x

theorem cross_strength (z : V p) (hc : clean p c z) (he : emptySlots p c z) :
    area p c (R (T z)) = intensity p c b z := by
    rw [(opposite_areas p c b z hc he).1,intensity,stock]
    let i := PE.var o
    let j := PE.var (s o)
    let k := PE.var (s (s o))
    exact polyCheck_sound (lookup [a,q,B p U z]) (show polyCheck
        ((j*j)*((j*k)*(j*(i*(i*k))))) (((i*(j*j))*(i*(j*j)))*(k*k)) = true from by decide +kernel)

theorem crossed (z : V p) (hc : clean p c z) (he : emptySlots p c z) (d : Bool) :
    area p c (applyOrder p c b (!d) (applyOrder p c b d z)) = signed d (intensity p c b z) := by
    cases d with
    | false => exact cross_strength p c b z hc he
    | true =>
        exact (opposite_areas p c b z hc he).2.trans (congrArg (fun x : F => -x)
            (cross_strength p c b z hc he))

theorem alternating_area (d : Seq) (z : V p) (hc : clean p c z)
    (he : emptySlots p c z) (hz : 𝟘 < stock p c z) (hd : follows p c b true z d)
    (n : TreeN) :
    let w := orbit p c b d z
    𝟘 < intensity p c b (w n) ∧ area p c (w (s (s n))) = signed (d n) (intensity p c b (w n)) := by
    have hh := history p c b d z hc he n
    have ht := SourceRecordBirth.theta_pos b
    refine ⟨TreeR.mul_pos (TreeR.mul_pos ht ht) (stock_pos p c b d z hc he hz n),?_⟩
    change area p c (applyOrder p c b (d (s n)) (applyOrder p c b (d n) (orbit p c b d z n))) = _
    rw [(weaker_iff p c b d z hc he hz).mp hd n]
    exact crossed p c b _ hh.1 hh.2.1 _

theorem intensity_step (d : Bool) (z : V p) (he : emptySlots p c z) :
    intensity p c b (applyOrder p c b d z) = ((a*a)*(a*a)) * intensity p c b z := by
    unfold intensity stock
    rw [(transfer p c b d z he).1,← mul_assoc a a,square_factor (a*a),
        mul_left_comm _ ((a*a)*(a*a))]

theorem alternating_recurrence (d : Seq) (z : V p) (hc : clean p c z)
    (he : emptySlots p c z) (hz : 𝟘 < stock p c z) (hd : follows p c b true z d)
    (n : TreeN) :
    let w := orbit p c b d z
    area p c (w (s (s (s n)))) = -(((a*a)*(a*a)) * area p c (w (s (s n)))) := by
    dsimp only
    rw [(alternating_area p c b d z hc he hz hd (s n)).2,(alternating_area p c b d z hc he hz hd n).2,
        (weaker_iff p c b d z hc he hz).mp hd n]
    have e : intensity p c b (orbit p c b d z (s n)) =
            ((a*a)*(a*a)) * intensity p c b (orbit p c b d z n) :=
        intensity_step p c b (d n) _ (history p c b d z hc he n).2.1
    rw [e]
    cases d n with
    | false => rfl
    | true =>
        dsimp only [signed,Bool.not]
        rw [mul_neg,neg_neg]


theorem bank_positive : 𝟘 < stock p c U := by
    rw [stock,cl104_gUU,mul_one]
    exact TreeR.zero_lt_one

theorem signed_nonzero (d : Bool) (x : F) (hx : 𝟘 < x) : signed d x ≠ 𝟘 := by
    have hh : x ≠ 𝟘 := by
        intro h
        rw [h] at hx
        exact TreeR.lt_irrefl _ hx
    cases d with
    | false => exact hh
    | true =>
        intro h
        change -x = 𝟘 at h
        apply hh
        rw [← neg_neg x,h,neg_zero]

theorem detect (d : Seq) (z : V p) (hc : clean p c z)
    (he : emptySlots p c z) (hz : 𝟘 < stock p c z) (n : TreeN) :
    area p c (orbit p c b d z (s (s n))) = 𝟘 ↔ d (s n) = d n := by
    have hh := history p c b d z hc he n
    change area p c (applyOrder p c b (d (s n)) (applyOrder p c b (d n) (orbit p c b d z n))) = _ ↔ _
    constructor
    · intro h
      have ht := SourceRecordBirth.theta_pos b
      have hp : 𝟘 < intensity p c b (orbit p c b d z n) :=
          TreeR.mul_pos (TreeR.mul_pos ht ht) (stock_pos p c b d z hc he hz n)
      have hd : d (s n) = d n ∨ d (s n) = !(d n) := by
          cases d (s n) <;> cases d n <;> first | exact Or.inl rfl | exact Or.inr rfl
      cases hd with
      | inl e => exact e
      | inr e =>
          rw [e,crossed p c b _ hh.1 hh.2.1] at h
          exact False.elim (signed_nonzero _ _ hp h)
    · intro e
      rw [e]
      exact repeat_zero p c b _ hh.1 hh.2.1 _

theorem turn_data (d : Seq) (z : V p) (hc : clean p c z)
    (he : emptySlots p c z) (hz : 𝟘 < stock p c z) (n : TreeN)
    (hn : area p c (orbit p c b d z (s (s n))) ≠ 𝟘) :
    d (s n) = !(d n) ∧ area p c (orbit p c b d z (s (s n))) =
        signed (d n) (intensity p c b (orbit p c b d z n)) := by
    have ne := fun hh => hn ((detect p c b d z hc he hz n).mpr hh)
    have h : d (s n) = !(d n) := by
        cases e : d (s n) <;> cases f : d n <;> first | rfl | exact False.elim (ne (e.trans f.symm))
    refine ⟨h,?_⟩
    have hh := history p c b d z hc he n
    change area p c (applyOrder p c b (d (s n)) (applyOrder p c b (d n) (orbit p c b d z n))) = _
    rw [h,crossed p c b _ hh.1 hh.2.1]

theorem no_same_sign (d : Seq) (z : V p) (hc : clean p c z)
    (he : emptySlots p c z) (hz : 𝟘 < stock p c z) (n : TreeN) :
    let w := orbit p c b d z
    let x := area p c (w (s (s n)))
    let y := area p c (w (s (s (s n))))
    x ≠ 𝟘 → y ≠ 𝟘 → x*y < 𝟘 := by
    intro w x y hx hy
    obtain ⟨e,h⟩ := turn_data p c b d z hc he hz n hx
    have k := (turn_data p c b d z hc he hz (s n) hy).2
    have ht := SourceRecordBirth.theta_pos b
    have pos (j : TreeN) : 𝟘 < intensity p c b (orbit p c b d z j) :=
        TreeR.mul_pos (TreeR.mul_pos ht ht) (stock_pos p c b d z hc he hz j)
    have hm := TreeR.mul_pos (pos n) (pos (s n))
    have ha := TreeR.add_lt_add_right (-(intensity p c b (orbit p c b d z n) * intensity p c b (orbit p c b d z (s n)))) hm
    rw [zero_add,add_neg_cancel] at ha
    change x = _ at h
    change y = _ at k
    rw [h,k,e]
    cases d n <;> dsimp only [signed,Bool.not]
    · rw [mul_neg]
      exact ha
    · rw [neg_mul]
      exact ha

end CNNA.FeedbackLaw
