import Phase3_0267.FullLedger
import Phase3_0247.CR56640a52MemoryDuration

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.RegisterDuration
open ResponseCone PacketAge MemoryDuration

local notation "R" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "four" => s (s TreeN.two)
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion

theorem elapsed_add (u : R) (n k : TreeN) :
    elapsed u (n+k) = elapsed u n + elapsed u k := by
    induction n with
    | nil =>
        change elapsed u k = 𝟘 + elapsed u k
        rw [zero_add]
    | cons l n ih =>
        cases l
        change elapsed u (s n+k) = elapsed u (s n) + elapsed u k
        rw [TreeN.succ_add,MemoryDuration.step,MemoryDuration.step u n,ih,add_assoc]

theorem lag_interval (L : Boost) (u : R) (n k : TreeN) :
    interval (boost L (stamp u n)) (boost L (stamp u (n+k))) =
        elapsed u k * elapsed u k := by
    rw [boost_interval,interval,stamp,stamp]
    dsimp only
    rw [elapsed_add,add_comm (elapsed u n),add_assoc,add_neg_cancel,add_zero]

theorem dated_interval (p : N) (g : FFLateralSite) (h : g.arity = o) (f : TreeN)
    (a b : R) (hn : ¬ (a = 𝟘 ∧ b = 𝟘)) (L : Boost) (u : R) (n k : TreeN)
    (x y : NullPair) (hx : Dated p g (orbit p g f a b n) L u x)
    (hy : Dated p g (orbit p g f a b (n+k)) L u y) :
    interval x y = elapsed u k * elapsed u k := by
    rw [(date_iff p g h f a b hn L u n x).mp hx,
        (date_iff p g h f a b hn L u (n+k) y).mp hy,lag_interval]

theorem slot_eq (n : TreeN) : slot n = ffDRPBurstAge n := by
    induction n with
    | nil => rfl
    | cons l n ih =>
        cases l
        change s (s (slot n)) = s (s (ffDRPBurstAge n))
        rw [ih]

variable (p : N) (g : FFLateralSite) (f : TreeN)
local notation "c" => ffRecordSelfAmplitude g f
local notation "X" => PortBridge.run p g f

theorem split_run (h : g.arity = o) (hf : TreeN.PathLE g.arity f)
    (a b : R) (n : TreeN) :
    X a b (four+n) = omegaHaarCompletion_add p
        (orbit p g f ((-c)*a) (-((-c)*b)) n)
        (orbit p g f (c*c*c*a) (-(c*c*c*b)) (s n)) := by
    have e (x y : R) (k : TreeN) :
            orbit p g f x y k = ffDRPStored p g x y (slot k) :=
        ff_drp_protected_iterate p g h f x y k
    rw [e,e,slot_succ,slot_eq]
    exact ff_drp_source_calibrated_vectors p g h f hf a b n

theorem ages (h : g.arity = o) (hf : TreeN.PathLE g.arity f)
    (a b : R) (n j : TreeN) :
    AtAge p g (X a b (four+n)) j ↔
        (j = n ∧ ¬ ((-c)*a = 𝟘 ∧ -((-c)*b) = 𝟘)) ∨
        (j = s n ∧ ¬ (c*c*c*a = 𝟘 ∧ -(c*c*c*b) = 𝟘)) := by
    have add (x y : H p) (d : Bool) :
            sample p g (omegaHaarCompletion_add p x y) d j =
            sample p g x d j + sample p g y d j := by
        unfold sample
        rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_pair_add_right]
    rw [AtAge,split_run p g f h hf,add,add,sample_eq p g h,sample_eq p g h,
        sample_eq p g h,sample_eq p g h]
    by_cases hj : j = n
    · have hk : j ≠ s n := by
          intro e
          rw [hj] at e
          exact TreeN.lt_irrefl _ (e ▸ TreeN.lt_succ_self n : TreeN.PathLT (s n) (s n))
      rw [ite_eq_left hj,ite_eq_left hj,ite_eq_right hk,ite_eq_right hk,add_zero,add_zero]
      exact ⟨fun z => Or.inl ⟨hj,z⟩,fun z => z.elim (fun t => t.2) (fun t => (hk t.1).elim)⟩
    · rw [ite_eq_right hj,ite_eq_right hj,zero_add,zero_add]
      by_cases hk : j = s n
      · rw [ite_eq_left hk,ite_eq_left hk]
        exact ⟨fun z => Or.inr ⟨hk,z⟩,fun z => z.elim (fun t => (hj t.1).elim) (fun t => t.2)⟩
      · rw [ite_eq_right hk,ite_eq_right hk]
        exact ⟨fun z => (z ⟨rfl,rfl⟩).elim,
            fun z => z.elim (fun t => (hj t.1).elim) (fun t => (hk t.1).elim)⟩

theorem dates (h : g.arity = o) (hf : TreeN.PathLE g.arity f)
    (a b : R) (n : TreeN) (L : Boost) (u : R) (z : NullPair) :
    Dated p g (X a b (four+n)) L u z ↔
        (z = boost L (stamp u n) ∧ ¬ ((-c)*a = 𝟘 ∧ -((-c)*b) = 𝟘)) ∨
        (z = boost L (stamp u (s n)) ∧ ¬ (c*c*c*a = 𝟘 ∧ -(c*c*c*b) = 𝟘)) := by
    constructor
    · rintro ⟨j,hj,hz⟩
      rcases (ages p g f h hf a b n j).mp hj with ⟨rfl,hx⟩|⟨rfl,hx⟩
      · exact Or.inl ⟨hz,hx⟩
      · exact Or.inr ⟨hz,hx⟩
    · rintro (⟨hz,hx⟩|⟨hz,hx⟩)
      · exact ⟨n,(ages p g f h hf a b n n).mpr (Or.inl ⟨rfl,hx⟩),hz⟩
      · exact ⟨s n,(ages p g f h hf a b n (s n)).mpr (Or.inr ⟨rfl,hx⟩),hz⟩

theorem stamp_distinct (L : Boost) (u : R) (hu : 𝟘 < u) (n k : TreeN)
    (hk : TreeN.PathLT o k) : boost L (stamp u n) ≠ boost L (stamp u (n+k)) := by
    intro he
    have hi := lag_interval L u n k
    rw [← he,interval,add_neg_cancel,zero_mul] at hi
    have hp : 𝟘 < elapsed u k := increasing u hu hk
    have ht := TreeR.mul_pos hp hp
    rw [← hi] at ht
    exact TreeR.lt_irrefl _ ht

theorem marked_interval (L : Boost) (u : R) (n k : TreeN) (q r : NullPair) :
    let x := (boost L (stamp u n),q)
    let y := (boost L (stamp u (n+k)),r)
    square x y = elapsed u k * elapsed u k + -(transverse x y) := by
    dsimp only [square]
    rw [lag_interval]

theorem marked_future (L : Boost) (u : R) (hu : 𝟘 < u) (n k : TreeN) (q r : NullPair) :
    let x := (boost L (stamp u n),q)
    let y := (boost L (stamp u (n+k)),r)
    future x y ↔ transverse x y ≤ elapsed u k * elapsed u k := by
    dsimp only [future]
    rw [lag_interval,reaches_iff L u hu]
    exact ⟨fun h => h.2,fun h => ⟨TreeN.le_add n k,h⟩⟩

private theorem signs (x y : R) :
    (𝟘 < x + -y ↔ y < x) ∧ (x + -y = 𝟘 ↔ x = y) ∧ (x + -y < 𝟘 ↔ x < y) := by
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
    · intro h
      have hh := TreeR.add_lt_add_right y h
      rwa [zero_add,add_assoc,neg_add_cancel,add_zero] at hh
    · intro h
      have hh := TreeR.add_lt_add_right (-y) h
      rwa [add_neg_cancel] at hh
    · intro h
      have hh := congrArg (fun z : R => z+y) h
      rwa [add_assoc,neg_add_cancel,add_zero,zero_add] at hh
    · intro h
      rw [h,add_neg_cancel]
    · intro h
      have hh := TreeR.add_lt_add_right y h
      rwa [add_assoc,neg_add_cancel,add_zero,zero_add] at hh
    · intro h
      have hh := TreeR.add_lt_add_right (-y) h
      rwa [add_neg_cancel] at hh

theorem interval_classes (L : Boost) (u : R) (n k : TreeN) (q r : NullPair) :
    let x := (boost L (stamp u n),q)
    let y := (boost L (stamp u (n+k)),r)
    let d := elapsed u k * elapsed u k
    (𝟘 < square x y ↔ transverse x y < d) ∧
    (square x y = 𝟘 ↔ d = transverse x y) ∧
    (square x y < 𝟘 ↔ d < transverse x y) := by
    dsimp only
    rw [marked_interval]
    exact signs _ _

theorem nonzero_dates (h : g.arity = o) (hf : TreeN.PathLE g.arity f)
    (hg : ffDRPRecordGain g f ≠ 𝟘) (a b : R) (hn : ¬ (a = 𝟘 ∧ b = 𝟘))
    (n : TreeN) (L : Boost) (u : R) (z : NullPair) :
    Dated p g (X a b (four+n)) L u z ↔
        z = boost L (stamp u n) ∨ z = boost L (stamp u (s n)) := by
    have hm := PortBridge.minus_c_ne g f hg
    have hc : c ≠ 𝟘 := by
        intro he
        exact hm ((congrArg Neg.neg he).trans neg_zero)
    have lit (x : R) (hx : x ≠ 𝟘) : ¬ (x*a = 𝟘 ∧ -(x*b) = 𝟘) := by
        rintro ⟨hl,hr⟩
        apply hn
        constructor
        · exact TreeR.mul_left_cancel_of_ne hx (hl.trans (mul_zero x).symm)
        · apply TreeR.mul_left_cancel_of_ne hx
          rw [mul_zero,← neg_neg (x*b),hr,neg_zero]
    rw [dates p g f h hf]
    constructor
    · exact fun hz => hz.elim (fun t => Or.inl t.1) (fun t => Or.inr t.1)
    · exact fun hz => hz.elim (fun t => Or.inl ⟨t,lit _ hm⟩)
          (fun t => Or.inr ⟨t,lit _ (TreeR.mul_ne_zero' (TreeR.mul_ne_zero' hc hc) hc)⟩)

theorem exact_intervals (h : g.arity = o) (hf : TreeN.PathLE g.arity f)
    (hg : ffDRPRecordGain g f ≠ 𝟘) (a b : R) (hn : ¬ (a = 𝟘 ∧ b = 𝟘))
    (n k : TreeN) (L : Boost) (u t : R) :
    let d := fun j => elapsed u j * elapsed u j
    (∃ x y, Dated p g (X a b (four+n)) L u x ∧
        Dated p g (X a b (four+(n+s k))) L u y ∧ interval x y = t) ↔
        t = d k ∨ t = d (s k) ∨ t = d (s (s k)) := by
    let w := fun j => boost L (stamp u j)
    let d := fun j => elapsed u j * elapsed u j
    have lo : interval (w (s n)) (w (n+s k)) = d k := by
        rw [TreeN.add_succ,← TreeN.succ_add]
        exact lag_interval L u _ _
    have mid : interval (w n) (w (n+s k)) = d (s k) := lag_interval L u _ _
    have mid' : interval (w (s n)) (w (s (n+s k))) = d (s k) := by
        rw [← TreeN.succ_add]
        exact lag_interval L u _ _
    have hi : interval (w n) (w (s (n+s k))) = d (s (s k)) := by
        rw [← TreeN.add_succ]
        exact lag_interval L u _ _
    have eq := nonzero_dates p g f h hf hg a b hn n L u
    have eq' := nonzero_dates p g f h hf hg a b hn (n+s k) L u
    constructor
    · rintro ⟨x,y,hx,hy,ht⟩
      rcases (eq x).mp hx with rfl|rfl <;> rcases (eq' y).mp hy with rfl|rfl
      · exact Or.inr (Or.inl (ht.symm.trans mid))
      · exact Or.inr (Or.inr (ht.symm.trans hi))
      · exact Or.inl (ht.symm.trans lo)
      · exact Or.inr (Or.inl (ht.symm.trans mid'))
    · rintro (ht|ht|ht)
      · exact ⟨_,_,(eq _).mpr (Or.inr rfl),(eq' _).mpr (Or.inl rfl),lo.trans ht.symm⟩
      · exact ⟨_,_,(eq _).mpr (Or.inl rfl),(eq' _).mpr (Or.inl rfl),mid.trans ht.symm⟩
      · exact ⟨_,_,(eq _).mpr (Or.inl rfl),(eq' _).mpr (Or.inr rfl),hi.trans ht.symm⟩

end LocalStar.Rootless.RegisterDuration
