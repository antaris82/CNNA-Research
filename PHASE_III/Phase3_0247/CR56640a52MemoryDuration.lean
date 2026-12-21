import Phase3_0247.CR56640a52PacketAge
import Phase3_0246.CR66c3a130ConeTime

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.MemoryDuration
open Energy PacketAge ResponseCone

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "P" => omegaHaarCompletion_reminimize
local notation "C" => ffDRPRegisterCut
local notation "R" => TreeR QStar

variable (p : N) (g : FFLateralSite)

def LocalRead (K : TreeN) (read : H p → TreeN) : Prop :=
    ∀ x y, (∀ b, E p (P p (C g b) x) = E p (P p (C g b) y)) →
      (∀ b k, TreeN.PathLE k K → sample p g x b k = sample p g y b k) → read x = read y

theorem finite_blind (h : g.arity = o) (f : TreeN) (a d : R) (K : TreeN)
    (read : H p → TreeN) (hr : LocalRead p g K read)
    (n m : TreeN) (hn : TreeN.PathLT K n) (hm : TreeN.PathLT K m) :
    read (orbit p g f a d n) = read (orbit p g f a d m) := by
    apply hr
    · intro b
      have u := ff_drp_forever_fixed_energy p g h f a d n
      have v := ff_drp_forever_fixed_energy p g h f a d m
      cases b
      · exact u.1.trans v.1.symm
      · exact u.2.trans v.2.symm
    · intro b k hk
      have ne (j : TreeN) (hj : TreeN.PathLT K j) : k ≠ j := by
          intro e
          rw [← e] at hj
          exact TreeN.lt_irrefl _ (TreeN.lt_of_le_of_lt hk hj)
      rw [sample_eq p g h,sample_eq p g h,ite_eq_right (ne n hn),ite_eq_right (ne m hm)]

def pairRead (F : R → R → R → R) (x y : H p) := F (B p x x) (B p x y) (B p y y)

def level (a d : R) := (a*a+d*d)*(𝟙+𝟙)

theorem off_diagonal (h : g.arity = o) (f : TreeN) (a d : R) (F : R → R → R → R)
    {i j : TreeN} (hij : TreeN.PathLT i j) :
    pairRead p F (orbit p g f a d i) (orbit p g f a d j) = F (level a d) 𝟘 (level a d) := by
    have ne : i ≠ j := fun e => TreeN.lt_irrefl _ (e ▸ hij : TreeN.PathLT j j)
    rw [pairRead,orbit_gram p g h,orbit_gram p g h,orbit_gram p g h,
        ite_eq_left rfl,ite_eq_right ne,ite_eq_left rfl,mul_zero]
    rfl

theorem additive_duration_zero (h : g.arity = o) (f : TreeN) (a d : R) (F : R → R → R → R)
    (ha : ∀ i j k, TreeN.PathLT i j → TreeN.PathLT j k →
        let x := orbit p g f a d
        pairRead p F (x i) (x k) = pairRead p F (x i) (x j) + pairRead p F (x j) (x k))
    {n m : TreeN} (hnm : TreeN.PathLT n m) :
    pairRead p F (orbit p g f a d n) (orbit p g f a d m) = 𝟘 := by
    have hn := TreeN.lt_succ_self m
    have he := ha n m (s m) hnm hn
    dsimp only at he
    rw [off_diagonal p g h f a d F (TreeN.lt_trans hnm hn),off_diagonal p g h f a d F hnm,
        off_diagonal p g h f a d F hn] at he
    rw [off_diagonal p g h f a d F hnm]
    have eq := congrArg (fun z => z + -F (level a d) 𝟘 (level a d)) he
    rw [add_neg_cancel,add_assoc,add_neg_cancel,add_zero] at eq
    exact eq.symm

def elapsed (u : R) : TreeN → R
    | [] => 𝟘
    | _ :: k => u + elapsed u k

theorem step (u : R) (k : TreeN) : elapsed u (s k) = u + elapsed u k := rfl

theorem accumulated (h : g.arity = o) (f : TreeN) (a d : R) (F : R → R → R → R)
    (t : TreeN → R) (start : t o = 𝟘)
    (tick : ∀ n, t (s n) = pairRead p F (orbit p g f a d n) (orbit p g f a d (s n)) + t n)
    (n : TreeN) : t n = elapsed (F (level a d) 𝟘 (level a d)) n := by
    induction n with
    | nil => exact start
    | cons c n ih =>
        cases c
        change t (s n) = _
        rw [tick,off_diagonal p g h f a d F (TreeN.lt_succ_self _),ih]
        rfl

theorem increasing (u : R) (hu : 𝟘 < u) {i j : TreeN} (h : TreeN.PathLT i j) :
    elapsed u i < elapsed u j := by
    induction h with
    | zero_lt c k =>
        have nonneg (n : TreeN) : 𝟘 ≤ elapsed u n := by
            induction n with
            | nil => exact TreeR.le_refl _
            | cons d n ih =>
                have hh := TreeR.add_le_add (TreeR.le_of_lt hu) ih
                rw [zero_add] at hh
                exact hh
        have h' := TreeR.add_lt_add_right (elapsed u k) hu
        rw [zero_add] at h'
        exact TreeR.lt_of_le_of_lt (nonneg k) h'
    | @succ_lt m n c d ih e =>
        have ht := TreeR.add_lt_add_right u e
        rw [add_comm _ u,add_comm (elapsed u n) u] at ht
        exact ht

def stamp (u : R) (n : TreeN) : NullPair := (elapsed u n,elapsed u n)

def Dated (x : H p) (L : Boost) (u : R) (z : NullPair) : Prop :=
    ∃ n, AtAge p g x n ∧ z = boost L (stamp u n)

theorem date_iff (h : g.arity = o) (f : TreeN) (a d : R) (hn : ¬ (a = 𝟘 ∧ d = 𝟘))
    (L : Boost) (u : R) (n : TreeN) (z : NullPair) :
    Dated p g (orbit p g f a d n) L u z ↔ z = boost L (stamp u n) := by
    constructor
    · rintro ⟨k,hk,hz⟩
      rwa [((age_iff p g h f a d n k).mp hk).1] at hz
    · exact fun hz => ⟨n,(age_iff p g h f a d n n).mpr ⟨rfl,hn⟩,hz⟩

theorem reaches_iff (L : Boost) (u : R) (hu : 𝟘 < u) (n m : TreeN) :
    reaches (boost L (stamp u n)) (boost L (stamp u m)) ↔ TreeN.PathLE n m := by
    rw [boost_iff]
    constructor
    · intro h
      apply TreeN.le_of_not_lt
      intro hm
      exact TreeR.lt_irrefl _ (TreeR.lt_of_le_of_lt h.1 (increasing u hu hm))
    · intro h
      rcases TreeN.lt_or_eq_or_gt n m with e|e|e
      · have hh := TreeR.le_of_lt (increasing u hu e)
        exact ⟨hh,hh⟩
      · rw [e]
        exact reaches_refl _
      · exact (TreeN.lt_irrefl _ (TreeN.lt_of_le_of_lt h e)).elim

theorem tick_interval (L : Boost) (u : R) (n : TreeN) :
    interval (boost L (stamp u n)) (boost L (stamp u (s n))) = u*u := by
    rw [boost_interval]
    unfold interval stamp
    dsimp only
    rw [step,add_assoc,add_neg_cancel,add_zero]

theorem scale_ambiguity (L K : Boost) (n : TreeN) :
    let a : R := 𝟙
    let d : R := 𝟙+𝟙
    (∀ i j, reaches (boost L (stamp a i)) (boost L (stamp a j)) ↔
        reaches (boost K (stamp d i)) (boost K (stamp d j))) ∧
    interval (boost L (stamp a n)) (boost L (stamp a (s n))) ≠
        interval (boost K (stamp d n)) (boost K (stamp d (s n))) := by
    have h : (𝟙 : R) < 𝟙+𝟙 := by
        have hx := TreeR.add_lt_add_right (𝟙 : R) TreeR.zero_lt_one
        rwa [zero_add] at hx
    have k := TreeR.lt_trans TreeR.zero_lt_one h
    dsimp only
    constructor
    · intro i j
      rw [reaches_iff L _ TreeR.zero_lt_one,reaches_iff K _ k]
    · rw [tick_interval,tick_interval,mul_one]
      have ht := TreeR.mul_lt_mul_of_pos_left k h
      rw [mul_one] at ht
      intro he
      rw [← he] at ht
      exact TreeR.lt_irrefl _ (TreeR.lt_trans h ht)

end LocalStar.Rootless.MemoryDuration
