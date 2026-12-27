import Phase3_0269.SixArmWordLedger

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.JointStep CNNA.SixArmBudget CNNA.SixArmDecision CNNA.StreamSynthesis

namespace CNNA.SixArmStoredSynthesis

local notation "N" => OmegaNode TreeN.zero
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "A" => omegaHaarCompletion_add
local notation "B" => omegaHaarCompletion_pair
local notation "P" => inputPrefix
local infix:50 " ≤ₚ " => TreeN.PathLE

def flipLateral (g : FFLateralSite) : FFLateralSite :=
    { g with out := g.inlet, inlet := g.out, separate := Ne.symm g.separate }

def flipPair (g : FFPairedLateralSite) : FFPairedLateralSite where
    first := flipLateral g.first
    secondOut := g.secondIn
    secondIn := g.secondOut
    secondSeparate := Ne.symm g.secondSeparate
    outOut := g.inIn
    outIn := g.inOut
    inOut := g.outIn
    inIn := g.outOut

def flip (c : SixArm.Site) : SixArm.Site where
    g := flipPair c.g
    k := c.k
    ko := c.ki
    ki := c.ko
    lo := c.li
    li := c.lo
    l := c.l
    fo := c.fi
    fi := c.fo
    so := c.si
    si := c.so
    sep := c.sep

theorem flip_bank (p : N) (c : SixArm.Site) (x : V p) :
        SixArm.bank p (flip c) x = SixArm.bank p c x := rfl

theorem flip_tape (p : N) (c : SixArm.Site) (x : V p) (j : TreeN) :
        SixArm.inlet p (flip c) x (s (s j)) = SixArm.tape p c x j := rfl

theorem flip_inlet_zero (p : N) (c : SixArm.Site) (x : V p) :
        SixArm.inlet p (flip c) x o = SixArm.inlet p c x (s o) := rfl

theorem flip_inlet_one (p : N) (c : SixArm.Site) (x : V p) :
        SixArm.inlet p (flip c) x (s o) = SixArm.inlet p c x o := rfl

theorem flip_old (p : N) (c : SixArm.Site) (x : V p) (j : TreeN) :
        SixArm.tape p (flip c) x j = SixArm.inlet p c x (s (s j)) := rfl

def pad (a : Stream) : Stream := push czero (push czero a)

theorem pad_prefix (a : Stream) (n : TreeN) :
        P (pad a) (s (s n)) = P a n := by
    induction n with
    | nil =>
        change r173RotationNorm czero + (r173RotationNorm czero + 𝟘) = 𝟘
        unfold r173RotationNorm czero
        rw [zero_mul,zero_add,zero_add,zero_add]
    | cons d n ih =>
        cases d
        change r173RotationNorm (a n) + P (pad a) (s (s n)) = _
        rw [ih]
        rfl

theorem pad_admissible (a : Stream) (h : Admissible a) : Admissible (pad a) := by
    obtain ⟨⟨z,hz⟩,μ,hμ⟩ := h
    obtain ⟨v,hv⟩ := pair_name_exists czero
    refine ⟨⟨(fun j => match j with
        | [] => v
        | _::[] => v
        | _::_::i => z i),?_⟩,⟨fun k => s (s (μ k)),?_⟩⟩
    · intro j
      cases j with
      | nil => exact hv
      | cons d j =>
        cases j with
        | nil => exact hv
        | cons e j => exact hz j
    · intro k i j hi hj
      obtain ⟨m,hm⟩ := TreeN.exists_of_le hi
      obtain ⟨n,hn⟩ := TreeN.exists_of_le hj
      rw [hm,hn,TreeN.succ_add,TreeN.succ_add,TreeN.succ_add,TreeN.succ_add,
          pad_prefix,pad_prefix]
      exact hμ k _ _ (TreeN.le_add _ _) (TreeN.le_add _ _)

theorem drop_prefix (a : Stream) (n : TreeN) :
        P a (s (s n)) = P (fun j => a (s (s j))) n + P a (s (s o)) := by
    have h := prefix_concat a (s (s o)) n
    rw [TreeN.succ_add,TreeN.succ_add,TreeN.zero_add] at h
    exact h

theorem drop_admissible (a : Stream) (h : Admissible a) :
        Admissible (fun j => a (s (s j))) := by
    obtain ⟨⟨z,hz⟩,μ,hμ⟩ := h
    refine ⟨⟨(fun j => z (s (s j))),fun j => hz _⟩,⟨μ,?_⟩⟩
    intro k i j hi hj
    have h := hμ k (s (s i)) (s (s j))
        (TreeN.le_trans hi (TreeN.le_trans (TreeN.le_succ i) (TreeN.le_succ (s i))))
        (TreeN.le_trans hj (TreeN.le_trans (TreeN.le_succ j) (TreeN.le_succ (s j))))
    rw [drop_prefix a i,drop_prefix a j] at h
    let t := P a (s (s o))
    let l := P (fun j => a (s (s j))) i
    let r := P (fun j => a (s (s j))) j
    let e : F := ofQ (eps k)
    change l+t ≤ r+t+e at h
    rw [add_assoc r t e,add_comm t e,← add_assoc r e t] at h
    have hh := TreeR.add_le_add_right (-t) h
    rw [add_assoc l t (-t),add_assoc (r+e) t (-t),add_neg_cancel,add_zero,add_zero] at hh
    exact hh

theorem tape_admissible (p : N) (c : SixArm.Site) (x : V p) :
        Admissible (SixArm.tape p c x) := by
    have h := drop_admissible _ (admissible_inlet p (flip c) x)
    exact h

theorem flipped_blank (p : N) (c : SixArm.Site) (x : V p) (a : Stream)
        (hb : SixArm.bank p (flip c) x = czero)
        (hi : SixArm.inlet p (flip c) x = pad a)
        (ht : SixArm.tape p (flip c) x = fun _ => czero) :
        SixArm.bank p c x = czero ∧ SixArm.inlet p c x = (fun _ => czero) ∧
            SixArm.tape p c x = a := by
    refine ⟨(flip_bank p c x).symm.trans hb,?_,?_⟩
    · funext j
      cases j with
      | nil => exact (flip_inlet_one p c x).symm.trans (congrFun hi (s o))
      | cons d j =>
        cases j with
        | nil => exact (flip_inlet_zero p c x).symm.trans (congrFun hi o)
        | cons e j => exact (flip_old p c x j).symm.trans (congrFun ht j)
    · funext j
      exact (flip_tape p c x j).symm.trans (congrFun hi (s (s j)))

theorem tape_realization (p : N) (c : SixArm.Site) (a : Stream) (h : Admissible a) :
        ∃ x : V p, SixArm.bank p c x = czero ∧
            SixArm.inlet p c x = (fun _ => czero) ∧ SixArm.tape p c x = a := by
    obtain ⟨x,hb,hi,ht⟩ := (realization_iff p (flip c) czero (pad a)).2 (pad_admissible a h)
    exact ⟨x,flipped_blank p c x a hb hi ht⟩

theorem bank_add (p : N) (c : SixArm.Site) (x y : V p) :
        SixArm.bank p c (A p x y) =
        ((SixArm.bank p c x).1+(SixArm.bank p c y).1,
        (SixArm.bank p c x).2+(SixArm.bank p c y).2) := by
    unfold SixArm.bank
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right]

theorem inlet_add (p : N) (c : SixArm.Site) (x y : V p) (j : TreeN) :
        SixArm.inlet p c (A p x y) j =
        ((SixArm.inlet p c x j).1+(SixArm.inlet p c y j).1,
        (SixArm.inlet p c x j).2+(SixArm.inlet p c y j).2) := by
    rw [SixArm.incoming_coords,SixArm.incoming_coords,SixArm.incoming_coords,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right]

theorem tape_add (p : N) (c : SixArm.Site) (x y : V p) (j : TreeN) :
        SixArm.tape p c (A p x y) j =
        ((SixArm.tape p c x j).1+(SixArm.tape p c y j).1,
        (SixArm.tape p c x j).2+(SixArm.tape p c y j).2) := by
    unfold SixArm.tape
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right]

theorem joined_reads (p : N) (c : SixArm.Site) (x : C) (a v : Stream) (y z : V p)
        (hb : SixArm.bank p c y = x) (hi : SixArm.inlet p c y = a)
        (ht : SixArm.tape p c y = fun _ => czero)
        (zb : SixArm.bank p c z = czero) (zi : SixArm.inlet p c z = fun _ => czero)
        (zt : SixArm.tape p c z = v) :
        SixArm.bank p c (A p y z) = x ∧ SixArm.inlet p c (A p y z) = a ∧
            SixArm.tape p c (A p y z) = v := by
    refine ⟨?_,?_,?_⟩
    · rw [bank_add,hb,zb]
      unfold czero
      rw [add_zero,add_zero]
    · funext j
      rw [inlet_add,hi,zi]
      unfold czero
      rw [add_zero,add_zero]
    · funext j
      rw [tape_add,ht,zt]
      unfold czero
      rw [zero_add,zero_add]

theorem two_streams (p : N) (c : SixArm.Site) (x : C) (a v : Stream) :
        (∃ y : V p, SixArm.bank p c y = x ∧ SixArm.inlet p c y = a ∧
            SixArm.tape p c y = v) ↔ Admissible a ∧ Admissible v := by
    constructor
    · rintro ⟨y,_,ha,hv⟩
      rw [← ha,← hv]
      exact ⟨admissible_inlet p c y,tape_admissible p c y⟩
    · rintro ⟨ha,hv⟩
      obtain ⟨y,hb,hi,ht⟩ := (realization_iff p c x a).2 ha
      obtain ⟨z,zb,zi,zt⟩ := tape_realization p c v hv
      exact ⟨A p y z,joined_reads p c x a v y z hb hi ht zb zi zt⟩

def front (a : Stream) (n : TreeN) : Stream :=
    fun j => if TreeN.PathLT j n then a j else czero

theorem finite_joint (p : N) (c : SixArm.Site) (x : C) (a v : Stream) (n m : TreeN) :
        ∃ y : V p, SixArm.bank p c y = x ∧ SixArm.inlet p c y = front a n ∧
            SixArm.tape p c y = front v m := by
    let y := preparePrefix p c x a n
    let z := preparePrefix p (flip c) czero (pad v) (s (s m))
    obtain ⟨hb,ht,hf,hr⟩ := omega_prefix_realization p c x a n
    obtain ⟨fb,ft,ff,fr⟩ := omega_prefix_realization p (flip c) czero (pad v) (s (s m))
    have hi : SixArm.inlet p c y = front a n := by
        funext j
        unfold front
        by_cases h : TreeN.PathLT j n
        · rw [ite_eq_left h]; exact hf j h
        · rw [ite_eq_right h]; exact hr j (TreeN.le_of_not_lt h)
    have fi : SixArm.inlet p (flip c) z = pad (front v m) := by
        funext j
        cases j with
        | nil => exact ff o (TreeN.zero_lt_succ _)
        | cons d j =>
          cases d
          cases j with
          | nil => exact ff (s o) (TreeN.PathLT.succ_lt _ _ (TreeN.zero_lt_succ _))
          | cons e j =>
            cases e
            change SixArm.inlet p (flip c) z (s (s j)) = front v m j
            unfold front
            by_cases h : TreeN.PathLT j m
            · rw [ite_eq_left h]
              exact ff (s (s j)) (TreeN.PathLT.succ_lt _ _ (TreeN.PathLT.succ_lt _ _ h))
            · rw [ite_eq_right h]
              exact fr (s (s j)) (TreeN.PathLE.succ_le _ _ (TreeN.PathLE.succ_le _ _ (TreeN.le_of_not_lt h)))
    obtain ⟨zb,zi,zt⟩ := flipped_blank p c z (front v m) fb fi ft
    exact ⟨A p y z,joined_reads p c x (front a n) (front v m) y z hb hi ht zb zi zt⟩

theorem two_streams_modulus (p : N) (c : SixArm.Site) (x : C) (a v : Stream)
        (ha : Admissible a) (hv : Admissible v) :
        ∃ μ ν : TreeN → TreeN, ∃ y : V p,
        RCauchyMod (P a) μ ∧ RCauchyMod (P (pad v)) ν ∧
        SixArm.bank p c y = x ∧ SixArm.inlet p c y = a ∧ SixArm.tape p c y = v ∧
        ∀ k n m, μ (s (s k)) ≤ₚ n → ν (s (s k)) ≤ₚ m →
        r73HaarSqDist p y
            (A p (preparePrefix p c x a n) (preparePrefix p (flip c) czero (pad v) m))
            ≤ (ofQ (eps k) : F) := by
    have hv' := pad_admissible v hv
    obtain ⟨μ,hμ⟩ := ha.2
    obtain ⟨ν,hν⟩ := hv'.2
    obtain ⟨y,hy⟩ := synthesis p c x a ha
    obtain ⟨z,hz⟩ := synthesis p (flip c) czero (pad v) hv'
    obtain ⟨hb,hi,ht⟩ := limit_read p c x a y hy
    obtain ⟨fb,fi,ft⟩ := limit_read p (flip c) czero (pad v) z hz
    obtain ⟨zb,zi,zt⟩ := flipped_blank p c z v fb fi ft
    obtain ⟨eb,ei,et⟩ := joined_reads p c x a v y z hb hi ht zb zi zt
    refine ⟨μ,ν,A p y z,hμ,hν,eb,ei,et,?_⟩
    intro k n m hn hm
    have h₁ := exact_modulus p c x a y hy μ hμ (s (s k)) n hn
    have h₂ := exact_modulus p (flip c) czero (pad v) z hz ν hν (s (s k)) m hm
    have h := TreeR.le_trans
        (p3h_sqdist_add_bound p y (preparePrefix p c x a n) z
            (preparePrefix p (flip c) czero (pad v) m))
        (TreeR.add_le_add (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg h₁)
            (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg h₂))
    unfold omegaRealTwo at h
    rw [right_distrib,one_mul,CNNA.ReducedScores.half,CNNA.ReducedScores.half] at h
    exact h

theorem stored_shift (b : TreeN) (u : C) (w : State) (n j : TreeN) :
        (run b u w n).stored (n+j) = w.stored j := by
    induction n with
    | nil => rfl
    | cons d n ih =>
        cases d
        change (step b u (run b u w n)).stored (s (n+j)) = w.stored j
        rw [older,ih]

theorem old_tape_at (p : N) (c : SixArm.Site) (b : TreeN) (u : C)
        (hu : r173RotationUnit u) (x : V p) (n j : TreeN) :
        SixArm.tape p c (SixArm.path p c b u x n) (n+j) = SixArm.tape p c x j := by
    change (SixArm.read p c (SixArm.path p c b u x n)).stored (n+j) =
        (SixArm.read p c x).stored j
    rw [SixArm.read_path p c b u hu,stored_shift]

theorem sum_split (n m : TreeN) (f : TreeN → F) :
        SixArmWordLedger.sumEnergy (n+m) f =
            SixArmWordLedger.sumEnergy n f +
            SixArmWordLedger.sumEnergy m (fun j => f (n+j)) := by
    induction n generalizing f with
    | nil =>
        change SixArmWordLedger.sumEnergy m f = 𝟘 + SixArmWordLedger.sumEnergy m f
        rw [zero_add]
    | cons d n ih =>
        cases d
        change f o + SixArmWordLedger.sumEnergy (n+m) (fun j => f (s j)) =
            (f o + SixArmWordLedger.sumEnergy n (fun j => f (s j))) +
            SixArmWordLedger.sumEnergy m (fun j => f (s (n+j)))
        rw [ih,add_assoc]

theorem history_split (p : N) (c : SixArm.Site) (b : TreeN) (u : C)
        (hu : r173RotationUnit u) (x : V p) (n m : TreeN) (d : Bool) :
        SixArmWordLedger.packetTotal p c (SixArm.path p c b u x n) (n+m) d =
        SixArmWordLedger.packetTotal p c (SixArm.path p c b u x n) n d +
        SixArmWordLedger.packetTotal p c x m d := by
    unfold SixArmWordLedger.packetTotal
    rw [sum_split]
    have h : (fun j => omegaHaarCompletion_energy p
        (SixArm.project p c (SixArm.path p c b u x n) (n+j) d)) =
        (fun j => omegaHaarCompletion_energy p (SixArm.project p c x j d)) := by
        funext j
        cases d
        · rw [(SixArm.scores p c (SixArm.path p c b u x n) (n+j)).1,
            (SixArm.scores p c x j).1,old_tape_at p c b u hu x n j]
        · rw [(SixArm.scores p c (SixArm.path p c b u x n) (n+j)).2,
            (SixArm.scores p c x j).2,old_tape_at p c b u hu x n j]
    rw [h]

end CNNA.SixArmStoredSynthesis
