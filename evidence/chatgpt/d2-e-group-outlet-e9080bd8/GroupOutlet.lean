import Phase3_0212.CL104Outlet
import Phase3_0184.GenesisDRPProtectedBridge
import LocalStar.BarycentricRealFlow

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless LocalStar.SComplex
namespace CNNA.GroupOutlet

local notation "R" => TreeR QStar
local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair

def flux (p : N) (b n : TreeN) : R :=
  let t := cl104Tail p cl104WitnessSite cl104WitnessChild b n
  B p t t

theorem ledger (p : N) (b n : TreeN) :
    flux p b n = 𝟙 + -(cl104Pow (cl104A b) n * cl104Pow (cl104A b) n) :=
  cl104_tail_energy p _ _ cl104_witness_separate.1 cl104_witness_separate.2 b n

theorem escaped (p : N) (b n m : TreeN) :
    let t := cl104Tail p cl104WitnessSite cl104WitnessChild b n
    let y := cl104Orbit p cl104WitnessSite cl104WitnessChild b m t
    B p y y = flux p b n ∧ B p (cl104U p cl104WitnessSite cl104WitnessChild) y = 𝟘 := by
  dsimp only
  exact ⟨cl104_orbit_pair p _ _ cl104_witness_separate.1 b m _ _,
    (cl104_no_return p _ _ cl104_witness_separate.1 cl104_witness_separate.2 b _
      (cl104_tail_out p _ _ cl104_witness_separate.1 cl104_witness_separate.2 b n) m).2.2⟩

theorem pulse (p : N) (b : TreeN) : 𝟘 < flux p b (TreeN.succ TreeN.zero) := by
  rw [ledger, cl104_pow_succ, cl104_pow_zero, mul_one, ← cl104_beta_sq b,
    add_assoc, add_neg_cancel, add_zero, cl104_beta_sq_rational, ← ofQ_zero]
  exact TreeR.ofQ_lt_ofQ (cl104_beta_sq_pos b)

structure Station where
  pin : N
  site : FFLateralSite
  binary : site.arity = TreeN.zero
  drive : TreeN
  age : TreeN
  refLevel : R

def read (s : Station) (a d : R) (i : Bool) : R :=
  let p := s.pin
  let g := s.site
  let y := cnnaMemory_iter p (ffDRPProtectedRound p g s.drive) (TreeN.succ s.age)
    (ffDRPBank p g TreeN.zero [a+d,a + -d])
  omegaHaarCompletion_energy p (omegaHaarCompletion_reminimize p (ffDRPRegisterCut g i) y)

def signal (s : Station) (x : R) : Bool → R :=
  read s (absR x + x) (absR x + -x)

def Only (v : Bool → R) (i : Bool) : Prop := 𝟘 < v i ∧ v (!i) = 𝟘

theorem doublePos {x : R} (h : 𝟘 < x) : 𝟘 < x+x := by
  have t := TreeR.add_lt_add_right x h
  rw [zero_add] at t
  exact TreeR.lt_trans h t

theorem gainPos {x : R} (h : 𝟘 < x) : 𝟘 < x*x*(𝟙+𝟙) :=
  TreeR.mul_pos (TreeR.mul_pos h h) (doublePos TreeR.zero_lt_one)

theorem high (s : Station) {x : R} (h : 𝟘 < x) : Only (signal s x) false := by
  unfold signal
  rw [absR_of_nonneg (TreeR.le_of_lt h), add_neg_cancel]
  have e := ff_drp_forever_fixed_energy s.pin s.site s.binary s.drive (x+x) 𝟘 s.age
  change 𝟘 < read s (x+x) 𝟘 false ∧ read s (x+x) 𝟘 true = 𝟘
  unfold read
  dsimp only at e ⊢
  rw [e.1,e.2,zero_mul,zero_mul]
  exact ⟨gainPos (doublePos h),rfl⟩

theorem low (s : Station) {x : R} (h : 𝟘 < -x) : Only (signal s x) true := by
  unfold signal
  rw [← absR_neg x, absR_of_nonneg (TreeR.le_of_lt h), neg_add_cancel]
  have e := ff_drp_forever_fixed_energy s.pin s.site s.binary s.drive 𝟘 (-x + -x) s.age
  change 𝟘 < read s 𝟘 (-x + -x) true ∧ read s 𝟘 (-x + -x) false = 𝟘
  unfold read
  dsimp only at e ⊢
  rw [e.1,e.2,zero_mul,zero_mul]
  exact ⟨gainPos (doublePos h),rfl⟩

theorem diffPos {x y : R} (h : y < x) : 𝟘 < x + -y := by
  have t := TreeR.add_lt_add_right (-y) h
  rwa [add_neg_cancel] at t

def response (s : Station) (q : R) := signal s (q + -s.refLevel)

theorem above (s : Station) {q : R} (h : s.refLevel < q) :
    Only (response s q) false := high s (diffPos h)

theorem below (s : Station) {q : R} (h : q < s.refLevel) :
    Only (response s q) true := by
  apply low
  rw [neg_add,neg_neg,add_comm]
  exact diffPos h

theorem tie (s : Station) (i : Bool) : response s s.refLevel i = 𝟘 := by
  unfold response signal
  rw [add_neg_cancel,absR_zero,neg_zero,zero_add]
  have e := ff_drp_forever_fixed_energy s.pin s.site s.binary s.drive 𝟘 𝟘 s.age
  unfold read
  dsimp only at e ⊢
  cases i
  · rw [e.1,zero_mul,zero_mul]
  · rw [e.2,zero_mul,zero_mul]

theorem incompatible {v : Bool → R} (a : Only v false) (b : Only v true) : False := by
  have t := b.1
  rw [show v true = 𝟘 from a.2] at t
  exact TreeR.lt_irrefl _ t

def Complete {I : Type} (s : I → Station) (q : R) (i : Bool) : Prop :=
  ∀ j, Only (response (s j) q) i

def Exclusive {I : Type} (s : I → Station) (q : R) : Prop :=
  ∃ i, Complete s q i ∧ ∀ k, Complete s q k → k = i

theorem uniqueGroup {I : Type} (j : I) {s : I → Station} {q : R} {i : Bool}
    (h : Complete s q i) : Exclusive s q := by
  refine ⟨i,h,?_⟩
  intro k hk
  cases i <;> cases k
  · rfl
  · exact False.elim (incompatible (h j) (hk j))
  · exact False.elim (incompatible (hk j) (h j))
  · rfl

theorem separated {I : Type} (j : I) (s : I → Station) (p : N) (b n : TreeN)
    (lo hi : R) (bounds : ∀ k, lo ≤ (s k).refLevel ∧ (s k).refLevel ≤ hi)
    (gap : hi < 𝟙 + -(cl104Pow (cl104A b) n * cl104Pow (cl104A b) n) ∨
      𝟙 + -(cl104Pow (cl104A b) n * cl104Pow (cl104A b) n) < lo) :
    Exclusive s (flux p b n) := by
  rw [← ledger p b n] at gap
  cases gap with
  | inl h => exact uniqueGroup j (i := false) (fun k => above (s k) (TreeR.lt_of_le_of_lt (bounds k).2 h))
  | inr h => exact uniqueGroup j (i := true) (fun k => below (s k) (TreeR.lt_of_lt_of_le h (bounds k).1))

theorem mixed {I : Type} (s : I → Station) (j k : I) (q : R)
    (a : (s j).refLevel < q) (b : q < (s k).refLevel) :
    Only (response (s j) q) false ∧ Only (response (s k) q) true ∧ ¬ Exclusive s q := by
  have u := above (s j) a
  have v := below (s k) b
  refine ⟨u,v,?_⟩
  rintro ⟨i,h,_⟩
  cases i with
  | false => exact incompatible (h k) v
  | true => exact incompatible u (h j)

theorem rawDual (s : Station) (p : N) (b : TreeN) :
    let q := flux p b (TreeN.succ TreeN.zero)
    𝟘 < read s q q false ∧ 𝟘 < read s q q true := by
  let q := flux p b (TreeN.succ TreeN.zero)
  have e := ff_drp_forever_fixed_energy s.pin s.site s.binary s.drive q q s.age
  dsimp only
  unfold read
  dsimp only at e ⊢
  rw [e.1,e.2]
  exact ⟨gainPos (pulse p b),gainPos (pulse p b)⟩

def differenceRead (p : N) (b n : TreeN) (x y : R) : R :=
  let t := cl104Tail p cl104WitnessSite cl104WitnessChild b n
  let u := omegaHaarCompletion_scale p x t
  let v := omegaHaarCompletion_scale p y t
  B p u u + -B p v v

theorem contrast (p : N) (b n : TreeN) (x y : R) :
    differenceRead p b n x y = (x*x + -(y*y)) * flux p b n := by
  unfold differenceRead flux
  dsimp only
  rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
      omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
      right_distrib,neg_mul,mul_assoc,mul_assoc]

theorem driven {I : Type} (j : I) (s : I → Station) (p : N) (b : TreeN) (x y : R)
    (balanced : ∀ k, (s k).refLevel = 𝟘)
    (apart : y*y < x*x ∨ x*x < y*y) :
    Exclusive s (differenceRead p b (TreeN.succ TreeN.zero) x y) := by
  rw [contrast]
  cases apart with
  | inl h =>
    apply uniqueGroup j (i := false)
    intro k
    apply above
    rw [balanced k]
    exact TreeR.mul_pos (diffPos h) (pulse p b)
  | inr h =>
    apply uniqueGroup j (i := true)
    intro k
    apply below
    rw [balanced k]
    have t := TreeR.mul_pos (diffPos h) (pulse p b)
    have u := TreeR.add_lt_add_right ((x*x + -(y*y))*flux p b (TreeN.succ TreeN.zero)) t
    rw [zero_add,← right_distrib,add_assoc,← add_assoc (-(x*x)),neg_add_cancel,
        zero_add,add_neg_cancel,zero_mul] at u
    exact u

theorem equalDark {I : Type} (s : I → Station) (j : I) (p : N) (b n : TreeN) (x y : R)
    (balanced : ∀ k, (s k).refLevel = 𝟘) (eq : x*x = y*y) :
    ¬ Exclusive s (differenceRead p b n x y) := by
  rw [contrast,eq,add_neg_cancel,zero_mul]
  rintro ⟨i,h,_⟩
  have t := (h j).1
  have z := tie (s j) i
  rw [balanced j] at z
  rw [z] at t
  exact TreeR.lt_irrefl _ t

theorem bothInputs (p : N) (b n : TreeN) (x : R) :
    let g := cl104WitnessSite
    let k := cl104WitnessChild
    cl104Orbit p g k b n (omegaHaarCompletion_scale p x (cl104U p g k)) =
      omegaHaarCompletion_add p
        (omegaHaarCompletion_scale p x (omegaHaarCompletion_scale p (cl104Pow (cl104A b) n) (cl104U p g k)))
        (omegaHaarCompletion_scale p x (cl104Tail p g k b n)) := by
  dsimp only
  unfold cl104Orbit
  rw [cl104_iterate_scale p _ (cl104_step_scale p _ _ b)]
  rw [← cl104Orbit,cl104_orbit_u p _ _ cl104_witness_separate.1 cl104_witness_separate.2,
    omegaHaarCompletion_scale_add]

theorem axesAndSum (p : N) (b : TreeN) (s : Station) (hz : s.refLevel = 𝟘) :
    let q := differenceRead p b (TreeN.succ TreeN.zero)
    Only (response s (q 𝟙 𝟘)) false ∧ Only (response s (q 𝟘 𝟙)) true ∧
    ∀ i, response s (q 𝟙 𝟙) i = 𝟘 := by
  dsimp only
  rw [contrast,contrast,contrast,one_mul,zero_mul,neg_zero,add_zero,zero_add,
    add_neg_cancel,one_mul,neg_mul,one_mul,zero_mul]
  refine ⟨above s ?_, below s ?_, ?_⟩
  · rw [hz]
    exact pulse p b
  · rw [hz]
    have t := TreeR.add_lt_add_right (-(flux p b (TreeN.succ TreeN.zero))) (pulse p b)
    rwa [zero_add,add_neg_cancel] at t
  · intro i
    exact hz ▸ tie s i

theorem delayed {I : Type} (s : I → Station) (p : N) (b n : TreeN)
    (delay : I → TreeN) (i : Bool)
    (h : Complete s (flux p b n) i) :
    ∀ k, let t := cl104Tail p cl104WitnessSite cl104WitnessChild b n
         let y := cl104Orbit p cl104WitnessSite cl104WitnessChild b (delay k) t
         Only (response (s k) (B p y y)) i := by
  intro k
  dsimp only
  rw [(escaped p b n (delay k)).1]
  exact h k

end CNNA.GroupOutlet
