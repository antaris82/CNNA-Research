import Phase3_0256.CR91d2748cFiniteTurns
import Phase3_0255.CR20b40093MarkDynamics
import Phase3_0254.CR53d36368SingleOrbit

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent (Ports)
open CNNA.OrbitShift CNNA.PortHolonomy CNNA.FiniteTurns

namespace CNNA.StrongTurns

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "K" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "C" => r173RotationCoord
local notation "Q" => r73HaarSqDist
local notation "D" => omegaHaarCompletion_difference
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable (p : N) (c : Ports) (b : TreeN) (t : K) (weak : Bool)
local notation "r" => (cl104A b * cl104A b)
local notation "F" => MemoryLaw.drive p c b t weak
local notation "G" => MemoryLaw.inverse p c b t weak
local notation "J" => MovingSupport.Joint p c b t weak
local notation "H" => Span p c b t weak
local notation "R" => turn p c b t weak

theorem shrink (u : K) (k : TreeN) : ∃ j, u * ofQ (eps j) ≤ ofQ (eps k) := by
    have ep (i : TreeN) : (𝟘 : K) ≤ ofQ (eps i) := by
        rw [← ofQ_zero]
        exact ofQ_le_ofQ (eps_nonneg _)
    have h : ConvergesTo (fun n => ofQ (eps n) : TreeN → K) 𝟘 := by
        intro j
        refine ⟨j,fun n hn => ?_⟩
        rw [zero_add]
        have he := TreeR.add_le_add (ep n) (ep j)
        rw [zero_add] at he
        exact ⟨ofQ_le_ofQ (eps_le_eps hn),he⟩
    have hm := converges_mul (omegaRealConverges_constant u) h
    rw [mul_zero] at hm
    obtain ⟨j,hj⟩ := hm k
    have h' := (hj j (TreeN.le_refl j)).1
    rw [zero_add] at h'
    exact ⟨j,h'⟩

theorem combine (u v : K) (k : TreeN) (hu : u ≤ ofQ (eps (s (s k))))
    (hv : v ≤ ofQ (eps (s (s k)))) : omegaRealTwo*u + omegaRealTwo*v ≤ ofQ (eps k) := by
    rw [← omegaRealFourEps_shift k]
    exact TreeR.add_le_add (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg hu)
        (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg hv)

def Near (x : V p) : Prop := ∀ k : TreeN, ∃ y, H y ∧ Q p x y ≤ ofQ (eps k)

local notation "M" => Near p c b t weak

theorem exact_near {x : V p} (hx : H x) : M x := by
    intro k
    refine ⟨x,hx,?_⟩
    rw [MarkGap.sq,add_neg_cancel,← ofQ_zero]
    exact ofQ_le_ofQ (eps_nonneg k)

theorem invariant (ht : (𝟙+r)*t=𝟙) : Invariant p c b t weak M := by
    constructor
    · exact exact_near p c b t weak Acts.zero
    · intro x y hx hy k
      obtain ⟨z,hz,hxz⟩ := hx (s (s k))
      obtain ⟨w,hw,hyw⟩ := hy (s (s k))
      exact ⟨A p z w,Acts.add hz hw,TreeR.le_trans (p3h_sqdist_add_bound p x z y w)
        (combine _ _ k hxz hyw)⟩
    · intro u x hx k
      obtain ⟨j,hj⟩ := shrink (u*u) k
      obtain ⟨y,hy,hxy⟩ := hx j
      refine ⟨S p u y,Acts.scale u hy,?_⟩
      rw [p3h_sqdist_scale]
      exact TreeR.le_trans (TreeR.mul_le_mul_of_nonneg_left (omegaReal_square_nonneg u) hxy) hj
    · intro x hx k
      obtain ⟨y,hy,hxy⟩ := hx k
      refine ⟨F y,forward p c b t weak ht _ hy,?_⟩
      rw [MarkDynamics.distance p F (MemoryLaw.pair p c b t ht weak)]
      exact hxy
    · intro x hx k
      obtain ⟨y,hy,hxy⟩ := hx k
      refine ⟨G y,backward p c b t weak ht _ hy,?_⟩
      rw [MarkDynamics.distance p G (backward_pair p c b t weak ht)]
      exact hxy
    · intro xs x h hs k
      obtain ⟨j,hj⟩ := (r73_haarConverges_iff_sqDist p _ _).mp hs (s (s k))
      obtain ⟨y,hy,hxy⟩ := h j (s (s k))
      exact ⟨y,hy,TreeR.le_trans (p3j_sqdist_triangle_bound p x (xs j) y)
        (combine _ _ k (hj j (TreeN.le_refl j)) hxy)⟩

theorem approximate (ht : (𝟙+r)*t=𝟙) {x : V p} (hx : J x) (k : TreeN) :
    ∃ y, H y ∧ Q p x y ≤ ofQ (eps k) := by
    suffices h : M x from h k
    apply (SingleOrbit.joint_pulses p c b t weak ht x).mp hx M (invariant p c b t weak ht)
    rintro _ ⟨v,rfl⟩
    exact exact_near p c b t weak
        (endpoints p c b t weak r173RotationOne (Acts.mode o o v)).1

theorem stabilizes {d : C} {x y : V p} (ht : (𝟙+r)*t=𝟙) (h : Acts p c b t weak d x y) :
    ∃ j, ∀ q : C, r173RotationUnit q → ∃ z, Acts p c b t weak q x z ∧
        ∀ n, TreeN.PathLE j n → R q n x = z := by
    induction h with
    | zero =>
        exact ⟨o,fun q _ => ⟨Z p,.zero,fun n _ => fixed_normal p c b t weak q n _
            (fun _ _ _ => omegaHaarCompletion_pair_zero_left p _)⟩⟩
    | mode i j v =>
        exact ⟨TreeN.maxN i j,fun q _ => ⟨_,.mode i j v,fun n hn => orbit p c b t weak ht q i j n
            (TreeN.le_trans (TreeN.le_maxN_left _ _) hn)
            (TreeN.le_trans (TreeN.le_maxN_right _ _) hn) v⟩⟩
    | add _ _ h₁ h₂ =>
        obtain ⟨i,hi⟩ := h₁
        obtain ⟨j,hj⟩ := h₂
        refine ⟨TreeN.maxN i j,fun q hq => ?_⟩
        obtain ⟨u,hu,hu'⟩ := hi q hq
        obtain ⟨v,hv,hv'⟩ := hj q hq
        refine ⟨A p u v,.add hu hv,fun n hn => ?_⟩
        rw [FiniteTurns.add p c b t weak ht q hq,hu' n (TreeN.le_trans (TreeN.le_maxN_left _ _) hn),
            hv' n (TreeN.le_trans (TreeN.le_maxN_right _ _) hn)]
    | scale k _ ih =>
        obtain ⟨i,hi⟩ := ih
        refine ⟨i,fun q hq => ?_⟩
        obtain ⟨u,hu,hu'⟩ := hi q hq
        refine ⟨S p k u,.scale k hu,fun n hn => ?_⟩
        rw [FiniteTurns.scale p c b t weak ht q hq,hu' n hn]

theorem compare (x y : V p) (k : TreeN) (hxy : Q p x y ≤ ofQ (eps (s (s k))))
    (f g : V p → V p) (hf : MarkDynamics.isom p f) (hg : MarkDynamics.isom p g)
    (e : f y = g y) : Q p (f x) (g x) ≤ ofQ (eps k) := by
    apply TreeR.le_trans (p3j_sqdist_triangle_bound p _ (f y) _)
    rw [MarkDynamics.distance p f hf,e,MarkDynamics.distance p g hg,p3g_sqdist_symm p y x]
    exact combine _ _ k hxy hxy

theorem uniform_cauchy (ht : (𝟙+r)*t=𝟙) {x : V p} (hx : J x) (k : TreeN) :
    ∃ j, ∀ q : C, r173RotationUnit q → ∀ n m, TreeN.PathLE j n → TreeN.PathLE j m →
        Q p (R q n x) (R q m x) ≤ ofQ (eps k) := by
    obtain ⟨y,hy,hxy⟩ := approximate p c b t weak ht hx (s (s k))
    obtain ⟨j,hj⟩ := stabilizes p c b t weak ht hy
    refine ⟨j,fun q hq n m hn hm => ?_⟩
    obtain ⟨z,_,hz⟩ := hj q hq
    exact compare p x y k hxy (R q n) (R q m) (FiniteTurns.pair p c b t weak ht q hq n)
        (FiniteTurns.pair p c b t weak ht q hq m) ((hz n hn).trans (hz m hm).symm)

theorem cauchy (ht : (𝟙+r)*t=𝟙) (q : C) (hq : r173RotationUnit q)
    {x : V p} (hx : J x) (k : TreeN) :
    ∃ j, ∀ n m, TreeN.PathLE j n → TreeN.PathLE j m →
        Q p (R q n x) (R q m x) ≤ ofQ (eps k) := by
    obtain ⟨j,hj⟩ := uniform_cauchy p c b t weak ht hx k
    exact ⟨j,hj q hq⟩

theorem uniform_commute (ht : (𝟙+r)*t=𝟙) (f : V p → V p) (hf : MarkDynamics.isom p f)
    (ha : ∀ q, ∀ {x y}, Acts p c b t weak q x y → Acts p c b t weak q (f x) (f y))
    {x : V p} (hx : J x) (k : TreeN) :
    ∃ j, ∀ q : C, r173RotationUnit q → ∀ n m, TreeN.PathLE j n → TreeN.PathLE j m →
        Q p (R q n (f x)) (f (R q m x)) ≤ ofQ (eps k) := by
    obtain ⟨y,hy,hxy⟩ := approximate p c b t weak ht hx (s (s k))
    obtain ⟨i,hi⟩ := stabilizes p c b t weak ht hy
    obtain ⟨j,hj⟩ := stabilizes p c b t weak ht (ha _ hy)
    refine ⟨TreeN.maxN i j,fun q hq n m hn hm => ?_⟩
    obtain ⟨z,hz,hz'⟩ := hi q hq
    obtain ⟨w,hw,hw'⟩ := hj q hq
    apply compare p x y k hxy (fun u => R q n (f u)) (fun u => f (R q m u))
    · exact fun u v => (FiniteTurns.pair p c b t weak ht q hq n _ _).trans (hf u v)
    · exact fun u v => (hf _ _).trans (FiniteTurns.pair p c b t weak ht q hq m u v)
    · rw [hz' m (TreeN.le_trans (TreeN.le_maxN_left _ _) hm),
          hw' n (TreeN.le_trans (TreeN.le_maxN_right _ _) hn)]
      exact single_valued p c b t weak ht q hq hw (ha _ hz)

theorem uniform_both (ht : (𝟙+r)*t=𝟙) {x : V p} (hx : J x) (k : TreeN) :
    ∃ j, ∀ q : C, r173RotationUnit q → ∀ n m, TreeN.PathLE j n → TreeN.PathLE j m →
        Q p (R q n (F x)) (F (R q m x)) ≤ ofQ (eps k) ∧
        Q p (R q n (G x)) (G (R q m x)) ≤ ofQ (eps k) := by
    obtain ⟨i,hi⟩ := uniform_commute p c b t weak ht F (MemoryLaw.pair p c b t ht weak)
        (forward p c b t weak ht) hx k
    obtain ⟨j,hj⟩ := uniform_commute p c b t weak ht G (backward_pair p c b t weak ht)
        (backward p c b t weak ht) hx k
    refine ⟨TreeN.maxN i j,fun q hq n m hn hm => ?_⟩
    exact ⟨hi q hq n m (TreeN.le_trans (TreeN.le_maxN_left _ _) hn)
          (TreeN.le_trans (TreeN.le_maxN_left _ _) hm),
        hj q hq n m (TreeN.le_trans (TreeN.le_maxN_right _ _) hn)
          (TreeN.le_trans (TreeN.le_maxN_right _ _) hm)⟩

theorem vanishing (xs ys : TreeN → V p)
    (h : ∀ k, ∃ j, ∀ n, TreeN.PathLE j n → Q p (xs n) (ys n) ≤ ofQ (eps k)) :
    OmegaHaarCompletionConverges p (fun n => D p (xs n) (ys n)) (Z p) := by
    apply (r73_haarConverges_iff_sqDist p _ _).mpr
    intro k
    obtain ⟨j,hj⟩ := h k
    refine ⟨j,fun n hn => ?_⟩
    have he (z : V p) : D p z (Z p) = z := by
        apply omegaHaarCompletion_pair_ext p
        intro w
        rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,
            neg_zero,add_zero]
    rw [p3g_sqdist_symm,r73HaarSqDist,he]
    exact hj n hn

theorem commute_limit (ht : (𝟙+r)*t=𝟙) (q : C) (hq : r173RotationUnit q)
    {x : V p} (hx : J x) :
    OmegaHaarCompletionConverges p (fun n => D p (R q n (F x)) (F (R q n x))) (Z p) ∧
    OmegaHaarCompletionConverges p (fun n => D p (R q n (G x)) (G (R q n x))) (Z p) := by
    constructor
    · apply vanishing
      intro k
      obtain ⟨j,hj⟩ := uniform_both p c b t weak ht hx k
      exact ⟨j,fun n hn => (hj q hq n n hn hn).1⟩
    · apply vanishing
      intro k
      obtain ⟨j,hj⟩ := uniform_both p c b t weak ht hx k
      exact ⟨j,fun n hn => (hj q hq n n hn hn).2⟩

end CNNA.StrongTurns
