import GroupingCheck
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless Energy
namespace CNNA.Twin
open CNNA.Lab CNNA.Cascade CNNA.Contact CNNA.Propagation
open CNNA.AutoPhase (site)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
local notation "o" => TreeN.zero
local notation "i" => TreeN.one
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "R" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "P" => omegaHaarCompletion_reminimize
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "M" => ffRecordMixedStep
local notation "T" => ffRecordTransverse
local notation "F" => ffDRPFuelVisible
local notation "C" => ffDRPBank
local notation "J" => ffDRPNext
local notation "O" => ffDRPEmit
variable (p : N)

def localState (g : FFLateralSite) (m : R) (bs : List R) :=
    A p (S p m (T p g i)) (C p g o bs)
def joint (xs : List R) (m n : R) (bs ds : List R) :=
    A p (A p (localState p site m bs) (localState p right n ds)) (Wave.train p xs)

theorem bankFix (g : FFLateralSite) (j : TreeN) (bs : List R) :
    P p (F g) (C p g j bs) = C p g j bs := by
    induction bs generalizing j with
    | nil => exact omegaHaarCompletion_reminimize_zero p _
    | cons a bs ih =>
        have e : P p (F g) (ffLateralOut p g (s j)) = ffLateralOut p g (s j) :=
            ff_buffer_read_same p g.node g.arity g.out _
        rw [ffDRPBank,omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,e,ih]

theorem fixed (g : FFLateralSite) (q : OmegaHaarAnchorIndex)
    (h : OmegaHaarAnchorLE (F g) q) (e : P p q (T p g i) = T p g i) (m : R) (bs : List R) :
    P p q (localState p g m bs) = localState p g m bs := by
    have r := omegaHaarCompletion_reminimize_nested_up p _ _ h (C p g o bs)
    rw [bankFix] at r
    rw [localState,omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,e,r]

theorem left (m : R) (bs : List R) :
    P p wide (localState p site m bs) = localState p site m bs :=
    fixed p site wide nested (internal p).1 m bs

theorem rhs (n : R) (ds : List R) :
    P p region (localState p right n ds) = localState p right n ds :=
    fixed p right region below.1 (onRight p).2 n ds

theorem zeroAcross (a b : OmegaHaarAnchorIndex) (x : H p) (e : P p b x = x)
    (h : R251EdgeDisjoint a b) : P p a x = Z p := by
    rw [← e]
    exact omegaHaarCompletion_reminimize_disjoint_zero p _ _ _ h

theorem cuts (xs : List R) (m n : R) (bs ds : List R) :
    let w := joint p xs m n bs ds
    P p wide w = localState p site m bs ∧ P p region w = localState p right n ds ∧
    P p feed w = Wave.train p xs ∧ P p lab w = w := by
    have l := wideQuiet p _ (left p m bs)
    have r := quietR p _ (rhs p n ds)
    have t : P p feed (Wave.train p xs) = Wave.train p xs := feedFixed p o xs
    have u := inside p feed covers.2.1 (Wave.train p xs)
    rw [t] at u
    have f : R251EdgeDisjoint wide feed := by
        apply r188SeparatedCones_disjoint
        exact omega_distinct_child_cones o site.node _ _ (by decide)
    have g : R251EdgeDisjoint region feed := by
        apply r188SeparatedCones_disjoint
        exact omega_distinct_child_cones o site.node _ _ (by decide)
    have d : R251EdgeDisjoint region wide := by
        apply r188SeparatedCones_disjoint
        exact omega_distinct_child_cones o site.node _ _ (by decide)
    simp only [joint,omegaHaarCompletion_reminimize_add,left,rhs,
        zeroAcross p _ _ _ (rhs p n ds) disjoint,zeroAcross p _ _ _ (left p m bs) d,
        zeroAcross p _ _ _ t f,zeroAcross p _ _ _ t g,l.2.1,r.2.1,t,l.1,r.1,u,
        omegaHaarCompletion_add_zero,omegaHaarCompletion_zero_add,and_self]

theorem emit (g : FFLateralSite) (h : TreeN.PathLE g.arity i) (x m : R) (bs : List R) :
    M p g i (A p (S p x (ffLateralOut p g o)) (localState p g m bs)) =
    localState p g (J g i x m) (O g i x m::bs) := by
    unfold localState
    rw [← omegaHaarCompletion_add_assoc]
    have a (v w : H p) : M p g i (A p v w) = A p (M p g i v) (M p g i w) := by
        unfold ffRecordMixedStep omegaHaarCompletion_responseStep
        rw [TransferCheck.reflAdd,TransferCheck.reflAdd,ff_lateral_limit_add]
    rw [a,ff_drp_port_step p g _ h,ff_drp_bank_advance p g _ h,ffDRPBank,
        omegaHaarCompletion_add_comm p (S p _ (ffLateralOut p g (s o))) (S p _ (T p g i)),
        omegaHaarCompletion_add_assoc]

theorem sz (a : R) : S p a (Z p) = Z p := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_zero_right,mul_zero]

theorem bankOnly (g : FFLateralSite) (h : TreeN.PathLE g.arity i) (m : R) (bs : List R) :
    P p (F g) (localState p g m bs) = C p g o bs := by
    have e : P p (F g) (T p g i) = Z p := ff_record_foreign_transverse_dark p g _ h
    rw [localState,omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
        e,bankFix,sz,omegaHaarCompletion_zero_add]

def memory (g : FFLateralSite) (w : H p) :=
    omegaHaarCompletion_difference p w (P p (F g) w)

theorem mem (g : FFLateralSite) (h : TreeN.PathLE g.arity i) (m : R) (bs : List R) :
    memory p g (localState p g m bs) = S p m (T p g i) := by
    rw [memory,bankOnly p g h,localState,cancel]

def send (g : FFLateralSite) (w : H p) :=
    link p 𝟙 (memory p g w)

def join (l r : H p) :=
    A p (A p (send p right r) (P p vis l)) (A p (send p site l) (P p portR r))

theorem exchange (m n : R) (bs ds : List R) :
    join p (localState p site m bs) (localState p right n ds) =
    A p (localState p site n bs) (localState p right m ds) := by
    have l := there p 𝟙
    have r := back p 𝟙 (one_mul _)
    rw [omegaHaarCompletion_scale_one] at l r
    have e (x : H p) (a : R) : link p 𝟙 (S p a x) = S p a (link p 𝟙 x) :=
        ff_outlet_rank_scale p _ _ _ _
    unfold join send vis portR
    rw [mem p right (by decide),mem p site (by decide),bankOnly p site (by decide),
        bankOnly p right (by decide),e,e]
    change A p (A p (S p n (link p 𝟙 (Y p))) _) (A p (S p m (link p 𝟙 (V p))) _) = _
    rw [l,r]
    rfl

def tail (w : H p) := P p feed (M p rail i w)

theorem release (x : R) (xs : List R) :
    tail p (Wave.train p (x::xs)) = Wave.train p xs := by
    have h : P p drain (ffLateralOut p rail o) = ffLateralOut p rail o :=
        ff_buffer_read_same p rail.node rail.arity rail.out o
    rw [tail,Wave.train,ff_drp_train_at_mouth,omegaHaarCompletion_reminimize_add,
        omegaHaarCompletion_reminimize_scale,zeroAcross p _ _ _ h split,feedFixed,
        sz,omegaHaarCompletion_zero_add]
    rfl

def step (w : H p) :=
    let input := P p feed w
    let l := M p site i (A p (S p (Wave.probe p input) (U p)) (P p wide w))
    let r := M p right i (A p (S p 𝟘 (X p)) (P p region w))
    A p (join p l r) (tail p input)

theorem law (x : R) (xs : List R) (m n : R) (bs ds : List R) :
    step p (joint p (x::xs) m n bs ds) =
    joint p xs (J right i 𝟘 n) (J site i x m) (O site i x m::bs) (O right i 𝟘 n::ds) := by
    obtain ⟨hl,hr,ht,_⟩ := cuts p (x::xs) m n bs ds
    unfold step
    dsimp only
    rw [hl,hr,ht,release,Wave.headRead p (Wave.initial p _),U,X,
        emit p site (by decide),emit p right (by decide),exchange]
    rfl

theorem archives (xs : List R) (m n : R) (bs ds : List R) :
    let w := joint p xs m n bs ds
    P p vis w = C p site o bs ∧ P p portR w = C p right o ds := by
    have h := cuts p xs m n bs ds
    dsimp only
    rw [← omegaHaarCompletion_reminimize_nested_down p _ _ nested, h.1,
        ← omegaHaarCompletion_reminimize_nested_down p _ _ below.1,h.2.1]
    exact ⟨bankOnly p site (by decide) m bs,bankOnly p right (by decide) n ds⟩

theorem cost (g : FFLateralSite) (h : TreeN.PathLE g.arity i) (m : R) (bs : List R) :
    E p (localState p g m bs) = m*m*E p (T p g i) + ffDRPSquareSum bs := by
    have f : P p (F g) (T p g i) = Z p := ff_record_foreign_transverse_dark p g _ h
    have e : B p (S p m (T p g i)) (C p g o bs) = 𝟘 := by
        rw [omegaHaarCompletion_pair_scale_left,← bankFix p g o bs,
            ← omegaHaarCompletion_reminimize_selfAdjoint,f,omegaHaarCompletion_pair_zero_left,mul_zero]
    rw [localState,sumEnergy p _ _ e,omegaHaarCompletion_energy_scale,ff_drp_bank_energy]

theorem total (xs : List R) (m n : R) (bs ds : List R) :
    E p (joint p xs m n bs ds) =
        (m*m*E p (V p)+ffDRPSquareSum bs) + (n*n*E p (V p)+ffDRPSquareSum ds)
        + ffDRPTrainInputEnergy xs := by
    have h := quietAdd p (wideQuiet p _ (left p m bs)) (quietR p _ (rhs p n ds))
    have f (x : H p) (e : quiet p x) : B p x (Wave.train p xs) = 𝟘 := by
        rw [Wave.train,← feedFixed p o xs,← omegaHaarCompletion_reminimize_selfAdjoint,
            e.2.1,omegaHaarCompletion_pair_zero_left]
    have w := normRight p
    rw [omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self] at w
    unfold Y at w
    rw [joint,sumEnergy p _ _ (f _ h),sumEnergy p _ _ (cross p _ _ (left p m bs) (rhs p n ds)),
        cost p site (by decide),cost p right (by decide),w,Wave.train,ff_drp_train_input_energy_exact]
    rfl

theorem localBalance (g : FFLateralSite) (h : g.arity = o) (x m : R) :
    O g i x m * O g i x m + J g i x m * J g i x m * E p (V p) =
    x*x + m*m*E p (V p) := by
    obtain ⟨f,k⟩ := ff_drp_binary_ternary_coeffs g h
    have e := (TransferCheck.balance p x m).symm
    unfold TransferCheck.outU TransferCheck.outV at e
    unfold ffDRPEmit ffDRPNext
    rw [f,k,mul_comm x (ofQ ffDRPCQ),mul_comm m (ofQ ffDRPDQ),mul_comm m (ofQ ffDRPCQ),
        mul_neg,mul_comm x omegaRealTwo,add_comm (-(omegaRealTwo*x))]
    rw [constants.1,constants.2] at e
    exact e

local instance : Std.Associative (fun x y : R => x+y) := ⟨add_assoc⟩
local instance : Std.Commutative (fun x y : R => x+y) := ⟨add_comm⟩
theorem ledger (x : R) (xs : List R) (m n : R) (bs ds : List R) :
    E p (step p (joint p (x::xs) m n bs ds)) = E p (joint p (x::xs) m n bs ds) := by
    have l := localBalance p site rfl x m
    have r := localBalance p right rfl 𝟘 n
    rw [zero_mul,zero_add] at r
    rw [law,total,total,ffDRPSquareSum,ffDRPSquareSum,ffDRPTrainInputEnergy,
        ← r]
    have sh (a b c d e f g : R) (h : a+b = c+d) (j k : R) :
        (e+(a+f))+(b+(g+j))+k = (d+f)+((g+e)+j)+(c+k) := by
        have u : (e+(a+f))+(b+(g+j))+k = (a+b)+(e+f+g+j+k) := by ac_rfl
        rw [u,h]
        ac_rfl
    exact sh _ _ _ _ _ _ _ l _ _

theorem pad (m n : R) (bs ds : List R) :
    joint p [] m n bs ds = joint p [𝟘] m n bs ds := by
    simp only [joint,Wave.train,ffDRPTrain,omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero]

def run : Nat → H p → H p
    | 0, w => w
    | t+1, w => run t (step p w)

theorem history (t : Nat) (xs : List R) (m n : R) (bs ds : List R) :
    let w := joint p xs m n bs ds
    let y := run p t w
    E p y = E p w ∧ ∃ us a b l r, y = joint p us a b (l++bs) (r++ds) ∧
        l.length = t ∧ r.length = t := by
    induction t generalizing xs m n bs ds with
    | zero => exact ⟨rfl,_,_,_,[],[],rfl,rfl,rfl⟩
    | succ t ih =>
        have one (x : R) (ys : List R) :
            let w := joint p (x::ys) m n bs ds
            let y := run p (t+1) w
            E p y = E p w ∧ ∃ us a b l r, y = joint p us a b (l++bs) (r++ds) ∧
                l.length = t+1 ∧ r.length = t+1 := by
            dsimp only
            rw [run]
            have h := ledger p x ys m n bs ds
            rw [law] at h
            rw [law]
            obtain ⟨e,us,a,b,l,r,f,g,j⟩ := ih ys (J right i 𝟘 n) (J site i x m)
                (O site i x m::bs) (O right i 𝟘 n::ds)
            refine ⟨e.trans h,us,a,b,l++[O site i x m],r++[O right i 𝟘 n],?_⟩
            simp only [List.append_assoc,List.cons_append,List.nil_append,List.length_append,
                List.length_cons,List.length_nil,g,j,f,and_self]
        cases xs with
        | nil =>
            dsimp only
            rw [pad]
            exact one 𝟘 []
        | cons x ys => exact one x ys

def cold (xs : List R) := joint p xs 𝟘 𝟘 [] []
theorem translate (t : Nat) (xs : List R) :
    run p (t+1) (cold p (𝟘::xs)) = run p t (cold p xs) := by
    rw [run,cold,law,cold]
    simp only [ffDRPNext,ffDRPEmit,zero_mul,add_zero,joint,localState,ffDRPBank,
        omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero]

theorem firstTwo (xs : List R) :
    let w := step p (step p (cold p (𝟙::xs)))
    ∃ ys m n a, w = joint p ys m n [a,coeff] [(-omegaRealTwo)*coupling,𝟘] ∧
        coeff ≠ 𝟘 ∧ (-omegaRealTwo)*coupling ≠ 𝟘 := by
    have e : coeff ≠ 𝟘 := by
        intro h
        have k := Relative.pos.1
        rw [h,neg_zero] at k
        exact TreeR.lt_irrefl _ k
    have f : (-omegaRealTwo)*coupling ≠ 𝟘 := by
        intro h
        have k := TreeR.mul_pos Relative.twoPos Relative.pos.2
        rw [neg_mul] at h
        have j := congrArg (fun z : R => -z) h
        rw [neg_neg,neg_zero] at j
        rw [j] at k
        exact TreeR.lt_irrefl _ k
    have g (y : R) (ys : List R) :
        ∃ us m n a, step p (joint p (y::ys) (J right i 𝟘 𝟘) (J site i 𝟙 𝟘)
            [O site i 𝟙 𝟘] [O right i 𝟘 𝟘]) =
            joint p us m n [a,coeff] [(-omegaRealTwo)*coupling,𝟘] ∧
            coeff ≠ 𝟘 ∧ (-omegaRealTwo)*coupling ≠ 𝟘 := by
        rw [law]
        simp only [ffDRPEmit,ffDRPNext,zero_mul,one_mul,zero_add,add_zero]
        exact ⟨ys,_,_,_,rfl,e,f⟩
    dsimp only [cold]
    rw [law]
    cases xs with
    | nil =>
        rw [pad]
        exact g 𝟘 []
    | cons y ys => exact g y ys

open LocalStar.PolyId
local notation "u" => PE.var o
local notation "v" => PE.var (s o)
local notation "r" => PE.var (s (s o))
local notation "j" => PE.var (s (s (s o)))
local notation "k" => PE.var (s (s (s (s o))))
local notation "lq" => PE.var (s (s (s (s (s o)))))

def score (m n : R) (bs ds : List R) :=
    (𝟙+coeff*coeff)*(ffDRPSquareSum bs + -ffDRPSquareSum ds) +
        coupling*coupling*(m*m + -(n*n))

theorem invariant (m n : R) (bs ds : List R) :
    score (J right i 𝟘 n) (J site i 𝟘 m) (O site i 𝟘 m::bs) (O right i 𝟘 n::ds) =
        score m n bs ds := by
    have q : polyCheck
        ((PE.one+r*r)*(((u*j)*(u*j)+k) + -((v*j)*(v*j)+lq)) +
            j*j*((v*r)*(v*r) + -((u*r)*(u*r))))
        ((PE.one+r*r)*(k + -lq) + j*j*(u*u + -(v*v))) = true := by decide +kernel
    simp only [score,ffDRPSquareSum,ffDRPNext,ffDRPEmit,zero_mul,zero_add]
    exact polyCheck_sound (ρ := lookup [m,n,coeff,coupling,ffDRPSquareSum bs,ffDRPSquareSum ds]) q

theorem pure (xs : List R) : cold p xs = Wave.train p xs := by
    simp only [cold,joint,localState,ffDRPBank,omegaHaarCompletion_scale_zero,
        omegaHaarCompletion_zero_add]

theorem recordEnergy (xs : List R) (m n : R) (bs ds : List R) :
    let w := joint p xs m n bs ds
    E p (P p vis w) = ffDRPSquareSum bs ∧ E p (P p portR w) = ffDRPSquareSum ds := by
    have h := archives p xs m n bs ds
    dsimp only
    rw [h.1,h.2,ff_drp_bank_energy,ff_drp_bank_energy]
    exact ⟨rfl,rfl⟩

theorem permanent (t : Nat) (xs : List R) :
    let w := run p (t+2) (cold p (𝟙::xs))
    ∃ l rr : List R, ∃ a : R,
      P p vis w = C p site o (l++[a,coeff]) ∧
      P p portR w = C p right o (rr++[(-omegaRealTwo)*coupling,𝟘]) ∧
      coeff ≠ 𝟘 ∧ (-omegaRealTwo)*coupling ≠ 𝟘 := by
    obtain ⟨ys,m,n,a,h,e,f⟩ := firstTwo p xs
    dsimp only
    rw [run,run,h]
    obtain ⟨_,us,b,c,l,rr,hk,_,_⟩ := history p t ys m n [a,coeff] [(-omegaRealTwo)*coupling,𝟘]
    rw [hk]
    exact ⟨l,rr,a,(archives p _ _ _ _ _).1,(archives p _ _ _ _ _).2,e,f⟩

theorem occupied (t : Nat) (xs : List R) :
    let w := run p t (cold p xs)
    P p lab w = w ∧ E p w = ffDRPTrainInputEnergy xs := by
    obtain ⟨h,us,m,n,l,rr,hk,_,_⟩ := history p t xs 𝟘 𝟘 [] []
    change E p (run p t (cold p xs)) = E p (cold p xs) at h
    rw [pure p xs,Wave.train,ff_drp_train_input_energy_exact] at h
    constructor
    · dsimp only [cold]
      rw [hk]
      exact (cuts p _ _ _ _ _).2.2.2
    · rw [pure,Wave.train]
      exact h

end CNNA.Twin
