import Phase3_0253.CR5901637bMemoryLaw

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent CNNA.PairedRadiation CNNA.EmissionBalance
open CNNA.FeedbackLaw CNNA.MemoryGeometry CNNA.WeightedPair

namespace CNNA.MemoryLaw

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "K" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
variable (p : N) (c : Ports) (b : TreeN) (t : K)
local notation "g" => c.g.first
local notation "h" => c.g.second
local notation "X" => ffLateralOut p g (s o)
local notation "Y" => ffLateralOut p h (s o)
local notation "U" => cl104U p g c.k
local notation "W" => spare p c
local notation "T" => run p c b
local notation "a" => cl104A b
local notation "q" => cl104Beta b
local notation "r" => (a*a)
local notation "D" => cl104Pow r
local notation "M" => ray p c b t
local notation "L" => leak p c b
local notation "J" => MemoryGeometry.flip p c b t

local notation "F" => drive p c b t
local notation "Seq" => TreeN → Bool

def train (d : Seq) : TreeN → TreeN → V p
    | [], _ => Z p
    | _ :: m, j => A p (S p (D m) (write p c j (shape b (d m)))) (train d m (s j))

def evolve (weak first : Bool) : TreeN → V p
    | [] => M first
    | _ :: n => F weak (evolve weak first n)

theorem write_swap (j : TreeN) (v : K × K) :
    write p c j v = write p (swap c) j (v.2,v.1) :=
    omegaHaarCompletion_add_comm p _ _

theorem ordered_write (d : Bool) (j : TreeN) (v : K × K) :
    applyOrder p c b d (write p c j v) = write p c (s j) v := by
    cases d
    · exact step_write p c b j v
    · rw [write_swap p c j,write_swap p c (s j)]
      exact step_write p (swap c) b j _

theorem ordered_add (d : Bool) (v w : V p) :
    applyOrder p c b d (A p v w) = A p (applyOrder p c b d v) (applyOrder p c b d w) := by
    have hh (e : Ports) : run p e b (A p v w) = A p (run p e b v) (run p e b w) := by
        unfold run
        rw [cl104_step_add p e.g.first e.k,cl104_step_add p e.g.second e.k]
    cases d
    · exact hh c
    · exact hh (swap c)

theorem ordered_scale (d : Bool) (u : K) (w : V p) :
    applyOrder p c b d (S p u w) = S p u (applyOrder p c b d w) := by
    have hh (e : Ports) : run p e b (S p u w) = S p u (run p e b w) := by
        unfold run
        rw [cl104_step_scale p e.g.first e.k,cl104_step_scale p e.g.second e.k]
    cases d
    · exact hh c
    · exact hh (swap c)

theorem ordered_bank (d : Bool) :
    applyOrder p c b d U = A p (S p r U) (write p c o (shape b d)) := by
    cases d
    · exact bank_split p c b
    · rw [write_swap]
      exact bank_split p (swap c) b

theorem travel (f : V p → V p)
    (ha : ∀ x y, f (A p x y) = A p (f x) (f y))
    (hs : ∀ u x, f (S p u x) = S p u (f x))
    (hw : ∀ j v, f (write p c j v) = write p c (s j) v)
    (d : Seq) (n j : TreeN) : f (train p c b d n j) = train p c b d n (s j) := by
    induction n generalizing j with
    | nil =>
        have hh := hs 𝟘 U
        rw [omegaHaarCompletion_scale_zero,omegaHaarCompletion_scale_zero] at hh
        exact hh
    | cons e n ih =>
        rw [train,ha,hs,hw,ih,train]

theorem reference (d : Seq) (n : TreeN) :
    orbit p c b d U n = A p (S p (D n) U) (train p c b d n o) := by
    induction n with
    | nil =>
        change U = A p (S p 𝟙 U) (Z p)
        rw [omegaHaarCompletion_scale_one,omegaHaarCompletion_add_zero]
    | cons e n ih =>
        cases e
        have he := travel p c b _ (ordered_add p c b (d n)) (ordered_scale p c b (d n))
            (ordered_write p c b (d n)) d n o
        rw [orbit,ih,ordered_add,ordered_scale,he,ordered_bank,omegaHaarCompletion_scale_add,
            omegaHaarCompletion_scale_mul,mul_comm (D n),omegaHaarCompletion_add_assoc]
        rfl

theorem unrolled (ht : (𝟙+r)*t=𝟙) (weak first : Bool) (n : TreeN) :
    evolve p c b t weak first n =
        A p (S p (D n) (M (orders weak first n))) (train p c b (orders weak first) n o) := by
    induction n with
    | nil =>
        change M first = A p (S p 𝟙 (M first)) (Z p)
        rw [omegaHaarCompletion_scale_one,omegaHaarCompletion_add_zero]
    | cons e n ih =>
        cases e
        have he := travel p c b _ (linear_add p c b t weak) (linear_scale p c b t weak)
            (fly p c b t weak) (orders weak first) n o
        rw [evolve,ih,linear_add,linear_scale,he,on_ray p c b t ht,omegaHaarCompletion_scale_add,
            omegaHaarCompletion_scale_mul,mul_comm (D n),omegaHaarCompletion_add_assoc]
        rfl

theorem disjoint (d : Seq) (n j : TreeN) :
    B p U (train p c b d n j) = 𝟘 ∧ B p W (train p c b d n j) = 𝟘 := by
    induction n generalizing j with
    | nil =>
        exact ⟨omegaHaarCompletion_pair_zero_right p _,omegaHaarCompletion_pair_zero_right p _⟩
    | cons e n ih =>
        simp only [train,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
            (bank_write p c j (shape b (d n))).1,(bank_write p c j (shape b (d n))).2,
            (ih (s j)).1,(ih (s j)).2,mul_zero,add_zero,and_self]

theorem drop_ray (d : Bool) (u : K) (v : V p) (j : TreeN) :
    atOut p c (A p (S p u (M d)) v) j = atOut p c v j := by
    have hz := ray_blank p c b t d j
    simp only [atOut,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        show B p (ffLateralOut p g (s j)) (M d) = 𝟘 from congrArg Prod.fst hz,
        show B p (ffLateralOut p h (s j)) (M d) = 𝟘 from congrArg Prod.snd hz,mul_zero,zero_add]

theorem observed (ht : (𝟙+r)*t=𝟙) (weak first : Bool) (n j : TreeN) :
    atOut p c (evolve p c b t weak first n) j =
    atOut p c (orbit p c b (orders weak first) U n) j := by
    rw [unrolled p c b t ht,reference,drop_ray]
    exact (drop_ray p c b t false _ _ j).symm

theorem stationary (ht : (𝟙+r)*t=𝟙) (weak first : Bool) (i j : TreeN) :
    let z := evolve p c b t weak first
    B p (z (s i)) (z (s j)) = B p (z i) (z j) :=
    pair p c b t ht weak _ _

theorem unit (ht : (𝟙+r)*t=𝟙) (weak first : Bool) (n : TreeN) :
    let z := evolve p c b t weak first n
    B p z z = 𝟙 := by
    induction n with
    | nil => exact ray_unit p c b t ht first
    | cons e n ih =>
        cases e
        exact (stationary p c b t ht weak first n n).trans ih

end CNNA.MemoryLaw
