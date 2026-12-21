import Phase3_0254.CR53d36368MovingFrame

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent CNNA.PairedRadiation CNNA.EmissionBalance
open CNNA.FeedbackLaw CNNA.MemoryGeometry CNNA.WeightedPair CNNA.MemoryLaw

open CNNA.MovingFrame
namespace CNNA.MovingLinks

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
local notation "P" => r173RotationMul
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
variable (p : N) (c : Ports) (b : TreeN) (t : K)
local notation "g" => c.g.first
local notation "h" => c.g.second
local notation "U" => cl104U p g c.k
local notation "W" => spare p c
local notation "a" => cl104A b
local notation "q" => cl104Beta b
local notation "r" => (a*a)
local notation "κ" => (t*(a+a))
local notation "σ" => (t*(q*q))
local notation "J" => MemoryGeometry.flip p c b t
variable (weak : Bool)
local notation "F" => drive p c b t weak
local notation "D" => cnnaMemory_iter p F


local notation "E" => embed p c b t weak

theorem iter_add (n : TreeN) (z w : V p) : D n (A p z w) = A p (D n z) (D n w) := by
    induction n with
    | nil => rfl
    | cons e n ih => rw [cnnaMemory_iter,ih,linear_add]; rfl

theorem iter_scale (n : TreeN) (l : K) (z : V p) : D n (S p l z) = S p l (D n z) := by
    induction n with
    | nil => rfl
    | cons e n ih => rw [cnnaMemory_iter,ih,linear_scale]; rfl

def Good (z : V p) : Prop := ∀ n x, B p (E o x) (D n z) =
    B p U z * B p (E o x) (D n U) + B p W z * B p (E o x) (D n W)

local notation "G" => Good p c b t weak

theorem good_add {z w : V p} (hz : G z) (hw : G w) : G (A p z w) := by
    intro n x
    rw [iter_add,omegaHaarCompletion_pair_add_right,hz,hw,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
        right_distrib,right_distrib,add_add_add_comm]

theorem good_scale (l : K) {z : V p} (hz : G z) : G (S p l z) := by
    intro n x
    rw [iter_scale,omegaHaarCompletion_pair_scale_right,hz,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
        left_distrib,mul_assoc,mul_assoc]

theorem good_U : G U := by
    intro n x
    rw [cl104_gUU,spare_bank,one_mul,zero_mul,add_zero]

theorem good_W : G W := by
    intro n x
    rw [spare_unit,bank_spare,one_mul,zero_mul,zero_add]

theorem good_select {z : V p} (hz : G z) : G (select p c b t weak z) := by
    have hh : G (normFlip p c b) :=
        good_add p c b t weak (good_scale p c b t weak _ (good_U p c b t weak))
            (good_scale p c b t weak _ (good_W p c b t weak))
    have hn (w : V p) : omegaHaarCompletion_neg p w = S p (-𝟙) w := by
        apply omegaHaarCompletion_pair_ext p
        intro y
        rw [omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_scale_right,neg_mul,one_mul]
    cases weak
    · exact hz
    · change Good p c b t true (J z)
      rw [MemoryGeometry.flip,ffOutletRankReflection,omegaHaarCompletion_difference,hn]
      exact good_add p c b t true hz (good_scale p c b t true _ (good_scale p c b t true _ hh))

theorem good_write (v : C) : G (write p c o v) := by
    have hf (n : TreeN) : D n (write p c o v) = write p c n v := by
        induction n with
        | nil => rfl
        | cons e n ih => cases e; rw [cnnaMemory_iter,ih,fly]; rfl
    intro n x
    rw [hf,(bank_write p c o v).1,(bank_write p c o v).2,zero_mul,zero_mul,zero_add]
    change B p (r169Frame p U W x.1 x.2) (write p c n v) = _
    rw [r169Frame_pair_left,(bank_write p c n v).1,(bank_write p c n v).2,mul_zero,mul_zero,zero_add]

theorem good_step (v : C) : G (E (s o) v) := by
    have hu : G (F U) := by
        rw [drive,correct,leak_bank,bank_split]
        exact good_select p c b t weak (good_add p c b t weak
            (good_scale p c b t weak _ (good_U p c b t weak)) (good_write p c b t weak _))
    have hw : G (F W) := by
        rw [drive,correct,leak_spare]
        exact good_select p c b t weak (good_add p c b t weak
            (good_scale p c b t weak _ (good_W p c b t weak)) (good_write p c b t weak _))
    exact good_add p c b t weak (good_scale p c b t weak v.1 hu) (good_scale p c b t weak v.2 hw)

def projected (v : C) := P (r,𝟘) (compression b t weak v)
local notation "T" => projected b t weak

theorem recurrence (ht : (𝟙+r)*t=𝟙) (n : TreeN) (x y : C) :
    B p (E o x) (E (s n) y) = B p (E o x) (E n (T y)) := by
    have hh := good_step p c b t weak y n x
    rw [advance,TreeN.add_succ,TreeN.add_zero] at hh
    rw [hh,projected,← compressed p c b t weak ht]
    exact (r169Frame_pair_right p _ _ _ _ _).symm

theorem intertwines_step (u v : C) : T (P u v) = P (twist weak u) (T v) := by
    unfold projected
    rw [intertwines,← r173Rotation_mul_assoc,r173Rotation_mul_comm (r,𝟘),r173Rotation_mul_assoc]

variable (f : TreeN → C)
def Coherent : Prop :=
    ∀ i j x y, B p (E i (P (f i) x)) (E j (P (f j) y)) = B p (E i x) (E j y)

theorem coherent_iff (ht : (𝟙+r)*t=𝟙) (hu : ∀ i, r173RotationUnit (f i)) :
    Coherent p c b t weak f ↔ ∀ i, f i = twist weak (f (s i)) := by
    constructor
    · intro hc i
      exact (link_iff p c b t weak ht i _ _ (hu i)).mp (hc i (s i))
    intro hl
    have go (i n : TreeN) (x y : C) :
        B p (E o (P (f i) x)) (E n (P (f (i+n)) y)) = B p (E o x) (E n y) := by
        induction n generalizing y with
        | nil =>
            have eq (z w : C) : B p (E o z) (E o w) = dot z w := by
                change B p (r169Frame p U W z.1 z.2) (r169Frame p U W w.1 w.2) = _
                simp only [r169Frame_pair_left,r169Frame_pair_right,cl104_gUU,spare_bank,bank_spare,
                    spare_unit,mul_zero,mul_one,add_zero,zero_add,dot]
                rw [mul_comm w.1,mul_comm w.2]
            change B p (E o (P (f i) x)) (E o (P (f (i+o)) y)) = B p (E o x) (E o y)
            rw [TreeN.add_zero,eq,eq,invariance _ _ _ (hu i)]
        | cons e n ih =>
            cases e
            change B p (E o (P (f i) x)) (E (s n) (P (f (i+s n)) y)) = B p (E o x) (E (s n) y)
            rw [recurrence p c b t weak ht,recurrence p c b t weak ht,intertwines_step,
                TreeN.add_succ,← hl (i+n),ih]
    have aux (i j : TreeN) (hij : TreeN.PathLE i j) (x y : C) :
        B p (E i (P (f i) x)) (E j (P (f j) y)) = B p (E i x) (E j y) := by
        obtain ⟨n,rfl⟩ := (TreeN.le_iff_exists_add i j).1 hij
        have eq (z w : C) : B p (E i z) (E (i+n) w) = B p (E o z) (E n w) := by
            have hh := iter_pair p c b t weak ht i (E o z) (E n w)
            rw [advance,advance,TreeN.add_zero] at hh
            exact hh
        rw [eq,eq,go]
    intro i j x y
    rcases TreeN.le_total i j with hij|hji
    · exact aux i j hij x y
    · rw [omegaHaarCompletion_pair_comm,aux j i hji,omegaHaarCompletion_pair_comm]

end CNNA.MovingLinks
