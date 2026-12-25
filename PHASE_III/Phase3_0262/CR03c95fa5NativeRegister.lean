import Phase3_0262.CR03c95fa5OperationalRegister

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent (Ports)
open CNNA.PairedRadiation CNNA.OrbitShift CNNA.MemoryLaw CNNA.SourcePreparation

open CNNA.OperationalRegister CNNA.MemoryGeometry
namespace CNNA.NativeRegister

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "K" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "R" => r173RotationNorm
local notation "I" => UnaryPath.iterate
set_option maxHeartbeats 240000
set_option maxRecDepth 8192
variable (p : N) (c : Ports) (b : TreeN) (t : K) (weak : Bool)
local notation "r" => (cl104A b * cl104A b)
local notation "F" => MemoryLaw.drive p c b t weak
local notation "G" => MemoryLaw.inverse p c b t weak
local notation "L" => BlindPrefix.sample p c b t weak
local notation "M" => MemoryGeometry.ray p c b t
local notation "J" => MovingFrame.member p c b t weak o
local notation "O" => atOut p c
local notation "W" => write p c
local notation "Z" => ((𝟘,𝟘) : C)

local notation "g" => c.g.first
local notation "h" => c.g.second
local notation "U" => cl104U p g c.k
local notation "D" => omegaHaarCompletion_difference
local notation "Y" => OperationalRegister.run p c b t weak

def basis (j : TreeN) := PaperFO6Concurrent.mode p g c.k (s (s j))
local notation "e" => basis p c

theorem basis_unit (i : TreeN) : B p (e i) (e i) = 𝟙 :=
    (ff_buffer_arm_gram p c.g.first.node c.g.first.arity c.k).1 (s (s i))

theorem basis_cross (i j : TreeN) (hne : i ≠ j) : B p (e i) (e j) = 𝟘 :=
    (ff_buffer_arm_gram p c.g.first.node c.g.first.arity c.k).2 (s (s i)) (s (s j))
        (fun hh => hne (TreeN.succ_injective (TreeN.succ_injective hh)))

theorem bank (j : TreeN) : B p U (e j) = 𝟘 :=
    (ff_buffer_arm_gram p c.g.first.node c.g.first.arity c.k).2 o _ (Ne.symm (TreeN.succ_ne_zero (s j)))

theorem spare_mode (j : TreeN) : B p (spare p c) (e j) = 𝟘 :=
    (ff_buffer_arm_gram p c.g.first.node c.g.first.arity c.k).2 (s o) (s (s j))
        (fun hh => TreeN.succ_ne_zero j (TreeN.succ_injective hh.symm))

theorem first_port (i j : TreeN) : B p (ffLateralOut p g i) (e j) = 𝟘 :=
    ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.g.first.out c.k (Ne.symm (cl104_k_ne_out g c.k c.ko)) i (s (s j))

theorem second_port (i j : TreeN) : B p (ffLateralOut p h i) (e j) = 𝟘 :=
    ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.g.second.out c.k (Ne.symm (cl104_k_ne_out h c.k c.lo)) i (s (s j))

private theorem fixed_single (u : FFLateralSite) (k : Child (r248Arity u.arity))
    (ho : k.idx ≠ u.out.idx) (hi : k.idx ≠ u.inlet.idx) (n : TreeN) :
    ewBridgeOutletStep p u k b (PaperFO6Concurrent.mode p u k (s n)) =
        PaperFO6Concurrent.mode p u k (s n) := by
    let m := PaperFO6Concurrent.mode p u k (s n)
    have hu : B p (cl104U p u k) m = 𝟘 :=
        (ff_buffer_arm_gram p u.node u.arity k).2 o (s n) (Ne.symm (TreeN.succ_ne_zero n))
    have hv : B p (ffLateralOut p u o) m = 𝟘 :=
        ff_buffer_arms_orthogonal p u.node u.arity u.out k (Ne.symm (cl104_k_ne_out u k ho)) o (s n)
    have hl := ff_lateral_other_cut_fixed p u false k ho hi m
    have hw : omegaHaarCompletion_reminimize p (ffBufferRead u.node u.arity k) m = m :=
        ff_buffer_read_same p u.node u.arity k (s n)
    rw [hw] at hl
    rw [ewBridgeOutletStep,cl104_rot_spectator p u k b m hu hv]
    exact hl

theorem fixed (j : TreeN) : F (e j) = e j := by
    have h₁ : ewBridgeOutletStep p g c.k b (e j) = e j := fixed_single p b g c.k c.ko c.ki (s j)
    have h₂ : ewBridgeOutletStep p h c.k b (e j) = e j := fixed_single p b h c.k c.lo c.li (s j)
    have hl : leak p c b (e j) = e j := by
        apply ff_outlet_rank_pass
        simp only [normLeak,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
            spare_mode,first_port,second_port,mul_zero,add_zero]
    rw [drive,correct,PaperFO6Concurrent.run,h₁,h₂,hl]
    cases weak
    · rfl
    · refine ff_outlet_rank_pass p t (normFlip p c b) (e j) ?_
      simp only [normFlip,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
        bank,spare_mode,mul_zero,add_zero]

def saved (x : V p) : C := (B p (e o) x,B p (e (s o)) x)
def store (u : C) : V p := A p (S p u.1 (e o)) (S p u.2 (e (s o)))
local notation "H" => saved p c
local notation "P" => store p c

theorem stable (ht : (𝟙+r)*t=𝟙) (x : V p) : H (F x) = H x := by
    have h₁ (j : TreeN) : B p (e j) (F x) = B p (e j) x := by
        have hn := MemoryLaw.pair p c b t ht weak (e j) x
        rw [fixed] at hn
        exact hn
    exact Prod.ext (h₁ _) (h₁ _)

theorem read_store (u : C) : H (P u) = u := by
    simp only [saved,store,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        basis_unit,basis_cross p c o (s o) (Ne.symm (TreeN.succ_ne_zero o)),
        basis_cross p c (s o) o (TreeN.succ_ne_zero o),mul_zero,mul_one,zero_add,add_zero]

theorem clear_of_member (x : V p) (hx : J x) : H x = Z := by
    obtain ⟨a,d,he⟩ := hx
    have hh (j : TreeN) : B p (e j) x = 𝟘 := by
        rw [omegaHaarCompletion_pair_comm,he]
        change B p (r169Frame p U (spare p c) a d) (e j) = _
        rw [r169Frame,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
            omegaHaarCompletion_pair_scale_left,bank,spare_mode,mul_zero,mul_zero,add_zero]
    exact Prod.ext (hh _) (hh _)

def pack (z : V p × C) := A p z.1 (P z.2)
def unpack (x : V p) := (D p x (P (H x)),H x)
def swap (x : V p) := pack p c (exchange p c (unpack p c x))

local notation "E" => pack p c
local notation "Q" => unpack p c
local notation "X" => exchange p c

theorem pack_unpack (x : V p) : E (Q x) = x := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    simp only [pack,unpack,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_difference_right,add_assoc,neg_add_cancel,add_zero]

theorem blank_unpack (x : V p) : H (Q x).1 = Z := by
    have hu := read_store p c (H x)
    have h₁ := congrArg Prod.fst hu
    have h₂ := congrArg Prod.snd hu
    simp only [saved] at h₁ h₂
    simp only [unpack,saved,omegaHaarCompletion_pair_difference_right,h₁,h₂,add_neg_cancel]

theorem saved_pack (z : V p × C) (hz : H z.1 = Z) : H (E z) = z.2 := by
    have h₁ := congrArg Prod.fst hz
    have h₂ := congrArg Prod.snd hz
    simp only [saved] at h₁ h₂
    unfold pack
    change saved p c (A p z.1 (P z.2)) = _
    simp only [saved,omegaHaarCompletion_pair_add_right,h₁,h₂,zero_add]
    exact read_store p c z.2

theorem unpack_pack (z : V p × C) (hz : H z.1 = Z) : Q (E z) = z := by
    refine Prod.ext ?_ (saved_pack p c z hz)
    change D p (E z) (P (H (E z))) = z.1
    rw [saved_pack p c z hz]
    apply omegaHaarCompletion_pair_ext p
    intro y
    rw [pack,omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
        add_assoc,add_neg_cancel,add_zero]

theorem blank_exchange (z : V p × C) (hz : H z.1 = Z) : H (X z).1 = Z := by
    have hh (i : TreeN) (u : C) : B p (e i) (W o u) = 𝟘 := by
        rw [omegaHaarCompletion_pair_comm,read_pair,atOut]
        dsimp only
        rw [first_port,second_port,mul_zero,mul_zero,add_zero]
    simp only [exchange,OperationalRegister.replace,saved,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_right,hh,mul_zero,add_zero]
    exact hz

theorem involution (x : V p) : swap p c (swap p c x) = x := by
    rw [swap,swap,unpack_pack p c _ (blank_exchange p c _ (blank_unpack p c x)),
        exchange_twice,pack_unpack]

theorem pack_energy (z : V p × C) (hz : H z.1 = Z) :
    B p (E z) (E z) = OperationalRegister.gram p z z := by
    have hd (u : C) (x : V p) : B p (P u) x = u.1*(H x).1+u.2*(H x).2 := by
        rw [store,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
            omegaHaarCompletion_pair_scale_left]
        rfl
    have ho : B p z.1 (P z.2) = 𝟘 := by
        rw [omegaHaarCompletion_pair_comm,hd,hz]
        dsimp only
        rw [mul_zero,mul_zero,add_zero]
    rw [pack,PhasePackets.orthogonal_add p _ _ ho,hd,read_store]
    rfl

theorem conserved (x : V p) : B p (swap p c x) (swap p c x) = B p x x := by
    rw [swap,pack_energy p c _ (blank_exchange p c _ (blank_unpack p c x)),
        exchange_pair,← pack_energy p c _ (blank_unpack p c x),pack_unpack]

theorem no_output (z : V p × C) (i : TreeN) : O (E z) i = O z.1 i := by
    simp only [pack,store,atOut,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_right,first_port,second_port,mul_zero,add_zero]

theorem pack_zero (x : V p) : E (x,Z) = x := by
    simp only [pack,store,omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero]

theorem free_pack (z : V p × C) : F (E z) = E (free p c b t weak z) := by
    simp only [pack,store,free,linear_add,linear_scale,fixed]

def recorded (x : V p) (k : TreeN) := I F k (swap p c (F x))
local notation "T" => recorded p c b t weak

theorem advance (x : V p) (k : TreeN) : T x (s k) = F (T x k) := rfl

theorem energy (ht : (𝟙+r)*t=𝟙) (x : V p) (k : TreeN) : B p (T x k) (T x k) = B p x x := by
    rw [recorded,cl104_iterate_pair p F (MemoryLaw.pair p c b t ht weak),
        conserved,MemoryLaw.pair p c b t ht]

theorem realization (ht : (𝟙+r)*t=𝟙) (x : V p) (hx : H x = Z) (k : TreeN) :
    T x k = E (Y x Z k) ∧ H (Y x Z k).1 = Z := by
    have hu : H (F x) = Z := (stable p c b t weak ht x).trans hx
    induction k with
    | nil =>
        have hd : Q (F x) = (F x,Z) :=
            (congrArg (unpack p c) (pack_zero p c (F x))).symm.trans (unpack_pack p c (F x,Z) hu)
        change swap p c (F x) = E (X (F x,Z)) ∧ H (X (F x,Z)).1 = Z
        rw [swap,hd]
        exact ⟨rfl,blank_exchange p c _ hu⟩
    | cons l k ih =>
        cases l
        have hn : Y x Z (s k) = free p c b t weak (Y x Z k) := by
            rw [run_eq,run_eq]
            rfl
        change T x (s k) = E (Y x Z (s k)) ∧ H (Y x Z (s k)).1 = Z
        rw [advance,ih.1,free_pack,hn]
        exact ⟨rfl,(stable p c b t weak ht _).trans ih.2⟩

theorem memory (ht : (𝟙+r)*t=𝟙) (x : V p) (hx : H x = Z) (k : TreeN) :
    H (T x k) = L x (s o) o := by
    obtain ⟨he,hz⟩ := realization p c b t weak ht x hx k
    rw [he,saved_pack p c _ hz,retained]

theorem unaltered (ht : (𝟙+r)*t=𝟙) (x : V p) (hx : H x = Z) (k i : TreeN) :
    O (T x k) i = if k = i then Z else L x (s k) i := by
    rw [(realization p c b t weak ht x hx k).1,no_output,output p c b t weak ht]

theorem same_bank (ht : (𝟙+r)*t=𝟙) (x : V p) (hx : H x = Z) (k : TreeN) :
    BankPath.readBank p c (T x k) = BankPath.readBank p c (I F (s k) x) := by
    rw [(realization p c b t weak ht x hx k).1,← bank_unchanged p c b t weak x Z k]
    simp only [pack,store,BankPath.readBank,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_right,bank,spare_mode,mul_zero,add_zero]

theorem admitted (ht : (𝟙+r)*t=𝟙) (x : V p) (hx : J x) (d : Bool) (k : TreeN) :
    H (T x k) = WeightedPair.shape b d ↔ x = M d := by
    rw [memory p c b t weak ht x (clear_of_member p c b t weak x hx),
        ← BankPath.fresh p c b t ht weak d]
    exact recognized_iff p c b t weak d x hx

theorem ray_blank (d : Bool) : H (M d) = Z := by
    have hh (j : TreeN) : B p (e j) (M d) = 𝟘 := by
        rw [omegaHaarCompletion_pair_comm]
        cases d <;> simp only [ray,ite_true,Bool.false_eq_true,ite_false,
            omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
            bank,spare_mode,mul_zero,add_zero]
    exact Prod.ext (hh _) (hh _)

theorem usable_read (ht : (𝟙+r)*t=𝟙) (d : Bool) (k : TreeN) :
    H (T (M d) k) = WeightedPair.shape b d ∧
    O (T (M d) (s k)) o = L (M d) (s (s k)) o ∧ O (T (M d) (s k)) o ≠ Z := by
    have hb := ray_blank p c b t d
    rw [memory p c b t weak ht _ hb,(realization p c b t weak ht _ hb (s k)).1,no_output]
    exact ⟨BankPath.fresh p c b t ht weak d,usable p c b t weak ht d k⟩

theorem split_energy (ht : (𝟙+r)*t=𝟙) (d : Bool) (k : TreeN) :
    let y := T (M d) k
    B p (Q y).1 (Q y).1 = r*r ∧ 𝟘 < r*r ∧ r*r + R (H y) = B p y y := by
    dsimp only
    rw [energy p c b t weak ht,ray_unit p c b t ht]
    obtain ⟨he,hz⟩ := realization p c b t weak ht (M d) (ray_blank p c b t d) k
    rw [he,unpack_pack p c _ hz,saved_pack p c _ hz]
    exact ray_budget p c b t weak ht d k

end CNNA.NativeRegister
