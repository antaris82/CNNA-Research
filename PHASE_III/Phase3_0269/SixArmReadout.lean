import Phase3_0269.SixArmBridge


open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
namespace CNNA.SixArm
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
variable (p : N) (c : Site)
local notation "X" => ffLateralOut p c.g.first
local notation "Y" => ffLateralOut p c.g.second

theorem xy (i j : TreeN) : B p (X i) (Y j) = 𝟘 :=
    ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.g.first.out c.g.secondOut
        (fun e => c.g.outOut (congrArg Child.idx e)) i j

theorem yx (i j : TreeN) : B p (Y i) (X j) = 𝟘 :=
    (omegaHaarCompletion_pair_comm _ _ _).trans (xy p c j i)

def packet (j : TreeN) (d : Bool) : V p :=
    r169Frame p (X (s j)) (Y (s j)) 𝟙 (if d then -𝟙 else 𝟙)

theorem packet_norm (j : TreeN) (d : Bool) :
    B p (packet p c j d) (packet p c j d) = 𝟙+𝟙 := by
    unfold packet
    rw [r169Frame_pair p _ _ 𝟙 𝟙 (cl104_gVV _ _ _) (cl104_gVV _ _ _) (yx p c _ _)]
    cases d <;> simp only [ite_true, Bool.false_eq_true, ite_false, neg_mul_neg, one_mul]

theorem packet_opposite (j : TreeN) :
    B p (packet p c j false) (packet p c j true) = 𝟘 := by
    unfold packet
    rw [r169Frame_pair p _ _ 𝟙 𝟙 (cl104_gVV _ _ _) (cl104_gVV _ _ _) (yx p c _ _)]
    simp only [ite_true, Bool.false_eq_true, ite_false, one_mul, add_neg_cancel]

theorem packet_disjoint {i j : TreeN} (hne : i ≠ j) (d e : Bool) :
    B p (packet p c i d) (packet p c j e) = 𝟘 := by
    have hh : s i ≠ s j := fun r => hne (TreeN.succ_injective r)
    simp only [packet,r169Frame_pair_left,r169Frame_pair_right,
        cl104_gVVne p c.g.first _ _ hh,cl104_gVVne p c.g.second _ _ hh,
        xy,yx,mul_zero,add_zero]

def project (x : V p) (j : TreeN) (d : Bool) : V p :=
    S p (B p (packet p c j d) x * c109Half) (packet p c j d)

theorem matching (x : V p) (j : TreeN) (d : Bool) :
    B p (packet p c j d) (project p c x j d) = B p (packet p c j d) x := by
    rw [project,omegaHaarCompletion_pair_scale_right,packet_norm,
        mul_assoc,left_distrib,mul_one,c109_half_double,mul_one]

theorem orthogonal_residual (x : V p) (j : TreeN) (d : Bool) :
    B p (packet p c j d) (D p x (project p c x j d)) = 𝟘 := by
    rw [omegaHaarCompletion_pair_difference_right,matching,add_neg_cancel]

theorem idempotent (x : V p) (j : TreeN) (d : Bool) :
    project p c (project p c x j d) j d = project p c x j d := by
    rw [project,matching]
    rfl

theorem project_energy (x : V p) (j : TreeN) (d : Bool) :
    E p (project p c x j d) =
        (B p (packet p c j d) x * B p (packet p c j d) x) * c109Half := by
    let u := packet p c j d
    have hp := matching p c x j d
    rw [← omegaHaarCompletion_pair_self]
    change B p (S p (B p u x * c109Half) u) (project p c x j d) = _
    rw [omegaHaarCompletion_pair_scale_left]
    change B p u x * c109Half * B p (packet p c j d) (project p c x j d) = _
    rw [hp,mul_assoc,mul_comm c109Half,← mul_assoc]

theorem scores (x : V p) (j : TreeN) :
    E p (project p c x j false) = JointStep.plus (tape p c x j) ∧
    E p (project p c x j true) = JointStep.minus (tape p c x j) := by
    simp only [project_energy,packet,r169Frame_pair_left,ite_true,Bool.false_eq_true,
        ite_false,one_mul,neg_mul,JointStep.plus,JointStep.minus,tape,and_self]

theorem c109_comparison (x : V p) (j : TreeN) (site : FFLateralSite) (hs : site.arity = o)
    (b f n : TreeN) (k : Child (r248Arity b)) (d : Bool) :
    let v := tape p c x j
    E p (project p c x j d) =
        E (ffFoilFeederAnchor site) (omegaHaarCompletion_reminimize (ffFoilFeederAnchor site)
            (ffDRPRegisterCut site d) (c109State site b f n k v.1 v.2)) := by
    intro v
    obtain ⟨hl,hr⟩ := c109_feeder_register_energies site hs b f n k v.1 v.2
    cases d
    · exact (scores p c x j).1.trans hl.symm
    · exact (scores p c x j).2.trans hr.symm

end CNNA.SixArm
