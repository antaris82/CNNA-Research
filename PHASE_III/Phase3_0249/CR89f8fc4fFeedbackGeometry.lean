import Phase3_0249.CR89f8fc4fFeedback

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.FeedbackGeometry
open Energy ContrastBank Feedback MemoryTrain

local notation "o" => TreeN.zero
local notation "R" => TreeR QStar
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "E" => omegaHaarCompletion_energy
local notation "B" => omegaHaarCompletion_pair
local notation "F" => ffDRPRecordCoordinates
local notation "W" => ffDRPProtectedRound
local notation "two" => ((𝟙 : R)+𝟙)

def mark (b : Bool) : Row := (pulse b,(𝟘,𝟘))
def bypass (b : Bool) : Row := ((𝟘,𝟘),pulse b)

theorem load_one (b : Bool) : loadValue [mark b] = 𝟙 := by
    cases b <;> simp only [loadValue,mark,pulse,List.map_cons,List.map_nil,weight,power,
        one_mul,mul_zero,zero_add,add_zero]

variable (p : N) (g : FFLateralSite) (f : TreeN)

def virgin (b : Bool) : H p := state p g f [pulse b] []
def primed (b : Bool) : H p := state p g f [pulse b] [mark (!b)]
def written (b : Bool) : H p := state p g f [] [mark b]
def deflected (b : Bool) : H p := state p g f [] [bypass b,mark (!b)]

theorem paths (h : g.arity = o) (hf : TreeN.PathLE g.arity f) (b : Bool) :
    Step p g f (virgin p g f b) (written p g f b) ∧
    Step p g f (primed p g f b) (deflected p g f b) := by
    have e : ChargeTurn.Law (loadValue [mark (!b)]) 𝟘 𝟙 := by
        rw [load_one]
        exact ChargeTurn.full
    have l := route_step p g f h hf (pulse b) [] [] ChargeTurn.idle
    have r := route_step p g f h hf (pulse b) [] [mark (!b)] e
    rw [route_zero] at l
    rw [route_full] at r
    exact ⟨l,r⟩

theorem written_packet (b : Bool) :
    written p g f b = ffDRPRegisterPacket p g b (PacketAge.slot o) := by
    cases b <;> simp only [written,state,AutonomousWrites.start_empty,omegaHaarCompletion_zero_add,
        train,row,mark,pulse,ffDRPStored,omegaHaarCompletion_scale_zero,omegaHaarCompletion_scale_one,
        omegaHaarCompletion_add_zero]

theorem packet_probe (b : Bool) (x : H p) :
    B p (written p g f b) x = two * F p g x b o := by
    have hh : two * ofQ (eps (K := QStar) TreeN.one) = 𝟙 := by
        change (ofQ (𝟙 : QStar) + ofQ (𝟙 : QStar)) * ofQ (eps (K := QStar) TreeN.one) = ofQ (𝟙 : QStar)
        rw [← ofQ_add,← ofQ_mul]
        exact congrArg ofQ (of_decide_eq_true (inst := decEqK _ _) rfl)
    rw [written_packet,coordinate,← mul_assoc,hh,one_mul]

theorem pair_input (h : g.arity = o) (hf : TreeN.PathLE g.arity f) (b : Bool) :
    B p (virgin p g f b) (primed p g f b) = two := by
    rw [← ff_drp_protected_round_isometry p g h f,virgin,primed,
        ordinary p g f h hf,ordinary p g f h hf]
    change B p (written p g f b) (state p g f [] [(pulse b,(𝟘,𝟘)),mark (!b)]) = two
    rw [packet_probe,state_read p g f h]
    cases b <;> exact mul_one _

theorem pair_output (h : g.arity = o) (b : Bool) :
    B p (written p g f b) (deflected p g f b) = 𝟘 := by
    rw [packet_probe,deflected,state_read p g f h]
    cases b <;> exact mul_zero _

theorem two_ne_zero : two ≠ 𝟘 := by
    have he := TreeR.add_le_add_left (𝟙 : R) (TreeR.le_of_lt TreeR.zero_lt_one)
    rw [add_zero] at he
    have ht := TreeR.lt_of_lt_of_le TreeR.zero_lt_one he
    intro e
    rw [e] at ht
    exact TreeR.lt_irrefl _ ht

theorem no_joint_isometry (h : g.arity = o) (hf : TreeN.PathLE g.arity f) (b : Bool)
    (U : H p → H p) (e : Step p g f (virgin p g f b) (U (virgin p g f b)))
    (d : Step p g f (primed p g f b) (U (primed p g f b))) :
    ¬ JointWriter.Preserves p U := by
    intro hu
    obtain ⟨l,r⟩ := paths p g f h hf b
    have z := hu (virgin p g f b) (primed p g f b)
    rw [deterministic p g f _ _ _ e l,deterministic p g f _ _ _ d r,
        pair_output p g f h,pair_input p g f h hf] at z
    exact two_ne_zero z.symm

theorem final_energy (b : Bool) :
    E p (written p g f b) = two ∧ E p (deflected p g f b) = two + two ∧
    E p (state p g f [] [mark b,mark (!b)]) = two + two := by
    unfold written deflected state
    simp only [AutonomousWrites.start_empty,omegaHaarCompletion_zero_add,ContrastBank.energy,total]
    cases b <;> simp only [Bool.not_true,Bool.not_false,charge,channel,pulse,mark,bypass,
      Bool.false_eq_true,ite_true,ite_false,mul_zero,one_mul,zero_add,add_zero,zero_mul]
    all_goals exact ⟨True.intro,True.intro,True.intro⟩

theorem input_energy (h : g.arity = o) (hf : TreeN.PathLE g.arity f) (b : Bool) :
    E p (virgin p g f b) = two ∧ E p (primed p g f b) = two + two := by
    have ep (x : H p) : E p x = E p (W p g f x) := by
        rw [← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self,
            ff_drp_protected_round_isometry p g h]
    rw [ep (virgin p g f b),ep (primed p g f b),virgin,primed,
        ordinary p g f h hf,ordinary p g f h hf]
    have he := final_energy p g f b
    exact ⟨he.1,he.2.2⟩

theorem distance (h : g.arity = o) (hf : TreeN.PathLE g.arity f) (b : Bool) :
    E p (D p (virgin p g f b) (primed p g f b)) = two ∧
    E p (D p (written p g f b) (deflected p g f b)) = two + (two + two) := by
    have dist (x y : H p) : E p (D p x y) =
        (E p x + -B p x y) + -(B p x y + -E p y) := by
        rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_difference_left,
            omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
            omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_comm p y x]
    obtain ⟨u,v⟩ := input_energy p g f h hf b
    obtain ⟨r,z,_⟩ := final_energy p g f b
    rw [dist,dist,u,v,r,z,pair_input p g f h hf,pair_output p g f h,
        add_neg_cancel,zero_add,neg_add,neg_neg,← add_assoc (-two) two two,neg_add_cancel,zero_add,
        neg_zero,add_zero,zero_add,neg_neg]
    exact ⟨rfl,rfl⟩

theorem symmetric_contact (h : g.arity = o) (hf : TreeN.PathLE g.arity f) (a : R)
    (y : H p) (e : Step p g f (state p g f [(a,a)] []) y) :
    F p g y false o = a ∧ F p g y true o = a ∧
    ¬ ∃ b, F p g y b o ≠ 𝟘 ∧ F p g y (!b) o = 𝟘 := by
    have l := route_step p g f h hf (a,a) [] [] ChargeTurn.idle
    rw [route_zero] at l
    rw [deterministic p g f _ _ _ e l]
    have hu := state_read p g f h [] [((a,a),(𝟘,𝟘))]
    refine ⟨hu false o,hu true o,?_⟩
    rintro ⟨b,hb,hc⟩
    rw [hu] at hb hc
    cases b <;> exact hb hc

end LocalStar.Rootless.FeedbackGeometry
