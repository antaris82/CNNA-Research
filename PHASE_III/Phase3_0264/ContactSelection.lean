import Phase3_0264.TagWindows
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.SixArm CNNA.OmegaCellTreeN CNNA.ContactTreeN
namespace CNNA.ContactSelection
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "N" => OmegaNode TreeN.zero
local notation "B" => omegaHaarCompletion_pair
local notation "U" => r173RotationOne
local notation "addH" => omegaHaarCompletion_add
variable (p : N) (c : Site)

def witness (a : TreeZ) : H p :=
    addH p (addH p (right p c a) (left p c a)) (right p c (next a))

theorem control_read (a : TreeZ) : cell p c (witness p c a) a = (𝟙,𝟙) := by
    unfold cell probe witness
    rw [add_zero,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_left,
        right_self,lr,right_off p c (Ne.symm (center_ne_next a)),add_zero,add_zero,
        omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_left,
        rl,left_self,rl,zero_add,add_zero]

theorem initial_tag (a : TreeZ) : rtag p c a (witness p c a) = U := by
    unfold rtag cell probe witness
    change (B p (addH p (addH p (right p c a) (left p c a)) (right p c (next a))) (right p c (next a)),
        B p (addH p (addH p (right p c a) (left p c a)) (right p c (next a))) (right p c (next2 a))) = U
    rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_left,
        right_off p c (center_ne_next a),lr,zero_add,zero_add,right_self,
        omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_left,
        right_off p c (center_ne_next2 a),lr,zero_add,
        right_off p c (next_ne_next2 a),zero_add]
    rfl

theorem chosen_strength (a : TreeZ) : strength p c a (witness p c a)=𝟙 := by
    rw [strength,control_read,one_mul]

theorem chosen_tag (a : TreeZ) :
        rtag p c a (hit p c a (witness p c a)) = quarter := by
    rw [hit,read_r p c a _ (turn_unit _),chosen_strength,turn_one,initial_tag,r173Rotation_mul_one]

theorem changed (a : TreeZ) : hit p c a (witness p c a) ≠ witness p c a := by
    intro h
    have e := congrArg (rtag p c a) h
    rw [chosen_tag,initial_tag] at e
    exact TreeR.zero_ne_one (congrArg Prod.fst e)

theorem different_grid (w : TreeN) (j : TreeZ) :
        ContactTreeN.step p c w [j] (witness p c (stride j)) ≠
        ContactTreeN.step p c w [] (witness p c (stride j)) := by
    intro h
    unfold ContactTreeN.step at h
    have e := congrArg (unFly p c w) h
    rw [(fly_inverse p c w _).1,(fly_inverse p c w _).1,hits,hits] at e
    exact changed p c (stride j) e

end CNNA.ContactSelection
