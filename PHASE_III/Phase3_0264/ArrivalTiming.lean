import Phase3_0264.PreparedMarkers
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.SixArm CNNA.OmegaCellTreeN CNNA.ContactTreeN CNNA.TagTransport CNNA.TagDependence
namespace CNNA.ArrivalTiming
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "N" => OmegaNode TreeN.zero
local notation "B" => omegaHaarCompletion_pair
local notation "addH" => omegaHaarCompletion_add
local notation "o" => TreeN.zero
variable (p : N) (c : Site)

def incoming (a b : TreeZ) : H p := addH p (right p c (stride a)) (left p c (stride b))

theorem right_arrival (a b : TreeZ) :
        (cell p c (incoming p c a b) (stride a)).1=𝟙 := by
    unfold cell probe incoming
    change B p (addH p (right p c (stride a)) (left p c (stride b))) (right p c (stride a))=𝟙
    rw [omegaHaarCompletion_pair_add_left,right_self,lr,add_zero]

theorem left_arrival (a b : TreeZ) :
        (cell p c (incoming p c a b) (stride b)).2=𝟙 := by
    unfold cell probe incoming
    dsimp only
    rw [add_zero,omegaHaarCompletion_pair_add_left,rl,left_self,zero_add]

theorem right_absent (a b i : TreeZ) (h : i≠a) :
        (cell p c (incoming p c a b) (stride i)).1=𝟘 := by
    unfold cell probe incoming
    change B p (addH p (right p c (stride a)) (left p c (stride b))) (right p c (stride i))=𝟘
    rw [omegaHaarCompletion_pair_add_left,right_off p c (fun e => h (stride_injective e).symm),lr,zero_add]

theorem left_absent (a b i : TreeZ) (h : i≠b) :
        (cell p c (incoming p c a b) (stride i)).2=𝟘 := by
    unfold cell probe incoming
    dsimp only
    rw [add_zero,omegaHaarCompletion_pair_add_left,rl,left_off p c (fun e => h (stride_injective e).symm),zero_add]

def timedInput (j : TreeZ) (n : TreeN) : H p :=
    incoming p c (walkR j n) (walkL j n)

theorem positive_at (w : TreeN) (L : List TreeZ) (j : TreeZ) (n : TreeN)
        (hw : ControlWindow w j n) :
        strength p c (stride j) (run p c w L (timedInput p c j n) n) = 𝟙 := by
    rw [trigger p c w L _ n j hw]
    change inputProduct p c (timedInput p c j n) j n = _
    rw [inputProduct,timedInput,right_arrival,left_arrival,one_mul]

theorem right_time_unique (j : TreeZ) (n m : TreeN) (h : walkR j n=walkR j m) : n=m := by
    unfold walkR at h
    have e := CRing.add_left_cancel h
    have e' := congrArg (fun z : TreeZ => -z) e
    rw [neg_neg,neg_neg] at e'
    exact TreeZ.ofN_injective e'

theorem zero_other_time (w : TreeN) (L : List TreeZ) (j : TreeZ) (n m : TreeN)
        (hn : m≠n) (hw : ControlWindow w j m) :
        strength p c (stride j) (run p c w L (timedInput p c j n) m)=𝟘 := by
    rw [trigger p c w L _ m j hw]
    change inputProduct p c (timedInput p c j n) j m=_
    rw [inputProduct,timedInput,right_absent p c _ _ _ (fun e => hn (right_time_unique j m n e)),zero_mul]

theorem right_site_unique (j k : TreeZ) (n : TreeN) (h : walkR j n=walkR k n) : j=k := by
    unfold walkR at h
    exact CRing.add_right_cancel h

theorem zero_other_site (w : TreeN) (L : List TreeZ) (j k : TreeZ) (n : TreeN)
        (hj : k≠j) (hw : ControlWindow w k n) :
        strength p c (stride k) (run p c w L (timedInput p c j n) n)=𝟘 := by
    rw [trigger p c w L _ n k hw]
    change inputProduct p c (timedInput p c j n) k n=_
    rw [inputProduct,timedInput,right_absent p c _ _ _ (fun e => hj (right_site_unique k j n e)),zero_mul]

end CNNA.ArrivalTiming
