import Phase3_0202.FoilMultiChannelList

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless
open PolyId

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "S" => omegaHaarCompletion_scale
open SComplex

private theorem ff_layer_split_polynomial (c s x : F) :
    (((c*x)*(c*x))+((s*x)*(s*x))) = (((c*c)+(s*s))*(x*x)) := by
    let pc := PE.var TreeN.zero
    let ps := PE.var TreeN.one
    let px := PE.var (TreeN.succ TreeN.one)
    have hc : polyCheck (((pc*px)*(pc*px))+((ps*px)*(ps*px))) (((pc*pc)+(ps*ps))*(px*px)) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [c,s,x]) hc

def ffLayerBranch {ι : Type} (code : ι → Bool) (bit : Bool) (c s : F) (f : ι → F) : ι → F :=
    fun i => (if code i = bit then c else s) * f i

theorem ff_layer_channel_balance {ι : Type} (code : ι → Bool) (c s : F)
    (hn : c*c+s*s = 𝟙) (f : ι → F) (i : ι) :
    ffLayerBranch code false c s f i * ffLayerBranch code false c s f i +
      ffLayerBranch code true c s f i * ffLayerBranch code true c s f i = f i*f i := by
    unfold ffLayerBranch
    cases hi : code i with
    | false =>
        change (c*f i)*(c*f i)+(s*f i)*(s*f i) = f i*f i
        rw [ff_layer_split_polynomial,hn,one_mul]
    | true =>
        change (s*f i)*(s*f i)+(c*f i)*(c*f i) = f i*f i
        rw [ff_layer_split_polynomial,add_comm (s*s) (c*c),hn,one_mul]

theorem ff_layer_arm_energy_balance (p v : N) (k : TreeN) (L : List (Child (r248Arity k)))
    (hL : NodupL L) (code : Child (r248Arity k) → Bool) (c s : F)
    (hn : c*c+s*s = 𝟙) (f : Child (r248Arity k) → F) :
    E p (ffMCArmList p v k L (ffLayerBranch code false c s f)) +
      E p (ffMCArmList p v k L (ffLayerBranch code true c s f)) = E p (ffMCArmList p v k L f) := by
    simp only [ff_mc_arm_list_energy p v k L hL]
    rw [← sumRL_add]
    apply sumRL_congr
    intro i _
    exact ff_layer_channel_balance code c s hn f i

theorem ff_layer_native_coefficients_balance (p v : N) (k : TreeN) (i : Child (r248Arity k))
    (L : List (Child (r248Arity k))) (hL : NodupL L) (code : Child (r248Arity k) → Bool)
    (f : Child (r248Arity k) → F) :
    E p (ffMCArmList p v k L (ffLayerBranch code false (ffMCHalf k).1 (ffMCHalf k).2 f)) +
      E p (ffMCArmList p v k L (ffLayerBranch code true (ffMCHalf k).1 (ffMCHalf k).2 f)) =
        E p (ffMCArmList p v k L f) :=
    ff_layer_arm_energy_balance p v k L hL code _ _ (ff_mc_half_unit k i) f

def ffLayerMass {ι : Type} (L : List ι) (f : ι → F) : F := sumRL L (fun i => f i*f i)

def ffLayerLeafMass {ι : Type} (L : List ι) (c s : F) : List (ι → Bool) → (ι → F) → F
    | [], f => ffLayerMass L f
    | code :: rest, f => ffLayerLeafMass L c s rest (ffLayerBranch code false c s f) +
        ffLayerLeafMass L c s rest (ffLayerBranch code true c s f)

theorem ff_layer_mass_balance {ι : Type} (L : List ι) (code : ι → Bool) (c s : F)
    (hn : c*c+s*s = 𝟙) (f : ι → F) :
    ffLayerMass L (ffLayerBranch code false c s f) + ffLayerMass L (ffLayerBranch code true c s f) = ffLayerMass L f := by
    unfold ffLayerMass
    rw [← sumRL_add]
    apply sumRL_congr
    intro i _
    exact ff_layer_channel_balance code c s hn f i

theorem ff_layer_all_leaves_balance {ι : Type} (L : List ι) (c s : F) (hn : c*c+s*s = 𝟙)
    (codes : List (ι → Bool)) (f : ι → F) : ffLayerLeafMass L c s codes f = ffLayerMass L f := by
    induction codes generalizing f with
    | nil => rfl
    | cons code rest ih =>
        change ffLayerLeafMass L c s rest (ffLayerBranch code false c s f) +
          ffLayerLeafMass L c s rest (ffLayerBranch code true c s f) = ffLayerMass L f
        rw [ih (ffLayerBranch code false c s f),ih (ffLayerBranch code true c s f)]
        exact ff_layer_mass_balance L code c s hn f

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_layer_channel_balance
#print axioms LocalStar.Rootless.ff_layer_arm_energy_balance
#print axioms LocalStar.Rootless.ff_layer_native_coefficients_balance
#print axioms LocalStar.Rootless.ff_layer_mass_balance
#print axioms LocalStar.Rootless.ff_layer_all_leaves_balance
