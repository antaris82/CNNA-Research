import C105Deficit

open CSR CRing TField TOField TreeR ListOps

namespace LocalStar.Rootless
open SComplex

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion

def c105ActualSingleton (o : N) (k : TreeN) (x : H o) (b : QStar) (hb : 𝟘 < b)
    (w : Child (r248Arity k) → CSeq QStar)
    (hw : ∀ i, mkR (w i) = c103Weight o k x i)
    (htotal : ofQ b ≤ sumRL (Child.enum (r248Arity k)) (c103Weight o k x))
    (hpair : ∀ i j, i ≠ j → c103Weight o k x i * c103Weight o k x j = 𝟘) :
    {j : Child (r248Arity k) //
      ofQ (c105Error (Child.enum (r248Arity k)) b) < c103Weight o k x j ∧
      c103Weight o k x j = sumRL (Child.enum (r248Arity k)) (c103Weight o k x) ∧
      ∀ i, i ≠ j → c103Weight o k x i = 𝟘} := by
    let L := Child.enum (r248Arity k)
    have hsum : sumRL L (fun i => mkR (w i)) = sumRL L (c103Weight o k x) :=
        sumRL_congr L (fun i _ => hw i)
    let j := c105SingletonLabel L (Child.nodup_enum _) b hb w
        (hsum.symm ▸ htotal) (fun i j _ _ h => by rw [hw i,hw j]; exact hpair i j h)
    refine ⟨j.val,?_,?_,?_⟩
    · rw [← hw j.val]
      exact j.property.2.1
    · rw [← hw j.val,← hsum]
      exact j.property.2.2.1
    · intro i hi
      rw [← hw i]
      exact j.property.2.2.2 i (Child.mem_enum _ i) hi

end LocalStar.Rootless
