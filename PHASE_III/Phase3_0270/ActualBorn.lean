import Phase3_0270.BornBoth
import Phase3_0267.HiddenFeed

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.PaperEHidden CNNA.JointStep CNNA.JointReduction
open CNNA.BornTerminal (Graph)
open CNNA.BornBoth (residual)
namespace CNNA.PaperEActual

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "A" => omegaHaarCompletion_add
local notation "D" => r173RotationNorm
local notation "R" => nativeOutletSurvival
local notation "H" => c109Half

def response (p : N) (u v : TreeN → V p) (q : F) : Prop :=
  ConvergesTo (fun j => E p (u j)) q ∧
  ConvergesTo (fun j => E p (v j)) q ∧
  ConvergesTo (fun j => B p (u j) (v j)) (-q) ∧
  ConvergesTo (fun j => E p (A p (u j) (v j))) 𝟘 ∧
  ∀ sites : TreeN → FFLateralSite, (∀ j, (sites j).arity = o) →
  ∀ ports horizons : TreeN → TreeN,
    (∀ (sides : TreeN → Bool) (a : F),
      ConvergesTo (fun j => a * (read p (sites j) (ports j) (v j) (horizons j) (sides j)
        + -read p (sites j) (ports j) (u j) (horizons j) (sides j))) 𝟘) ∧
    (∀ (x : TreeN → V p) (K : F), (∀ j, E p (x j) ≤ K) →
      ConvergesTo (fun j => mixed p (sites j) (ports j) (x j) (u j) (horizons j)
        + mixed p (sites j) (ports j) (x j) (v j) (horizons j)) 𝟘)

def family (p : N) (X : V p) (c : TreeN → SixArm.Site) (m : TreeN → TreeN) (q : F) : Prop :=
  ∃ y z : TreeN → V p,
    (∀ j, Graph p (c j) j (rotor j) false X (y j)) ∧
    (∀ j, Graph p (c j) j (rotor j) true X (z j)) ∧
    (∀ j, B p (y j) (z j) = 𝟘) ∧
    response p (fun j => residual p (c j) (m j) (y j))
      (fun j => residual p (c j) (m j) (z j)) q

theorem terminal_response (p : N) (X : V p) (c : TreeN → SixArm.Site) (m : TreeN → TreeN)
    (hm : Deep m) (t r : F) (ht : ConvergesTo (fun j => D (SixArm.bank p (c j) X)) t)
    (hr : ConvergesTo (fun j => cl104Pow (R j) (m j)) r) :
    family p X c m (r*t*(H*H)) := by
  obtain ⟨y,z,hy,hz,hb,hu,hv,hp,ha⟩ := BornBoth.terminal p X c m hm t r ht hr
  refine ⟨y,z,hy,hz,hb,hu,hv,hp,ha,?_⟩
  intro sites hs ports horizons
  exact ⟨fun sides a => cancelled_pair p sites hs ports horizons sides _ _ _ a hu ha,
    fun x K hx => cancelled_contrast p sites hs ports horizons x _ _ K hx ha⟩

def source (p : N) : V p := SixArm.prepare p SixArm.six (𝟙,𝟘)

theorem quarter (p : N) :
    SixArm.ready p SixArm.six (source p) ∧
    (∀ j, SixArm.tape p SixArm.six (source p) j = (𝟘,𝟘)) ∧
    𝟘 < H*H ∧ family p (source p) (fun _ => SixArm.six) r248Arity (H*H) := by
  have he : D (SixArm.bank p SixArm.six (source p)) = 𝟙 := by
    unfold source
    rw [SixArm.prepared]
    change (𝟙 : F)*𝟙 + 𝟘*𝟘 = 𝟙
    rw [one_mul,zero_mul,add_zero]
  have ht := omegaRealConverges_constant (D (SixArm.bank p SixArm.six (source p)))
  conv at ht => rhs; rw [he]
  have h := terminal_response p (source p) (fun _ => SixArm.six) r248Arity EarlyInlet.fast_deep
    𝟙 𝟙 ht (BornEscape.short_survival r248Arity EarlyInlet.fast_gain)
  rw [one_mul,one_mul] at h
  have hi := SixArm.initial p SixArm.six (𝟙,𝟘)
  exact ⟨hi.1,hi.2,TreeR.mul_pos c109_half_pos c109_half_pos,h⟩

local notation "g" => PortBridge.apparatus
local notation "f" => TreeN.one

theorem apparatus_response (p : N) :
    ∃ y z : TreeN → V p,
      (∀ j, Graph p SixArm.six j (rotor j) false (source p) (y j)) ∧
      (∀ j, Graph p SixArm.six j (rotor j) true (source p) (z j)) ∧
      (∀ j, B p (y j) (z j) = 𝟘) ∧
      let u := fun j => residual p SixArm.six (r248Arity j) (y j)
      let v := fun j => residual p SixArm.six (r248Arity j) (z j)
      ConvergesTo (fun j => E p (u j)) (H*H) ∧
      ConvergesTo (fun j => E p (v j)) (H*H) ∧
      ConvergesTo (fun j => B p (u j) (v j)) (-(H*H)) ∧
      ∀ horizons : TreeN → TreeN,
        (∀ sides : TreeN → Bool,
          ConvergesTo (fun j => read p g f (v j) (horizons j) (sides j)
            + -read p g f (u j) (horizons j) (sides j)) 𝟘) ∧
        ConvergesTo (fun j => mixed p g f (base p) (u j) (horizons j)
            + mixed p g f (base p) (v j) (horizons j)) 𝟘 := by
  obtain ⟨y,z,hy,hz,hb,hu,hv,hp,_,hr⟩ := (quarter p).2.2.2
  refine ⟨y,z,hy,hz,hb,hu,hv,hp,?_⟩
  intro horizons
  obtain ⟨h1,h2⟩ := hr (fun _ => g) (fun _ => rfl) (fun _ => f) horizons
  refine ⟨?_,h2 (fun _ => base p) (E p (base p)) (fun _ => TreeR.le_refl _)⟩
  intro sides
  have he := h1 sides 𝟙
  simp only [one_mul] at he
  exact he

end CNNA.PaperEActual
