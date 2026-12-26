import Phase3_0267.NormalizedReadout

open CSR CRing TField TOField TreeR LocalStar.PolyId
namespace LocalStar.Rootless.PortBridge

local notation "R" => TreeR QStar
local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "two" => omegaRealTwo

variable (p : N) (g : FFLateralSite) (f : TreeN)

theorem total (h : g.arity = o) (hf : TreeN.PathLE g.arity f) (a b : R) :
    let x := axisX g f a b
    let y := axisY g f a b
    omegaHaarCompletion_energy p (ffDRPSourceOnly p g f a b) = x*x+y*y := by
    let X := axisX g f a b
    let Y := axisY g f a b
    let u := PE.var o
    let v := PE.var TreeN.one
    let t := PE.one + PE.one
    have hc : polyCheck ((u+v)*(u+v)+(u + -v)*(u + -v)) (t*(u*u+v*v)) = true := by decide +kernel
    have e : (X+Y)*(X+Y)+(X + -Y)*(X + -Y) = two*(X*X+Y*Y) :=
        polyCheck_sound (ρ := lookup [X,Y]) hc
    have nz : (𝟙 : QStar)+𝟙 ≠ 𝟘 := ne_zero_of_pos (lt_trans zero_lt_one (lt_add_of_pos_right zero_lt_one))
    have nt : two ≠ 𝟘 := by
        intro z
        apply nz
        apply TreeR.ofQ_injective
        rw [ofQ_add,ofQ_one,ofQ_zero]
        exact z
    apply TreeR.mul_left_cancel_of_ne nt
    rw [← ff_drp_source_effect_complete p g h f hf a b o]
    change two*(ffDRPRecordE p g f a b o false + ffDRPRecordE p g f a b o true) = two*(X*X+Y*Y)
    obtain ⟨hl,hr⟩ := register_formula p g f h hf a b o
    rw [left_distrib,hl,hr]
    exact e

universe u

def device {Z : Type u} (step : TreeN → Z → (TreeN → R) → Z) (initial : Z)
    (data : TreeN → TreeN → R) : TreeN → Z
    | [] => initial
    | _ :: k => step k (device step initial data k) (data k)

theorem no_local_split {Z : Type u} (h : g.arity = o) (hf : TreeN.PathLE g.arity f)
    (a : R) (step : TreeN → Z → (TreeN → R) → Z) (initial : Z)
    (detect : (TreeN → Z) → Prop) :
    let state := fun d => device step initial (trace p g f a (-a) d)
    ¬ FFDRPExactlyOne (detect (state false)) (detect (state true)) :=
    no_exclusive_trace p g f h hf a (fun data => detect (device step initial data))

def armed (z : Bool) (x : TreeN → TreeN → R) : Prop :=
    z = true ∧ x (TreeN.succ (TreeN.succ TreeN.two)) o ≠ 𝟘

theorem unequal_seed (h : g.arity = o) (hf : TreeN.PathLE g.arity f)
    (hg : ffDRPRecordGain g f ≠ 𝟘) (a : R) (ha : a ≠ 𝟘) (chosen : Bool) :
    let hit := fun d => armed (decide (d = chosen)) (trace p g f a (-a) d)
    FFDRPExactlyOne (hit false) (hit true) ∧ hit chosen := by
    have nz (d : Bool) :
        trace p g f a (-a) d (TreeN.succ (TreeN.succ TreeN.two)) o ≠ 𝟘 := by
        cases d
        · unfold trace
          rw [snapshot p g f h hf]
          exact TreeR.mul_ne_zero' (minus_c_ne g f hg) ha
        · rw [← same_trace p g f h hf]
          unfold trace
          rw [snapshot p g f h hf]
          exact TreeR.mul_ne_zero' (minus_c_ne g f hg) ha
    cases chosen
    · exact ⟨Or.inl ⟨⟨rfl,nz false⟩,fun x => Bool.false_ne_true x.1⟩,⟨rfl,nz false⟩⟩
    · exact ⟨Or.inr ⟨⟨rfl,nz true⟩,fun x => Bool.false_ne_true x.1⟩,⟨rfl,nz true⟩⟩

end LocalStar.Rootless.PortBridge
