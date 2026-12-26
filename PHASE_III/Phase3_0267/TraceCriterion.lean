import Phase3_0267.RegisterHistory

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.PortBridge

local notation "R" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "four" => s (s TreeN.two)
local notation "N" => OmegaNode o

variable (p : N) (g : FFLateralSite) (f : TreeN)
local notation "c" => ffRecordSelfAmplitude g f
local notation "gain" => ffDRPRecordGain g f
local notation "T" => trace p g f

theorem minus_c_ne (hg : gain ≠ 𝟘) : -c ≠ 𝟘 := by
    intro z
    have e : c = 𝟘 := by rw [← neg_neg c,z,neg_zero]
    apply hg
    unfold ffDRPRecordGain
    simp only [e,zero_mul,add_zero]

theorem trace_iff (h : g.arity = o) (hf : TreeN.PathLE g.arity f)
    (hg : gain ≠ 𝟘) (a b : R) :
    T a b false = T a b true ↔ b = -a := by
    constructor
    · intro he
      have atZero := congrFun (congrFun he four) o
      unfold trace at atZero
      rw [snapshot p g f h hf,snapshot p g f h hf] at atZero
      change (-c)*a = -((-c)*b) at atZero
      apply TreeR.mul_left_cancel_of_ne (minus_c_ne g f hg)
      rw [mul_neg,atZero,neg_neg]
    · intro he
      rw [he]
      exact same_trace p g f h hf a

theorem energy_iff (h : g.arity = o) (hf : TreeN.PathLE g.arity f)
    (hg : gain ≠ 𝟘) (a b : R) (n : TreeN) :
    ffDRPRecordE p g f a b n false = ffDRPRecordE p g f a b n true ↔ a*a = b*b := by
    have e := ff_drp_source_calibrated_register_energy p g h f hf a b n
    unfold ffDRPRecordE
    rw [e.1,e.2]
    exact ⟨fun h₀ => TreeR.mul_left_cancel_of_ne hg h₀,congrArg (fun z => gain*z)⟩

theorem common_rule_iff (h : g.arity = o) (hf : TreeN.PathLE g.arity f)
    (hg : gain ≠ 𝟘) (a b : R) :
    (∀ test : (TreeN → TreeN → R) → Prop,
      ¬ FFDRPExactlyOne (test (T a b false)) (test (T a b true))) ↔ b = -a := by
    constructor
    · intro all
      apply (trace_iff p g f h hf hg a b).mp
      funext n j
      apply TreeR.eq_of_not_not_eq
      intro hn
      exact all (fun v => T a b false n j = v n j) (Or.inl ⟨rfl,hn⟩)
    · intro e
      rw [e]
      exact no_exclusive_trace p g f h hf a

theorem distinct_control (h : g.arity = o) (hf : TreeN.PathLE g.arity f)
    (hg : gain ≠ 𝟘) :
    T 𝟙 𝟙 false ≠ T 𝟙 𝟙 true ∧
    T 𝟙 (-𝟙) false = T 𝟙 (-𝟙) true ∧
    ∀ n d, ffDRPRecordE p g f 𝟙 𝟙 n d = ffDRPRecordE p g f 𝟙 (-𝟙) n d := by
    refine ⟨?_,same_trace p g f h hf 𝟙,phase_control p g f h hf 𝟙⟩
    intro same
    have h₁ := (trace_iff p g f h hf hg 𝟙 𝟙).mp same
    have h₂ : (𝟙 : R)+𝟙 = 𝟘 := (congrArg (fun z : R => (𝟙 : R)+z) h₁).trans (add_neg_cancel _)
    have nz : (𝟙 : QStar)+𝟙 ≠ 𝟘 := ne_zero_of_pos (lt_trans zero_lt_one (lt_add_of_pos_right zero_lt_one))
    apply nz
    apply TreeR.ofQ_injective
    rw [ofQ_add,ofQ_one,ofQ_zero,h₂]

theorem nontrivial_pair (h : g.arity = o) (n : TreeN) :
    let e := ffDRPRecordE p g TreeN.one 𝟙 (-𝟙) n
    e false = e true ∧ e false ≠ 𝟘 ∧ e true ≠ 𝟘 :=
    both_nonzero p g TreeN.one h (h.symm ▸ TreeN.zero_le TreeN.one)
        (ff_drp_binary_ternary_gain_nonzero g h) 𝟙 (Ne.symm TreeR.zero_ne_one) n

end LocalStar.Rootless.PortBridge
