import Phase3_0033.PrefixChart

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless

section
variable {α : Type}

theorem p3ah_ray_coordinate_open (i : TreeN) (a : α) :
    (Ray.prefixTopology α).IsOpen (fun r => r i = a) := by
  intro r hr
  exact ⟨TreeN.succ i,fun r' h => (Ray.agree_succ h).trans hr⟩

def p3ahBoolSeparated (α : Type) : Prop :=
  ∀ a b : α, (∀ F : α → Bool, F a = F b) → a = b

theorem p3ah_bool_separated_decidable [DecidableEq α] : p3ahBoolSeparated α := by
  intro a b h
  have he := h (fun z => decide (z = a))
  change decide (a = a) = decide (b = a) at he
  rw [decide_eq_true (rfl : a = a)] at he
  exact (of_decide_eq_true he.symm).symm

end

section
variable {K α : Type} [TOField K]

theorem p3ah_ball_observer_constant (U : TreeR K → Prop) (g : TreeR K → Ray α)
    (hg : Topology.ContinuousOn (realTopology K) (Ray.prefixTopology α) g U)
    {x : TreeR K} {k : TreeN} (hB : ∀ y, Ball x k y → U y)
    (a b : p3agBall x k) (i : TreeN) (F : α → Bool) : F (g a.val i) = F (g b.val i) := by
  let f : p3agBall x k → Bool := fun z => F (g z.val i)
  have hf : ∀ z : p3agBall x k, ∃ n : TreeN, ∀ y : p3agBall x k,
      RClose z.val y.val (eps n) → f z = f y := by
    intro z
    have ho := hg (fun r => r i = g z.val i) (p3ah_ray_coordinate_open i (g z.val i))
    obtain ⟨n,hn⟩ := ho z.val ⟨hB z.val z.property,rfl⟩
    refine ⟨TreeN.succ n,fun y hy => ?_⟩
    have he := (hn y.val (TreeR.rclose_ball hy)).2
    change g y.val i = g z.val i at he
    exact congrArg F he.symm
  exact p3ag_ball_bit_constant f hf a b

theorem p3ah_ball_ray_constant (U : TreeR K → Prop) (g : TreeR K → Ray α)
    (hg : Topology.ContinuousOn (realTopology K) (Ray.prefixTopology α) g U)
    (hsep : p3ahBoolSeparated α) {x : TreeR K} {k : TreeN}
    (hB : ∀ y, Ball x k y → U y) (a b : p3agBall x k) : g a.val = g b.val := by
  funext i
  exact hsep _ _ (fun F => p3ah_ball_observer_constant U g hg hB a b i F)

theorem p3ah_no_injection_of_separates (U : TreeR K → Prop) (hU : (realTopology K).IsOpen U)
    (hx : ∃ y, U y) (g : TreeR K → Ray α)
    (hg : Topology.ContinuousOn (realTopology K) (Ray.prefixTopology α) g U)
    (hsep : p3ahBoolSeparated α)
    (hinj : ∀ a b, U a → U b → g a = g b → a = b) : False := by
  obtain ⟨x,hx⟩ := hx
  obtain ⟨k,hk⟩ := hU x hx
  let a : p3agBall x k := ⟨x,TreeR.mem_ball_self x k⟩
  let b : p3agBall x k := ⟨x+ofQ (eps (TreeN.succ k)),TreeR.mem_ball_shift x k⟩
  have h := hinj a.val b.val (hk a.val a.property) (hk b.val b.property)
    (p3ah_ball_ray_constant U g hg hsep hk a b)
  have hlt := TreeR.lt_add_eps x (TreeN.succ k)
  change x = x+ofQ (eps (TreeN.succ k)) at h
  rw [← h] at hlt
  exact TreeR.lt_irrefl x hlt

theorem p3ah_no_continuous_injection [DecidableEq α] (U : TreeR K → Prop) (hU : (realTopology K).IsOpen U)
    (hx : ∃ y, U y) (g : TreeR K → Ray α)
    (hg : Topology.ContinuousOn (realTopology K) (Ray.prefixTopology α) g U)
    (hinj : ∀ a b, U a → U b → g a = g b → a = b) : False :=
  p3ah_no_injection_of_separates U hU hx g hg p3ah_bool_separated_decidable hinj

theorem p3ah_no_continuous_left_inverse [DecidableEq α] (U : TreeR K → Prop) (hU : (realTopology K).IsOpen U)
    (hx : ∃ y, U y) (g : TreeR K → Ray α)
    (hg : Topology.ContinuousOn (realTopology K) (Ray.prefixTopology α) g U)
    (f : Ray α → TreeR K) (hfg : ∀ y, U y → f (g y) = y) : False := by
  apply p3ah_no_continuous_injection U hU hx g hg
  intro a b ha hb he
  exact (hfg a ha).symm.trans ((congrArg f he).trans (hfg b hb))

theorem p3ah_no_chart_of_separates (c : Topology.Chart (Ray.prefixTopology α) (realTopology K))
    (hsep : p3ahBoolSeparated α) (hx : ∃ r, c.U r) : False := by
  obtain ⟨r,hr⟩ := hx
  apply p3ah_no_injection_of_separates c.V c.V_open ⟨c.f r,c.maps_f r hr⟩ c.g c.g_cont hsep
  intro a b ha hb he
  exact (c.fg a ha).symm.trans ((congrArg c.f he).trans (c.fg b hb))

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3ah_ray_coordinate_open
#print axioms LocalStar.Rootless.p3ahBoolSeparated
#print axioms LocalStar.Rootless.p3ah_bool_separated_decidable
#print axioms LocalStar.Rootless.p3ah_ball_observer_constant
#print axioms LocalStar.Rootless.p3ah_ball_ray_constant
#print axioms LocalStar.Rootless.p3ah_no_injection_of_separates
#print axioms LocalStar.Rootless.p3ah_no_continuous_injection
#print axioms LocalStar.Rootless.p3ah_no_continuous_left_inverse
#print axioms LocalStar.Rootless.p3ah_no_chart_of_separates
