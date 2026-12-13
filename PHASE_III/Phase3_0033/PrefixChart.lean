import Phase3_0033.BallBits

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless

section
variable {K α : Type} [TOField K] [DecidableEq α]
omit [DecidableEq α] in
theorem p3ag_ray_coordinate_open [DecidableEq α] (i : TreeN) (a : α) :
    (Ray.prefixTopology α).IsOpen (fun r => r i = a) := by
  intro r hr
  exact ⟨TreeN.succ i,fun r' h => (Ray.agree_succ h).trans hr⟩

theorem p3ag_chart_ball_coordinate (c : Topology.Chart (Ray.prefixTopology α) (realTopology K))
    {x : TreeR K} {k : TreeN} (hB : ∀ y, Ball x k y → c.V y) (a b : p3agBall x k) (i : TreeN) :
    c.g a.val i = c.g b.val i := by
  let f : p3agBall x k → Bool := fun z => decide (c.g z.val i = c.g a.val i)
  have hf : ∀ z : p3agBall x k, ∃ n : TreeN, ∀ y : p3agBall x k, RClose z.val y.val (eps n) → f z = f y := by
    intro z
    let W : Ray α → Prop := fun r => r i = c.g z.val i
    have ho := c.g_cont W (p3ag_ray_coordinate_open i (c.g z.val i))
    obtain ⟨n,hn⟩ := ho z.val ⟨hB z.val z.property,rfl⟩
    refine ⟨TreeN.succ n,?_⟩
    intro y hy
    have he := (hn y.val (TreeR.rclose_ball hy)).2
    change c.g y.val i = c.g z.val i at he
    change decide (c.g z.val i = c.g a.val i) = decide (c.g y.val i = c.g a.val i)
    rw [he]
  have he := p3ag_ball_bit_constant f hf a b
  change decide (c.g a.val i = c.g a.val i) = decide (c.g b.val i = c.g a.val i) at he
  have ha : decide (c.g a.val i = c.g a.val i) = true := decide_eq_true rfl
  rw [ha] at he
  exact (of_decide_eq_true he.symm).symm

theorem p3ag_chart_ball_constant (c : Topology.Chart (Ray.prefixTopology α) (realTopology K))
    {x : TreeR K} {k : TreeN} (hB : ∀ y, Ball x k y → c.V y) (a b : p3agBall x k) :
    c.g a.val = c.g b.val := by
  funext i
  exact p3ag_chart_ball_coordinate c hB a b i

theorem p3ag_no_chart_into_real (c : Topology.Chart (Ray.prefixTopology α) (realTopology K))
    (hx : ∃ r, c.U r) : False := by
  obtain ⟨r,hr⟩ := hx
  let x := c.f r
  obtain ⟨k,hk⟩ := c.V_open x (c.maps_f r hr)
  let a : p3agBall x k := ⟨x,TreeR.mem_ball_self x k⟩
  let b : p3agBall x k := ⟨x+ofQ (eps (TreeN.succ k)),TreeR.mem_ball_shift x k⟩
  have h := congrArg c.f (p3ag_chart_ball_constant c hk a b)
  rw [c.fg a.val (hk a.val a.property),c.fg b.val (hk b.val b.property)] at h
  have hlt := TreeR.lt_add_eps x (TreeN.succ k)
  change x = x+ofQ (eps (TreeN.succ k)) at h
  rw [← h] at hlt
  exact TreeR.lt_irrefl x hlt

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3ag_ray_coordinate_open
#print axioms LocalStar.Rootless.p3ag_chart_ball_coordinate
#print axioms LocalStar.Rootless.p3ag_chart_ball_constant
#print axioms LocalStar.Rootless.p3ag_no_chart_into_real
