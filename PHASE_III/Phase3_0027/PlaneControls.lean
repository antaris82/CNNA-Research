import Phase3_0026.QuaternionPath

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground PolyId Zorn

private theorem p3zPOS_even_cert : polyCheck
    (PE.var i0*(-(PE.var i0*PE.var i3+(-PE.var i1)*PE.var i2))+
      -(PE.var i1*(PE.var i0*PE.var i2+ -((-PE.var i1)*PE.var i3))))
    (-((PE.var i0*PE.var i0+PE.var i1*PE.var i1)*PE.var i3)) = true := by decide +kernel

private theorem p3zPOS_even_alg (a d p q : TreeR QStar) :
    a*(-(a*q+(-d)*p))+ -(d*(a*p+ -((-d)*q))) = -((a*a+d*d)*q) :=
  polyCheck_sound (ρ := lookup [a,d,p,q]) p3zPOS_even_cert

private theorem p3zPOS_odd_cert : polyCheck
    (PE.var i0*(PE.var i0*PE.var i2+ -((-PE.var i1)*PE.var i3))+
      PE.var i1*(-(PE.var i0*PE.var i3+(-PE.var i1)*PE.var i2)))
    ((PE.var i0*PE.var i0+PE.var i1*PE.var i1)*PE.var i2) = true := by decide +kernel

private theorem p3zPOS_odd_alg (a d p q : TreeR QStar) :
    a*(a*p+ -((-d)*q))+d*(-(a*q+(-d)*p)) = (a*a+d*d)*p :=
  polyCheck_sound (ρ := lookup [a,d,p,q]) p3zPOS_odd_cert

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "c" => p3iPairCoefficient o b x ρ
local notation "J" => p3hPairJ o b x ρ
local notation "T" => p3zConjugatedJ o b x ρ
local notation "ev" => p3gTwice
local notation "n0" => TreeN.zero
local notation "n1" => (TreeN.succ TreeN.zero)

private theorem p3zPOS_J0 (A : V) : c (J A) n0 = -c A n1 := p3i_pair_J_even o b x ρ A TreeN.zero
private theorem p3zPOS_J1 (A : V) : c (J A) n1 = c A n0 := p3i_pair_J_odd o b x ρ A TreeN.zero
private theorem p3zPOS_J2 (A : V) : c (J A) (TreeN.succ n1) = -c A (TreeN.succ (TreeN.succ n1)) :=
  p3i_pair_J_even o b x ρ A (TreeN.succ TreeN.zero)

theorem p3zPOS_same_pair (a d : TreeR QStar) (hd : a*a+d*d = 𝟙) (A : V) :
    T n0 n1 a d A = J A := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro k
  change c (T n0 n1 a d A) k = c (J A) k
  rcases p3i_index_cases k with ⟨n,rfl⟩ | ⟨n,rfl⟩
  · by_cases hn : n = n0
    · subst n
      show c (T n0 n1 a d A) n0 = c (J A) n0
      unfold p3zConjugatedJ
      rw [p3z_plane_rotation_left o b x ρ n0 n1 (by decide),
        p3zPOS_J0 o b x ρ,p3zPOS_J1 o b x ρ,
        p3z_plane_rotation_right o b x ρ n0 n1 (by decide),
        p3z_plane_rotation_left o b x ρ n0 n1 (by decide),
        p3zPOS_even_alg,hd,one_mul,p3zPOS_J0 o b x ρ]
    · have h0 : ev n ≠ n0 := by
        intro he
        have hh := congrArg p3gPairAddress he
        rw [p3g_address_even] at hh
        change (n,false) = (n0,false) at hh
        exact hn (congrArg (fun v : TreeN × Bool => v.1) hh)
      have h1 : ev n ≠ n1 := by
        intro he
        have hh := congrArg p3gPairAddress he
        rw [p3g_address_even] at hh
        change (n,false) = (n0,true) at hh
        have hb := congrArg (fun v : TreeN × Bool => v.2) hh
        cases hb
      have h2 : TreeN.succ (ev n) ≠ n0 := by
        intro he
        have hh := congrArg p3gPairAddress he
        rw [p3g_address_odd] at hh
        change (n,true) = (n0,false) at hh
        have hb := congrArg (fun v : TreeN × Bool => v.2) hh
        cases hb
      have h3 : TreeN.succ (ev n) ≠ n1 := by
        intro he
        have hh := congrArg p3gPairAddress he
        rw [p3g_address_odd] at hh
        change (n,true) = (n0,true) at hh
        exact hn (congrArg (fun v : TreeN × Bool => v.1) hh)
      exact (p3z_conjugated_pair_outside o b x ρ n0 n1 n h0 h1 h2 h3 a d A).1
  · by_cases hn : n = n0
    · subst n
      show c (T n0 n1 a d A) n1 = c (J A) n1
      unfold p3zConjugatedJ
      rw [p3z_plane_rotation_right o b x ρ n0 n1 (by decide),
        p3zPOS_J1 o b x ρ,p3zPOS_J0 o b x ρ,
        p3z_plane_rotation_left o b x ρ n0 n1 (by decide),
        p3z_plane_rotation_right o b x ρ n0 n1 (by decide),
        p3zPOS_odd_alg,hd,one_mul,p3zPOS_J1 o b x ρ]
    · have h0 : ev n ≠ n0 := by
        intro he
        have hh := congrArg p3gPairAddress he
        rw [p3g_address_even] at hh
        change (n,false) = (n0,false) at hh
        exact hn (congrArg (fun v : TreeN × Bool => v.1) hh)
      have h1 : ev n ≠ n1 := by
        intro he
        have hh := congrArg p3gPairAddress he
        rw [p3g_address_even] at hh
        change (n,false) = (n0,true) at hh
        have hb := congrArg (fun v : TreeN × Bool => v.2) hh
        cases hb
      have h2 : TreeN.succ (ev n) ≠ n0 := by
        intro he
        have hh := congrArg p3gPairAddress he
        rw [p3g_address_odd] at hh
        change (n,true) = (n0,false) at hh
        have hb := congrArg (fun v : TreeN × Bool => v.2) hh
        cases hb
      have h3 : TreeN.succ (ev n) ≠ n1 := by
        intro he
        have hh := congrArg p3gPairAddress he
        rw [p3g_address_odd] at hh
        change (n,true) = (n0,true) at hh
        exact hn (congrArg (fun v : TreeN × Bool => v.1) hh)
      exact (p3z_conjugated_pair_outside o b x ρ n0 n1 n h0 h1 h2 h3 a d A).2

theorem p3zPOS_same_pair_transfer (a d : TreeR QStar) (hd : a*a+d*d = 𝟙) (i j : TreeN) :
    p3pTransfer o b x ρ (T n0 n1 a d) i j = p3pTransfer o b x ρ J i j := by
  unfold p3pTransfer
  rw [p3zPOS_same_pair o b x ρ a d hd]

theorem p3zPOS_same_pair_optimal_iff (a d : TreeR QStar) (hd : a*a+d*d = 𝟙) :
    p3tCofinalOptimal o b x ρ (T n0 n1 a d) ↔ p3tCofinalOptimal o b x ρ J := by
  rw [funext (p3zPOS_same_pair o b x ρ a d hd)]

theorem p3zPOS_same_pair_no_witness (a d : TreeR QStar) (hd : a*a+d*d = 𝟙) :
    c (T n0 n1 a d (p3iPairUnit o b x ρ n0)) (TreeN.succ n1) = 𝟘 := by
  rw [p3zPOS_same_pair o b x ρ a d hd,p3zPOS_J2 o b x ρ,
    p3j_unit_offdiag o b x ρ (TreeN.succ (TreeN.succ n1)) n0 (by decide),neg_zero]

theorem p3zPOS_endpoint_one (i j : TreeN) (h : i ≠ j) :
    p3tCofinalOptimal o b x ρ (T i j 𝟙 𝟘) := by
  rw [funext (p3z_conjugated_one o b x ρ i j h)]
  exact (p3t_cofinal_iff_transfers o b x ρ (p3hPairJ o b x ρ) (p3h_pair_J_skew o b x ρ)
    (fun A => by rw [p3h_pair_J_isometry]; exact TreeR.le_refl _)).2 (fun _ _ => rfl)

theorem p3zPOS_endpoint_minus_one (i j : TreeN) (h : i ≠ j) :
    p3tCofinalOptimal o b x ρ (T i j (-𝟙) 𝟘) := by
  rw [funext (p3z_conjugated_minus_one o b x ρ i j h)]
  exact p3v_signed_cofinal o b x ρ (p3zInducedBits (p3zPlaneMask i j))

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3zPOS_endpoint_one
#print axioms LocalStar.Rootless.p3zPOS_endpoint_minus_one
#print axioms LocalStar.Rootless.p3zPOS_same_pair
#print axioms LocalStar.Rootless.p3zPOS_same_pair_transfer
#print axioms LocalStar.Rootless.p3zPOS_same_pair_optimal_iff
#print axioms LocalStar.Rootless.p3zPOS_same_pair_no_witness
