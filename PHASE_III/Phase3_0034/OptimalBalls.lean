import Phase3_0034.SignedTopology
import Phase3_0034.PrefixObservers
import Phase3_0032.OptimalContinuity

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "R" => p3hPairRealize o b x ρ
local notation "E" => p3hPairE o b x ρ
local notation "u" => p3iPairUnit o b x ρ
local notation "ev" => p3gTwice
local notation "Jσ" => p3vSignedJ o b x ρ
local notation "δ" => r73HaarSqDist o

theorem p3ah_optimal_ball_constant {z : TreeR QStar} {k : TreeN} (T : p3agBall z k → V → V)
    (hs : ∀ s A B, E (T s A) B = -E A (T s B))
    (hi : ∀ s A, E (T s A) (T s A) ≤ E A A)
    (ho : ∀ s, p3tCofinalOptimal o b x ρ (T s))
    (hc : ∀ s : p3agBall z k, ∀ i : TreeN, ∃ n : TreeN, ∀ t : p3agBall z k,
      RClose s.val t.val (eps n) → δ (R (T s (u (ev i)))) (R (T t (u (ev i)))) ≤ 𝟙)
    (a d : p3agBall z k) : T a = T d := by
  let σ : p3agBall z k → Ray Bool := fun t => p3xCofinalBits o b x ρ (T t) (hs t) (hi t) (ho t)
  have he : ∀ t A, T t A = Jσ (σ t) A := fun t A => p3x_cofinal_classification o b x ρ (T t) (hs t) (hi t) (ho t) A
  have hb : ∀ i : TreeN, ∀ t : p3agBall z k, ∃ n : TreeN, ∀ s : p3agBall z k,
      RClose t.val s.val (eps n) → σ t i = σ s i := by
    intro i t
    obtain ⟨n,hn⟩ := hc t i
    refine ⟨n,fun s h => ?_⟩
    have hd := hn s h
    rw [he t (u (ev i)),he s (u (ev i))] at hd
    exact p3ae_signed_near_bit o b x ρ (σ t) (σ s) i hd
  have hσ : σ a = σ d := funext (fun i => p3ag_ball_bit_constant (fun t => σ t i) (hb i) a d)
  funext A
  rw [he a A,he d A,hσ]

theorem p3ah_no_optimal_ball_injection {z : TreeR QStar} {k : TreeN} (T : p3agBall z k → V → V)
    (hs : ∀ s A B, E (T s A) B = -E A (T s B))
    (hi : ∀ s A, E (T s A) (T s A) ≤ E A A)
    (ho : ∀ s, p3tCofinalOptimal o b x ρ (T s))
    (hc : ∀ s : p3agBall z k, ∀ i : TreeN, ∃ n : TreeN, ∀ t : p3agBall z k,
      RClose s.val t.val (eps n) → δ (R (T s (u (ev i)))) (R (T t (u (ev i)))) ≤ 𝟙)
    (hinj : ∀ a d, T a = T d → a = d) : False := by
  let a : p3agBall z k := ⟨z,TreeR.mem_ball_self z k⟩
  let d : p3agBall z k := ⟨z+ofQ (eps (TreeN.succ k)),TreeR.mem_ball_shift z k⟩
  have h := congrArg Subtype.val (hinj a d (p3ah_optimal_ball_constant o b x ρ T hs hi ho hc a d))
  change z = z+ofQ (eps (TreeN.succ k)) at h
  have hlt := TreeR.lt_add_eps z (TreeN.succ k)
  rw [← h] at hlt
  exact TreeR.lt_irrefl z hlt

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3ah_optimal_ball_constant
#print axioms LocalStar.Rootless.p3ah_no_optimal_ball_injection
