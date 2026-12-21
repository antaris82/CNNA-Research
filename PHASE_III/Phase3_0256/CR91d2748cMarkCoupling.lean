import Phase3_0255.CR20b40093MarkSpan
import Phase3_0256.CR91d2748cFiniteTurns
import Phase3_0010.PresentedClosure

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent (Ports)
open CNNA.MarkSpan CNNA.FiniteTurns

namespace CNNA.MarkCoupling

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "K" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
local notation "Z" => omegaHaarCompletion_zero
local notation "E" => omegaHaarCompletion_energy
local notation "R" => r73HaarSqDist
local notation "C" => r173RotationCoord
local notation "W" => omegaRealTwo
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable (p : N)

def tol (k : TreeN) : K := ofQ (eps k)

inductive Mix (p : N) : V p → Prop where
    | zero : Mix p (Z p)
    | mark (v : N) (i n : TreeN) : Mix p (r173MarkingB p v i (MarkSpan.mark i n))
    | sub {x y} : Mix p x → Mix p y → Mix p (D p x y)
    | scale (a : K) {x} : Mix p x → Mix p (S p a x)

def rank (u v x : V p) := S p (B p x u) v

inductive Circuit (p : N) : (V p → V p) → Prop where
    | zero : Circuit p (fun _ => Z p)
    | couple {u v} : Mix p u → Mix p v → Circuit p (rank p u v)
    | add {f g} : Circuit p f → Circuit p g → Circuit p (fun x => A p (f x) (g x))

def Approx (f : V p → V p) :=
    ∀ k, ∃ g, Circuit p g ∧ ∀ x, R p (f x) (g x) ≤ tol k * E p x

theorem finite_mix (x : V p) (n : TreeN) (l : List (OmegaOrientedEdge o)) :
    Mix p (synthesis p x n l) := by
    induction l with
    | nil => exact .zero
    | cons e l ih => exact .sub ih (.scale _ (.mark e.1 e.2 n))

theorem tol_nonneg (k : TreeN) : 𝟘 ≤ tol k := ofQ_le_ofQ (eps_nonneg k)

theorem shrink (a : K) (k : TreeN) : ∃ n, tol n * a ≤ tol k := by
    have h : ConvergesTo tol 𝟘 := by
        intro j
        refine ⟨j,fun n hn => ?_⟩
        rw [zero_add]
        have e := TreeR.add_le_add (tol_nonneg n) (tol_nonneg j)
        rw [zero_add] at e
        exact ⟨ofQ_le_ofQ (eps_le_eps hn),e⟩
    have he := TreeR.converges_mul h (omegaRealConverges_constant a)
    rw [zero_mul] at he
    obtain ⟨n,hn⟩ := he k
    have h' := (hn n (TreeN.le_refl n)).1
    rw [zero_add] at h'
    exact ⟨n,h'⟩

theorem right_le {a b d : K} (hd : 𝟘 ≤ d) (h : a ≤ b) : a*d ≤ b*d := by
    rw [mul_comm a,mul_comm b]
    exact TreeR.mul_le_mul_of_nonneg_left hd h

theorem weighted (x : V p) (a : K) (ha : 𝟘 ≤ a) (k : TreeN) :
    ∃ y, Mix p y ∧ R p x y * a ≤ tol k := by
    obtain ⟨m,hm⟩ := shrink a k
    obtain ⟨j,n,h⟩ := dense p x m
    exact ⟨_,finite_mix p x n (omegaEdgeExhaustion j),
        TreeR.le_trans (right_le ha h) hm⟩

theorem two_errors (x y z a : K) (k : TreeN) (h : x ≤ W*y+W*z)
    (hy : y ≤ tol (s (s k))*a) (hz : z ≤ tol (s (s k))*a) : x ≤ tol k*a := by
    apply TreeR.le_trans h
    have hh := TreeR.add_le_add (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg hy)
        (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg hz)
    unfold tol at hh ⊢
    rw [← mul_assoc,← right_distrib,omegaRealFourEps_shift] at hh
    exact hh

theorem bound (u v x : V p) : E p (rank p u v x) ≤ E p u * E p v * E p x := by
    have h := r61C_haarPair_cauchySchwarz p x u
    rw [omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self] at h
    rw [rank,omegaHaarCompletion_energy_scale,mul_comm (E p u*E p v),← mul_assoc]
    exact right_le (omegaHaarCompletion_energy_nonneg p v) h

theorem left_error (u v w x : V p) :
    R p (rank p u v x) (rank p w v x) ≤ R p u w * E p v * E p x := by
    have e : D p (rank p u v x) (rank p w v x) = rank p (D p u w) v x := by
        apply omegaHaarCompletion_pair_ext
        intro z
        simp only [rank,omegaHaarCompletion_pair_difference_right,
          omegaHaarCompletion_pair_scale_right,right_distrib,neg_mul]
    rw [r73HaarSqDist,e]
    exact bound p _ _ _

theorem right_error (u v w x : V p) :
    R p (rank p u v x) (rank p u w x) ≤ R p v w * E p u * E p x := by
    have e : D p (rank p u v x) (rank p u w x) = rank p u (D p v w) x := by
        apply omegaHaarCompletion_pair_ext
        intro z
        simp only [rank,omegaHaarCompletion_pair_difference_right,
          omegaHaarCompletion_pair_scale_right,left_distrib,mul_neg]
    rw [r73HaarSqDist,e,mul_comm (R p v w)]
    exact bound p _ _ _

theorem couple (u v : V p) : Approx p (rank p u v) := by
    intro k
    obtain ⟨y,hy,ey⟩ := weighted p u _ (omegaHaarCompletion_energy_nonneg p v) (s (s k))
    obtain ⟨z,hz,ez⟩ := weighted p v _ (omegaHaarCompletion_energy_nonneg p y) (s (s k))
    refine ⟨_,.couple hy hz,fun x => ?_⟩
    have hx := omegaHaarCompletion_energy_nonneg p x
    exact two_errors _ _ _ _ k (p3j_sqdist_triangle_bound p _ (rank p y v x) _)
        (TreeR.le_trans (left_error p _ _ _ _) (right_le hx ey))
        (TreeR.le_trans (right_error p _ _ _ _) (right_le hx ez))

theorem combine {f g : V p → V p} (hf : Approx p f) (hg : Approx p g) :
    Approx p (fun x => A p (f x) (g x)) := by
    intro k
    obtain ⟨u,hu,eu⟩ := hf (s (s k))
    obtain ⟨v,hv,ev⟩ := hg (s (s k))
    exact ⟨_,.add hu hv,fun x => two_errors _ _ _ _ k
        (p3h_sqdist_add_bound p _ _ _ _) (eu x) (ev x)⟩

open PolyId

theorem distribute (u v a b x y z : K) :
    (z + -(u*x+v*y)) + ((a*u + -(b*v))*x+(b*u+a*v)*y) =
      z + (u*((a*x+b*y)+ -x) + v*((-b*x+a*y)+ -y)) := by
    let l := PE.var o
    let g := PE.var (s o)
    let d := PE.var (s (s o))
    let f := PE.var (s (s (s o)))
    let m := PE.var (s (s (s (s o))))
    let n := PE.var (s (s (s (s (s o)))))
    let w := PE.var (s (s (s (s (s (s o))))))
    exact polyCheck_sound (lookup [u,v,a,b,x,y,z]) (show polyCheck
      ((w + -(l*m+g*n)) + ((d*l + -(f*g))*m+(f*l+d*g)*n))
      (w + (l*((d*m+f*n)+ -m) + g*((-f*m+d*n)+ -n))) = true from by decide +kernel)

def colA (u v : V p) (q : C) := D p (r169Frame p u v q.1 q.2) u
def colB (u v : V p) (q : C) := D p (r169Frame p u v (-q.2) q.1) v

theorem update (u v x : V p) (q : C) :
    r174AmbientRotation p u v q x = A p x
      (A p (rank p u (colA p u v q) x) (rank p v (colB p u v q) x)) := by
    apply omegaHaarCompletion_pair_ext
    intro w
    simp only [r174AmbientRotation,r174PlaneComplement,r174PlaneProjection,
        r173RotationAction,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,
        rank,omegaHaarCompletion_pair_scale_right,colA,colB,r169Frame_pair_right]
    exact distribute _ _ _ _ _ _ _

def updateable (f : V p → V p) :=
    ∃ g, Approx p g ∧ ∀ x, f x = A p x (g x)

theorem identity : updateable p id := by
    refine ⟨fun _ => Z p,?_,fun x => (omegaHaarCompletion_add_zero p x).symm⟩
    intro k
    refine ⟨_,.zero,fun x => ?_⟩
    rw [MarkGap.sq,add_neg_cancel]
    exact (nonneg_iff _).2 (rnonneg_mul ((nonneg_iff _).1 (tol_nonneg k)) ((nonneg_iff _).1 (omegaHaarCompletion_energy_nonneg p x)))

theorem append (u v : V p) (q : C) (f : V p → V p) (hf : updateable p f)
    (adj : ∀ a, ∃ d, ∀ x, B p a (f x) = B p d x) :
    updateable p (fun x => r174AmbientRotation p u v q (f x)) := by
    obtain ⟨g,hg,eg⟩ := hf
    obtain ⟨i,hi⟩ := adj u
    obtain ⟨j,hj⟩ := adj v
    refine ⟨_,combine p hg (combine p (couple p i (colA p u v q))
        (couple p j (colB p u v q))),fun x => ?_⟩
    dsimp only
    rw [update]
    dsimp only [rank]
    rw [omegaHaarCompletion_pair_comm p (f x) u,hi,omegaHaarCompletion_pair_comm p i x,
        omegaHaarCompletion_pair_comm p (f x) v,hj,omegaHaarCompletion_pair_comm p j x,
        eg,omegaHaarCompletion_add_assoc]

theorem realize {f : V p → V p} (hf : updateable p f) (k : TreeN) :
    ∃ g, Circuit p g ∧ ∀ x, R p (f x) (A p x (g x)) ≤ tol k * E p x := by
    obtain ⟨h,hh,eh⟩ := hf
    obtain ⟨g,hg,eg⟩ := hh k
    refine ⟨g,hg,fun x => ?_⟩
    have e : D p (A p x (h x)) (A p x (g x)) = D p (h x) (g x) := by
        apply omegaHaarCompletion_pair_ext
        intro w
        rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
            omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,
            neg_add,add_add_add_comm,add_neg_cancel,zero_add]
    rw [eh,r73HaarSqDist,e]
    exact eg x

variable (c : Ports) (b : TreeN) (t : K) (weak : Bool)
local notation "r" => (cl104A b * cl104A b)

theorem finite_sweep (ht : (𝟙+r)*t=𝟙) (q : C) (hq : r173RotationUnit q)
    (j m : TreeN) : updateable p (sweep p c b t weak q j m) := by
    induction m with
    | nil => exact identity p
    | cons hd m ih =>
      exact append p _ _ q _ ih (pullback p c b t weak ht q hq j m)

theorem window (ht : (𝟙+r)*t=𝟙) (q : C) (hq : r173RotationUnit q) (n k : TreeN) :
    ∃ g, Circuit p g ∧ ∀ x, R p (turn p c b t weak q n x) (A p x (g x)) ≤ tol k * E p x :=
    realize p (finite_sweep p c b t weak ht q hq n (s (n+n))) k

end CNNA.MarkCoupling
