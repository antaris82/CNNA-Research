import RegisterCoefficientGrid

open CSR CRing TField TreeR
namespace LocalStar.Rootless.ProjectedCoefficientGrid
open ActualRegisterProjection WordRegisterTail RegisterCutUpdate SectorProjectedBoundary
open SuccessorDenominatorFloor PrimitiveTailGrid RegisterCoefficientGrid

def gridPower (m : TreeZ) : TreeN → TreeZ
  | [] => 𝟙
  | _::n => gridPower m n*m

theorem iterateGrid_factor (m : TreeZ) (n : TreeN) (D : QStar) :
    iterateGrid m n D = TreeQ.ofZ (gridPower m n)*D := by
  induction n generalizing D with
  | nil =>
    change D = TreeQ.ofZ (𝟙 : TreeZ)*D
    rw [TreeQ.ofZ_one,one_mul]
  | cons u n ih =>
    cases u
    change iterateGrid m n (TreeQ.ofZ m*D) = TreeQ.ofZ (gridPower m n*m)*D
    rw [ih,TreeQ.ofZ_mul,mul_assoc]

def tailFactor {a : OmegaHaarAnchorIndex} {I : Type} (m : TreeZ) (d : Description a I) : TreeZ :=
  filterScale m (gainList d) * gridPower m (TreeN.succ (count (gainList d)))

theorem tail_common_grid {a : OmegaHaarAnchorIndex} {I : Type}
    (d : Description a I) (m : TreeZ)
    (hq : ∀ q ∈ gainList d, OnGrid (TreeQ.ofZ m) q)
    (hi : ∀ q ∈ gainList d, OnGrid (TreeQ.ofZ m) (inv (𝟙 + -q)))
    (hm : ∀ D v, VectorGrid D v → VectorGrid (TreeQ.ofZ m*D) (d.meanPull v))
    (D : QStar) (k : I → QStar) (hk : VectorGrid D k) :
    VectorGrid (TreeQ.ofZ (tailFactor m d)*D) (d.tail k) := by
  intro i
  have H := grid_description_tail_bounded d k i m D hq hi hm hk
  unfold tailFactor
  rw [TreeQ.ofZ_mul,mul_assoc,← iterateGrid_factor]
  exact H

theorem feed_common_grid {a : OmegaHaarAnchorIndex} {I : Type}
    (d : Description a I) (m u s : TreeZ)
    (hq : ∀ q ∈ gainList d, OnGrid (TreeQ.ofZ m) q)
    (hi : ∀ q ∈ gainList d, OnGrid (TreeQ.ofZ m) (inv (𝟙 + -q)))
    (hm : ∀ D v, VectorGrid D v → VectorGrid (TreeQ.ofZ m*D) (d.meanPull v))
    (hp : PullGrid u d)
    (hs : OnGrid (TreeQ.ofZ s) (inv (natCast (width a))*(natCast (width a)+ -𝟙)))
    (D : QStar) (k : I → QStar) (hk : VectorGrid D k) :
    ∀ c, VectorGrid (TreeQ.ofZ (s*(u*tailFactor m d))*D) (projectedFeed d k c) := by
  intro c i
  have H := tail_common_grid d m hq hi hm D k hk
  have Hk : VectorGrid (TreeQ.ofZ (tailFactor m d)*D) k :=
    fun j => grid_enlarge (hk j) (tailFactor m d)
  have f := grid_projectedFeed d k c i _ _ hs
    (hp _ k Hk c i) (grid_enlarge (H i) u) (hp _ _ H c i)
  rw [TreeQ.ofZ_mul,TreeQ.ofZ_mul,mul_assoc,mul_assoc]
  exact f

theorem cut_empty_grid {a : OmegaHaarAnchorIndex} {I : Type}
    (d : Description a I) (k : I → QStar) (m : TreeZ)
    (he : EmptyGrid m d) : EmptyGrid m (cutExtension d k) := by
  unfold cutExtension
  apply front_empty_grid
  · exact he
  · exact grid_zero _

theorem cut_pull_grid {a : OmegaHaarAnchorIndex} {I : Type}
    (d : Description a I) (k : I → QStar) (m : TreeZ)
    (hp : PullGrid m d)
    (hγ : OnGrid (TreeQ.ofZ m) (inv (natCast (width a))))
    (hb : ∀ c, VectorGrid (TreeQ.ofZ m) (projectedFeed d k c)) :
    PullGrid m (cutExtension d k) := by
  unfold cutExtension
  exact front_pull_grid _ _ _ _ _ _ m hp (fun _ => hγ) hb

theorem grid_pad_right {m : TreeZ} {x : QStar} (h : OnGrid (TreeQ.ofZ m) x) (t : TreeZ) :
    OnGrid (TreeQ.ofZ (m*t)) x := by
  rw [TreeQ.ofZ_mul,mul_comm (TreeQ.ofZ m) (TreeQ.ofZ t)]
  exact grid_enlarge h t

theorem grid_pad_left {m : TreeZ} {x : QStar} (h : OnGrid (TreeQ.ofZ m) x) (t : TreeZ) :
    OnGrid (TreeQ.ofZ (t*m)) x := by
  rw [TreeQ.ofZ_mul]
  exact grid_enlarge h t

theorem pull_pad_right {A I : Type} {d : Bank A I} {m : TreeZ}
    (h : PullGrid m d) (t : TreeZ) : PullGrid (m*t) d := by
  intro D k hk c i
  rw [TreeQ.ofZ_mul,mul_comm (TreeQ.ofZ m) (TreeQ.ofZ t),mul_assoc]
  exact grid_enlarge (h D k hk c i) t

theorem pull_pad_left {A I : Type} {d : Bank A I} {m : TreeZ}
    (h : PullGrid m d) (t : TreeZ) : PullGrid (t*m) d := by
  intro D k hk c i
  rw [TreeQ.ofZ_mul,mul_assoc]
  exact grid_enlarge (h D k hk c i) t

def cutFactor {a : OmegaHaarAnchorIndex} {I : Type}
    (w u m s D : TreeZ) (d : Description a I) : TreeZ :=
  (w*u)*((s*(u*tailFactor m d))*D)

theorem cut_simultaneous_grid {a : OmegaHaarAnchorIndex} {I : Type}
    (d : Description a I) (w u m s D n : TreeZ)
    (hq : ∀ q ∈ gainList d, OnGrid (TreeQ.ofZ m) q)
    (hi : ∀ q ∈ gainList d, OnGrid (TreeQ.ofZ m) (inv (𝟙 + -q)))
    (hm : ∀ T v, VectorGrid T v → VectorGrid (TreeQ.ofZ m*T) (d.meanPull v))
    (hp : PullGrid u d) (he : EmptyGrid n d)
    (hγ : OnGrid (TreeQ.ofZ w) (inv (natCast (width a))))
    (hs : OnGrid (TreeQ.ofZ s) (inv (natCast (width a))*(natCast (width a)+ -𝟙)))
    (k : I → QStar) (hk : VectorGrid (TreeQ.ofZ D) k) :
    PullGrid (cutFactor w u m s D d) (cutExtension d k) ∧ EmptyGrid n (cutExtension d k) := by
  refine ⟨?_,cut_empty_grid d k n he⟩
  let T := (s*(u*tailFactor m d))*D
  have H := feed_common_grid d m u s hq hi hm hp hs _ k hk
  have hb (c : Child (width a)) (i : I) : OnGrid (TreeQ.ofZ T) (projectedFeed d k c i) := by
    unfold T
    rw [TreeQ.ofZ_mul]
    exact H c i
  change PullGrid ((w*u)*T) (cutExtension d k)
  exact cut_pull_grid d k _ (pull_pad_right (pull_pad_left hp w) T)
    (grid_pad_right (grid_pad_right hγ u) T) (fun c i => grid_pad_left (hb c i) (w*u))

theorem width_inverse_grid (a : OmegaHaarAnchorIndex) :
    OnGrid (TreeQ.ofZ (TreeZ.ofN (width a))) (inv (natCast (width a))) := by
  refine ⟨𝟙,?_⟩
  rw [← TreeQ.natCast_eq_ofZ,TreeQ.ofZ_one]
  exact mul_inv_cancel' (natCast_succ_ne_zero _)

theorem width_feed_grid (a : OmegaHaarAnchorIndex) :
    OnGrid (TreeQ.ofZ (TreeZ.ofN (width a)))
      (inv (natCast (width a))*(natCast (width a)+ -𝟙)) := by
  refine ⟨TreeZ.ofN (width a) + -(𝟙 : TreeZ),?_⟩
  have h : (natCast (width a) : QStar)*inv (natCast (width a)) = 𝟙 :=
    mul_inv_cancel' (natCast_succ_ne_zero _)
  rw [← mul_assoc,← TreeQ.natCast_eq_ofZ,h,one_mul,
    TreeQ.ofZ_add,TreeQ.ofZ_neg,TreeQ.ofZ_one,← TreeQ.natCast_eq_ofZ]

theorem mean_grid_from_pull {a : OmegaHaarAnchorIndex} {I : Type}
    (d : Description a I) (u : TreeZ) (hp : PullGrid u d) :
    ∀ D k, VectorGrid D k →
      VectorGrid (TreeQ.ofZ (TreeZ.ofN (width a)*u)*D) (d.meanPull k) := by
  intro D k hk i
  rw [TreeQ.ofZ_mul,mul_assoc]
  exact grid_meanPull d k i _ _ (width_inverse_grid a) (fun c => hp D k hk c i)

def actualCutFactor {a : OmegaHaarAnchorIndex} {I : Type}
    (u g D : TreeZ) (d : Description a I) : TreeZ :=
  let w := TreeZ.ofN (width a)
  cutFactor w u ((w*u)*g) w D d

theorem actual_cut_grid_from_rates {a : OmegaHaarAnchorIndex} {I : Type}
    (d : Description a I) (u g D z : TreeZ)
    (hp : PullGrid u d) (he : EmptyGrid z d)
    (hq : ∀ q ∈ gainList d, OnGrid (TreeQ.ofZ g) q)
    (hi : ∀ q ∈ gainList d, OnGrid (TreeQ.ofZ g) (inv (𝟙 + -q)))
    (k : I → QStar) (hk : VectorGrid (TreeQ.ofZ D) k) :
    PullGrid (actualCutFactor u g D d) (cutExtension d k) ∧ EmptyGrid z (cutExtension d k) := by
  let w := TreeZ.ofN (width a)
  apply cut_simultaneous_grid d w u ((w*u)*g) w D z
  · exact fun q h => grid_pad_left (hq q h) (w*u)
  · exact fun q h => grid_pad_left (hi q h) (w*u)
  · intro T v hv i
    rw [TreeQ.ofZ_mul,mul_comm (TreeQ.ofZ (w*u)) (TreeQ.ofZ g),mul_assoc]
    exact grid_enlarge (mean_grid_from_pull d u hp T v hv i) g
  · exact hp
  · exact he
  · exact width_inverse_grid a
  · exact width_feed_grid a
  · exact hk

end LocalStar.Rootless.ProjectedCoefficientGrid
