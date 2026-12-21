import PrimitiveTailGrid
import RegisterDirectSum

open CSR CRing TField TreeR
namespace LocalStar.Rootless.RegisterCoefficientGrid
open ActualRegisterProjection WordRegisterTail RegisterWordTransport RegisterPrefixMask
open RegisterDirectSum RegisterCutUpdate SuccessorDenominatorFloor PrimitiveTailGrid

def VectorGrid {I : Type} (D : QStar) (k : I → QStar) : Prop :=
  ∀ i, OnGrid D (k i)

def PullGrid {A I : Type} (m : TreeZ) (d : Bank A I) : Prop :=
  ∀ D k, VectorGrid D k → ∀ c, VectorGrid (TreeQ.ofZ m*D) (d.pull c k)

def EmptyGrid {A I : Type} (m : TreeZ) (d : Bank A I) : Prop :=
  ∀ D k, VectorGrid D k → OnGrid (TreeQ.ofZ m*D) (d.read k [])

def readScale {A : Type} (m : TreeZ) (K : QStar) : Word A → QStar → QStar
  | [], D => K*D
  | _::w, D => readScale m K w (TreeQ.ofZ m*D)

theorem read_grid {A I : Type} (d : Bank A I) (m n : TreeZ)
    (hp : PullGrid m d) (he : EmptyGrid n d)
    (w : Word A) (D : QStar) (k : I → QStar) (hk : VectorGrid D k) :
    OnGrid (readScale m (TreeQ.ofZ n) w D) (d.read k w) := by
  induction w generalizing D k with
  | nil => exact he D k hk
  | cons c w ih =>
    change OnGrid (readScale m (TreeQ.ofZ n) w (TreeQ.ofZ m*D)) (d.read k (c::w))
    rw [show d.read k (c::w) = d.read (d.pull c k) w from d.step c k w]
    exact ih _ _ (hp D k hk c)

theorem selected_pull_grid {A B I : Type} (d : Bank B I) (f : A → Option B)
    (v : Word B) (m : TreeZ) (h : PullGrid m d) :
    PullGrid m (select d f v) := by
  intro D k hk a i
  change OnGrid (TreeQ.ofZ m*D) (selectedPull f d.pull a k i)
  unfold selectedPull
  cases f a with
  | none => exact grid_zero _
  | some c => exact h D k hk c i

theorem selected_empty_grid {A B I : Type} (d : Bank B I) (f : A → Option B)
    (v : Word B) (m n K : TreeZ) (hp : PullGrid m d) (he : EmptyGrid n d)
    (hs : ∀ D, readScale m (TreeQ.ofZ n) v D = TreeQ.ofZ K*D) :
    EmptyGrid K (select d f v) := by
  intro D k hk
  rw [select_eval]
  change OnGrid (TreeQ.ofZ K*D) (d.read k v)
  rw [← hs]
  exact read_grid d m n hp he v D k hk

theorem block_pull_grid {A I J : Type} (d : Bank A I) (e : Bank A J)
    (m : TreeZ) (hd : PullGrid m d) (he : PullGrid m e) :
    PullGrid m (block d e) := by
  intro D k hk c x
  cases x with
  | inl i => exact hd D _ (fun j => hk (Sum.inl j)) c i
  | inr i => exact he D _ (fun j => hk (Sum.inr j)) c i

theorem block_empty_grid {A I J : Type} (d : Bank A I) (e : Bank A J)
    (m : TreeZ) (hd : EmptyGrid m d) (he : EmptyGrid m e) :
    EmptyGrid m (block d e) := by
  intro D k hk
  have H : Sum.elim (fun i : I => k (Sum.inl i)) (fun j : J => k (Sum.inr j)) = k := by
    funext x
    cases x <;> rfl
  rw [← H,block_read]
  exact grid_add (hd D _ (fun i => hk (Sum.inl i))) (he D _ (fun j => hk (Sum.inr j)))

theorem delay_pull_grid {A I : Type} [DecidableEq A] (d : Bank A I) (a : A)
    (m : TreeZ) (hp : PullGrid m d) (he : EmptyGrid m d) :
    PullGrid m (delay d a) := by
  intro D k hk c x
  cases x with
  | inl i => exact hp D _ (fun j => hk (Sum.inl j)) c i
  | inr u =>
    change OnGrid (TreeQ.ofZ m*D) (pulse a c (d.read (fun i => k (Sum.inl i)) []))
    unfold pulse
    by_cases h : c = a
    · rw [ite_eq_left h]
      exact he D _ (fun j => hk (Sum.inl j))
    · rw [ite_eq_right h]
      exact grid_zero _

theorem delay_empty_grid {A I : Type} [DecidableEq A] (d : Bank A I) (a : A)
    (m : TreeZ) : EmptyGrid m (delay d a) := by
  intro D k hk
  change OnGrid (TreeQ.ofZ m*D)
    (WordRead (ListOps.appL (ListOps.mapL Sum.inl d.ids) [Sum.inr ()]) (delayedRead d a) k [])
  rw [delayed_block_read]
  change OnGrid (TreeQ.ofZ m*D) (𝟘 + k (Sum.inr ())*𝟙)
  rw [zero_add,mul_one]
  exact grid_enlarge (hk (Sum.inr ())) m

theorem front_empty_grid {A I : Type} (d : Bank A I) (e : Word A → QStar)
    (g : A → QStar) (b : A → I → QStar)
    (hs : ∀ c w, e (c::w) = g c*e w+d.read (b c) w)
    (hg : ∀ c, g c < 𝟙) (m : TreeZ)
    (hd : EmptyGrid m d) (he : OnGrid (TreeQ.ofZ m) (e [])) :
    EmptyGrid m (extendFront d e g b hs hg) := by
  intro D k hk
  have H : Sum.elim (fun u : Unit => k (Sum.inl u)) (fun i : I => k (Sum.inr i)) = k := by
    funext x
    cases x <;> rfl
  have H' : (fun u : Unit => k (Sum.inl u)) = (fun _ => k (Sum.inl ())) := by
    funext u
    cases u
    rfl
  rw [H'] at H
  rw [← H,extendFront_eval]
  have h := grid_mul (hk (Sum.inl ())) he
  rw [mul_comm D (TreeQ.ofZ m)] at h
  exact grid_add h (hd D _ (fun i => hk (Sum.inr i)))

theorem front_pull_grid {A I : Type} (d : Bank A I) (e : Word A → QStar)
    (g : A → QStar) (b : A → I → QStar)
    (hs : ∀ c w, e (c::w) = g c*e w+d.read (b c) w)
    (hg : ∀ c, g c < 𝟙) (m : TreeZ)
    (hd : PullGrid m d) (hγ : ∀ c, OnGrid (TreeQ.ofZ m) (g c))
    (hb : ∀ c i, OnGrid (TreeQ.ofZ m) (b c i)) :
    PullGrid m (extendFront d e g b hs hg) := by
  intro D k hk c x
  cases x with
  | inl u =>
    have h := grid_mul (hk (Sum.inl ())) (hγ c)
    rw [mul_comm D (TreeQ.ofZ m)] at h
    exact h
  | inr i =>
    have h := grid_mul (hk (Sum.inl ())) (hb c i)
    rw [mul_comm D (TreeQ.ofZ m)] at h
    exact grid_add h (hd D _ (fun j => hk (Sum.inr j)) c i)

end LocalStar.Rootless.RegisterCoefficientGrid
