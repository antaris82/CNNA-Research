import Phase3_0234.CL232Frontier
import Phase3_0235.CL233PairLimits
import Phase3_0223.CL221JoinedStar
import Phase3_0225.CL223MeanResponse

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.GlobalConflict
open Frontier MaskLimit OtherRoot SignMask

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "Z" => omegaHaarCompletion_zero
local notation "G" => omegaHaarCompletion_neg
local notation "U" => r163EdgeUnit
local notation "Q" => r249Base
local notation "t" => omegaRealTwo
local notation "D" => r73HaarSqDist
local notation "L" => TreeN.PathLE
local notation "F" => TreeR QStar
local notation "conv" => OmegaHaarCompletionConverges

theorem small (x : F) (hx : 𝟘 ≤ x) : x ≤ (t*t)*x := by
  have h : x ≤ t*x := by
    rw [omegaRealTwo_mul_eq_add]
    have he := TreeR.add_le_add (TreeR.le_refl x) hx
    rw [add_zero] at he
    exact he
  rw [mul_assoc]
  exact TreeR.le_trans h (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg h)

theorem projection (p u : N) (b : TreeN → TreeN) (hb : Growing b) (c : TreeN) :
    conv p (fun n => P p (Q u (b n)) (U p (u,c))) (U p (u,c)) := by
  apply (r73_haarConverges_iff_sqDist _ _ _).mpr
  intro k
  obtain ⟨j,hj⟩ := hb (RootLayer.threshold c k)
  refine ⟨j,fun n hn => ?_⟩
  have hc := TreeN.le_of_maxN_le_left (hj n hn)
  let i : Child (r248Arity (b n)) := ⟨c, TreeN.lt_succ_of_le (TreeN.le_trans hc (TreeN.le_succ _))⟩
  change D p (U p (u,i.idx)) (P p (Q u (b n)) (U p (u,i.idx))) ≤ _
  apply TreeR.le_trans (small _ (r73_sqDist_nonneg p _ _))
  have he := RootLayer.root_modulus u c k (b n) (b n) (hj n hn)
  change D u (StarCompression.turn u (b n) (b n) (U u (u,i.idx))) (G u (U u (u,i.idx))) ≤ _ at he
  rw [r73HaarSqDist,RootLayer.error_vector u _ _ _ (RootLayer.star_root _ _ _ _),
      omegaHaarCompletion_energy_scale,RootLayer.root_residual u u (b n) i] at he
  rw [r73HaarSqDist,RootLayer.root_residual p u (b n) i]
  exact he

theorem varying (p : N) (A : TreeN → H p → H p) (V : H p → H p)
    (ha : ∀ j x y, B p (A j x) (A j y) = B p x y) (h : Strong p A V)
    (X : TreeN → H p) (x : H p) (hx : conv p X x) :
    conv p (fun n => A n (X n)) (V x) := by
  apply (r73_haarConverges_iff_sqDist _ _ _).mpr
  intro k
  obtain ⟨i,hi⟩ := (r73_haarConverges_iff_sqDist _ _ _).mp (h x) (s (s k))
  obtain ⟨j,hj⟩ := (r73_haarConverges_iff_sqDist _ _ _).mp hx (s (s k))
  refine ⟨TreeN.maxN i j,fun n hn => ?_⟩
  apply close p _ _ (A n x) k (hi n (TreeN.le_of_maxN_le_left hn))
  rw [SignMask.iso p _ (ha n),sq_symm]
  exact hj n (TreeN.le_of_maxN_le_right hn)

def cube (p u : N) (b m : TreeN) := JoinedStar.triple (move p u b m)

theorem cube_limit (p u : N) (b m : TreeN → TreeN) (hb : Growing b) (hm : ∀ n, L (b n) (m n))
    (X : TreeN → H p) (x : H p) (hx : conv p X x) :
    conv p (fun n => cube p u (b n) (m n) (X n)) (SignMask.flip p (row u) x) := by
  have h := fixed_root p b m hb hm u
  have ht := varying p _ _ (fun n => move_pair p u (b n) (m n)) h
  have h3 := ht _ _ (ht _ _ (ht _ _ hx))
  rw [SignMask.square] at h3
  exact h3

theorem read (p u v : N) (b m l : TreeN → TreeN) (hb : Growing b) (hl : Growing l)
    (hm : ∀ n, L (b n) (m n)) (X : TreeN → H p) (x : H p) (hx : conv p X x) (c : TreeN) :
    TreeR.ConvergesTo
      (fun n => r164EdgeCoord p (P p (Q v (l n)) (cube p u (b n) (m n) (X n))) (v,c))
      (sign (row u v) (r164EdgeCoord p x (v,c))) := by
  have h := PairLimits.both p _ _ _ _ (cube_limit p u b m hb hm X x hx) (projection p v l hl c)
  change TreeR.ConvergesTo _ (r164EdgeCoord p (SignMask.flip p (row u) x) (v,c)) at h
  rw [coord] at h
  unfold r164EdgeCoord
  simp only [omegaHaarCompletion_reminimize_selfAdjoint]
  exact h

def delta (p v : N) (b m l : TreeN) (x : H p) (c : TreeN) :=
  r164EdgeCoord p (P p (Q v m) (cube p (omegaParent o v) b m x)) (v,c) +
    -r164EdgeCoord p (P p (Q v m) (cube p v m l x)) (v,c)

variable (p : N) (b m l : TreeN → TreeN) (X : TreeN → H p) (x : H p)

theorem second_grows (hb : Growing b) (hm : ∀ n, L (b n) (m n)) : Growing m := by
  intro k
  obtain ⟨j,hj⟩ := hb k
  exact ⟨j,fun n hn => TreeN.le_trans (hj n hn) (hm n)⟩

theorem limit (hb : Growing b) (hm : ∀ n, L (b n) (m n)) (hl : ∀ n, L (m n) (l n))
    (hx : conv p X x) (v : N) (c : TreeN) :
    TreeR.ConvergesTo (fun n => delta p v (b n) (m n) (l n) (X n) c) (t*r164EdgeCoord p x (v,c)) := by
  have mg := second_grows b m hb hm
  have h := read p (omegaParent o v) v b m m hb mg hm X x hx c
  have g := read p v v m l m mg mg hl X x hx c
  have hn : omegaParent o v ≠ v := by
    intro he
    have hu := omegaStep_parent o v
    rw [he] at hu
    exact omega_step_ne_self o v _ hu
  rw [sign,ite_eq_right (show ¬ row (omegaParent o v) v = true from fun h' => hn (of_decide_eq_true h'))] at h
  rw [sign,ite_eq_left (show row v v = true from decide_eq_true rfl)] at g
  have hd := TreeR.converges_add h (TreeR.converges_neg g)
  rw [neg_neg,← omegaRealTwo_mul_eq_add] at hd
  exact hd

def Compatible := ∀ v c, TreeR.ConvergesTo (fun n => delta p v (b n) (m n) (l n) (X n) c) 𝟘

theorem zero_iff (hb : Growing b) (hm : ∀ n, L (b n) (m n)) (hl : ∀ n, L (m n) (l n))
    (hx : conv p X x) : Compatible p b m l X ↔ x = Z p := by
  constructor
  · intro h
    apply r164EdgeCoord_ext p
    rintro ⟨v,c⟩
    have hd := TreeR.limit_unique (limit p b m l X x hb hm hl hx v c) (h v c)
    have hq : r164EdgeCoord p x (v,c) = 𝟘 := by
      rw [omegaRealTwo_mul_eq_add] at hd
      rw [← one_mul (r164EdgeCoord p x (v,c)),← MeanResponse.half_sum,
        right_distrib,← left_distrib,hd,mul_zero]
    rw [hq]
    exact (omegaHaarCompletion_pair_zero_left p _).symm
  · intro he v c
    have h := limit p b m l X x hb hm hl hx v c
    rw [he,show r164EdgeCoord p (Z p) (v,c) = 𝟘 from omegaHaarCompletion_pair_zero_left p _,mul_zero] at h
    exact h

theorem no_unit_limit (hb : Growing b) (hm : ∀ n, L (b n) (m n)) (hl : ∀ n, L (m n) (l n))
    (hE : ∀ n, E p (X n) = 𝟙) (h : Compatible p b m l X) :
    ¬ ∃ y, conv p X y := by
  rintro ⟨y,hy⟩
  have h0 := (zero_iff p b m l X y hb hm hl hy).mp h
  have h1 := PairLimits.energy p X y hy
  rw [show (fun n => E p (X n)) = fun _ : TreeN => 𝟙 from funext hE] at h1
  have bad := TreeR.limit_unique h1 (omegaRealConverges_constant _)
  rw [h0,← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_zero_left] at bad
  exact TreeR.ne_of_apart (Or.inl TreeR.zero_lt_one) bad

def ExactRead :=
  ∀ (v : N) n, TreeN.PathLT (omegaIncoming o v) (r248Arity (b n)) →
    P p (Q v (m n)) (cube p (omegaParent o v) (b n) (m n) (X n)) =
      P p (Q v (m n)) (cube p v (m n) (l n) (X n))

theorem exact_implies (hb : Growing b) (h : ExactRead p b m l X) : Compatible p b m l X := by
  intro v c k
  obtain ⟨j,hj⟩ := hb (omegaIncoming o v)
  refine ⟨j,fun n hn => ?_⟩
  have ha : TreeN.PathLT (omegaIncoming o v) (r248Arity (b n)) :=
    TreeN.lt_succ_of_le (TreeN.le_trans (hj n hn) (TreeN.le_succ _))
  have hz : delta p v (b n) (m n) (l n) (X n) c = 𝟘 := by
    unfold delta
    rw [h v n ha,add_neg_cancel]
  dsimp only
  rw [hz]
  exact (omegaRealConverges_constant (𝟘 : F) k).elim (fun j hj => hj j (TreeN.le_refl j))

theorem only_zero (hb : Growing b) (hm : ∀ n, L (b n) (m n)) (hl : ∀ n, L (m n) (l n))
    (h : ExactRead p b m l (fun _ => x)) : x = Z p :=
  (zero_iff p b m l _ x hb hm hl (PairLimits.fixed p x)).mp (exact_implies p b m l _ hb h)

theorem no_unit (hb : Growing b) (hm : ∀ n, L (b n) (m n)) (hl : ∀ n, L (m n) (l n)) :
    ¬ ∃ y, E p y = 𝟙 ∧ ExactRead p b m l (fun _ => y) := by
  rintro ⟨y,hy,h⟩
  exact no_unit_limit p b m l (fun _ => y) hb hm hl (fun _ => hy)
    (exact_implies p b m l _ hb h) ⟨y,PairLimits.fixed p y⟩

theorem doubled_child (hb : Growing b) (hm : ∀ n, L (b n) (m n)) (hl : ∀ n, L (m n) (l n))
    (hx : conv p X x) (v : N) (c : TreeN) :
    TreeR.ConvergesTo (fun n =>
      r164EdgeCoord p (P p (Q v (m n)) (cube p (omegaParent o v) (b n) (m n) (X n))) (v,c) +
      -r164EdgeCoord p (P p (Q v (m n)) (cube p v (m n) (l n)
          (cube p v (m n) (l n) (X n)))) (v,c)) 𝟘 := by
  have mg := second_grows b m hb hm
  have h := read p (omegaParent o v) v b m m hb mg hm X x hx c
  have g := read p v v m l m mg mg hl _ _ (cube_limit p v m l mg hl X x hx) c
  have hn : omegaParent o v ≠ v := by
    intro he
    have hu := omegaStep_parent o v
    rw [he] at hu
    exact omega_step_ne_self o v _ hu
  rw [sign,ite_eq_right (show ¬ row (omegaParent o v) v = true from fun h' => hn (of_decide_eq_true h'))] at h
  have ht : row v v = true := decide_eq_true rfl
  rw [coord] at g
  change TreeR.ConvergesTo _ (sign (row v v) (sign (row v v) _)) at g
  rw [ht,sign,sign,ite_eq_left rfl,ite_eq_left rfl,neg_neg] at g
  have hd := TreeR.converges_add h (TreeR.converges_neg g)
  rw [add_neg_cancel] at hd
  exact hd

local notation "A" => OmegaOrientedEdge TreeN.zero
local notation "r" => (ofQ omegaHalfQ)

def LimitSamples (d : A → F) (a : F) : Prop :=
  ∃ edges : List A, ListOps.NodupL edges ∧
    a = SComplex.sumRL edges (fun e => (r*d e)*(r*d e))

theorem total (hb : Growing b) (hm : ∀ n, L (b n) (m n)) (hl : ∀ n, L (m n) (l n))
    (hx : conv p X x) (d : A → F)
    (hd : ∀ v c, TreeR.ConvergesTo (fun n => delta p v (b n) (m n) (l n) (X n) c) (d (v,c))) :
    TreeR.IsLUB (LimitSamples d) (E p x) := by
  let V := (omegaHaarNamedEnergyCompletion_pinned p x).potential
  have he : (fun e => (r*d e)*(r*d e)) = omegaRealEdgeCost V := by
    funext e
    obtain ⟨v,c⟩ := e
    have hu := TreeR.limit_unique (hd v c) (limit p b m l X x hb hm hl hx v c)
    unfold omegaRealEdgeCost
    rw [hu,omegaRealTwo_mul_eq_add, left_distrib,← right_distrib,MeanResponse.half_sum,
      one_mul,r164EdgeCoord_drop]
  unfold LimitSamples
  rw [he]
  exact omegaHaarCompletion_energy_exact p x

theorem unit_total (hb : Growing b) (hm : ∀ n, L (b n) (m n)) (hl : ∀ n, L (m n) (l n))
    (hx : E p x = 𝟙) :
    ∃ d : A → F, (∀ v c, TreeR.ConvergesTo
      (fun n => delta p v (b n) (m n) (l n) x c) (d (v,c))) ∧ TreeR.IsLUB (LimitSamples d) 𝟙 := by
  let d : A → F := fun e => t * r164EdgeCoord p x e
  have hd := limit p b m l (fun _ => x) x hb hm hl (PairLimits.fixed p x)
  refine ⟨d,hd,?_⟩
  rw [← hx]
  exact total p b m l _ x hb hm hl (PairLimits.fixed p x) d hd

end LocalStar.Rootless.GlobalConflict
