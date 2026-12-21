import Phase3_0226.CL224JoinedSchur

open CSR CRing TField TOField ListOps
namespace LocalStar.Rootless.SchurConflict
open JoinedSchur

variable (L R : Side)
local notation "u" => mean L
local notation "v" => mean R
local notation "n" => size L
local notation "m" => size R
local notation "X" => left L R
local notation "Y" => right L R

def gap : QStar := inv (resistance L R) * sq (u + -v)

theorem side_optimal (x : QStar) : sideEnergy L u = variance L ∧ sideEnergy L u ≤ sideEnergy L x := by
  have he : sideEnergy L u = variance L := by
    rw [split_energy,add_neg_cancel,sq,zero_mul,mul_zero,add_zero]
  refine ⟨he,?_⟩
  rw [he,split_energy]
  exact le_add_of_nonneg_right (mul_nonneg (le_of_lt (size_pos L)) (mul_self_nonneg _))

theorem gap_identity : energy L R X Y = sideEnergy L u + sideEnergy R v + gap L R := by
  rw [reduced,(side_optimal L u).1,(side_optimal R v).1,current,mul_assoc,gap,sq]

theorem gap_positive : 𝟘 < gap L R ↔ u ≠ v := by
  constructor
  · intro h eq
    rw [gap,eq,add_neg_cancel,sq,zero_mul,mul_zero] at h
    exact (ne_of_lt h) rfl
  · intro h
    exact mul_pos (inv_pos (lt_trans zero_lt_one (resistance_gt L R)))
      (mul_self_pos (fun e => h ((LocalStar.sub_eq_zero_iff _ _).mp e)))

theorem frustrated : (sideEnergy L u + sideEnergy R v < energy L R X Y) ↔ u ≠ v := by
  constructor
  · intro h e
    rw [gap_identity,gap,e,add_neg_cancel,sq,zero_mul,mul_zero,add_zero] at h
    exact (ne_of_lt h) rfl
  · intro h
    rw [gap_identity]
    exact lt_add_of_pos_right ((gap_positive L R).mpr h)

def drop (x y : QStar) := (𝟙 + n) * sq (x + -update L y)

theorem weight_pos : 𝟘 < 𝟙 + n := lt_trans zero_lt_one (lt_add_of_pos_right (size_pos L))

theorem update_balance (y : QStar) : sideFlux L (update L y) = -(update L y + -y) := by
  have he : (𝟙+n) * update L y = y + n*u := by
    rw [update,← mul_assoc,mul_inv_cancel' (LocalStar.ne_zero_of_pos (weight_pos L)),one_mul]
  rw [right_distrib,one_mul] at he
  rw [flux,mul_sub,neg_sub']
  apply CRing.add_left_cancel (a := update L y)
  rw [← add_assoc,he,add_sub_cancel_right,add_comm (update L y) (y + -update L y),
      LocalStar.sub_add_cancel']

private theorem side_gap (x a : QStar) : sideEnergy L x =
    sideEnergy L a + n * sq (x + -a) + (𝟙 + 𝟙) * ((x + -a) * sideFlux L a) := by
  unfold sideEnergy size sq sideFlux
  rw [omegaFiniteVarianceDecomposition _ _ a,omegaFiniteSumConstant]

private theorem regroup (a b c d e f g : QStar) :
    (a+b+c) + d + (e+f+g) = (a+d+e) + (f+b) + (c+g) := by
  rw [add_assoc (a+b) c d,add_comm c d,← add_assoc (a+b) d c,add_add_add_comm (a+b+d) c (e+f) g,
    add_assoc a b d,add_comm b d,← add_assoc a d b,add_add_add_comm (a+d) b e f,add_comm b f]

theorem left_drop (x y : QStar) :
    energy L R x y = energy L R (update L y) y + drop L x y := by
  have hs : sq (x + -y) = sq (update L y + -y) + sq (x + -update L y) +
      (𝟙 + 𝟙) * ((x + -update L y) * (update L y + -y)) := omegaSquareShift _ _ _
  rw [energy,side_gap L x (update L y),hs,regroup,update_balance,mul_neg,
    mul_neg,neg_add_cancel,add_zero,drop,right_distrib 𝟙,one_mul]
  rfl

theorem swap (x y : QStar) : energy L R x y = energy R L y x := by
  rw [energy,energy,add_comm (sideEnergy L x),sq,sq,
    ← LocalStar.neg_sub_eq x y,neg_mul_neg]

theorem right_drop (x y : QStar) :
    energy L R x y = energy L R x (update R x) + drop R y x := by
  rw [swap L R x y,swap L R x (update R x),left_drop R L y x]

theorem drop_pos (x y : QStar) : 𝟘 < drop L x y ↔ x ≠ update L y := by
  constructor
  · intro h e
    rw [drop,e,add_neg_cancel,sq,zero_mul,mul_zero] at h
    exact (ne_of_lt h) rfl
  · intro h
    exact mul_pos (weight_pos L) (mul_self_pos (fun e => h ((LocalStar.sub_eq_zero_iff _ _).mp e)))

theorem drop_done (y : QStar) : drop L (update L y) y = 𝟘 := by
  rw [drop,add_neg_cancel,sq,zero_mul,mul_zero]

theorem force_right (y : QStar) (h : ¬ balance L R (update L y) y) :
    drop L (update L y) y < drop R y (update L y) := by
  rw [drop_done]
  apply (drop_pos R y _).mpr
  intro he
  have hf := update_balance R (update L y)
  rw [← he,neg_sub'] at hf
  exact h ⟨update_balance L y,hf⟩

theorem force_left (x : QStar) (h : ¬ balance L R x (update R x)) :
    drop R (update R x) x < drop L x (update R x) := by
  rw [drop_done]
  apply (drop_pos L x _).mpr
  intro he
  have hf := update_balance L (update R x)
  rw [← he] at hf
  have hg := update_balance R x
  rw [neg_sub'] at hg
  exact h ⟨hf,hg⟩

theorem update_mean : update L u = u := by
  have he : u+n*u = (𝟙+n)*u := by rw [right_distrib,one_mul]
  rw [update,he,← mul_assoc,LocalStar.inv_mul_self (LocalStar.ne_zero_of_pos (weight_pos L)),one_mul]

theorem initial_drop (y : QStar) : drop L u y = inv (𝟙+n) * sq (u + -y) := by
  have hh := update_error L u y
  rw [update_mean] at hh
  have hi := mul_inv_cancel' (LocalStar.ne_zero_of_pos (weight_pos L))
  rw [drop,hh,sq,sq,← mul_assoc (𝟙+n),← mul_assoc (𝟙+n),hi,one_mul,
    mul_comm (u + -y),mul_assoc]

theorem initial_positive (h : u ≠ v) : 𝟘 < drop L u v := by
  rw [initial_drop]
  exact mul_pos (inv_pos (weight_pos L)) (mul_self_pos (fun e => h ((LocalStar.sub_eq_zero_iff _ _).mp e)))

theorem tie (h : n = m) : drop L u v = drop R v u := by
  rw [initial_drop,initial_drop,h,sq,sq,← LocalStar.neg_sub_eq u v,neg_mul_neg]

private theorem mul_strict (a b c : QStar) (hab : a < b) (hc : 𝟘 < c) : a*c < b*c := by
  apply lt_of_le_of_ne (mul_le_mul_of_nonneg_right (le_of_lt hc) (le_of_lt hab))
  intro e
  have he := congrArg (fun z => z * inv c) e
  change a*c*inv c = b*c*inv c at he
  rw [mul_assoc,mul_assoc,mul_inv_cancel' (LocalStar.ne_zero_of_pos hc),mul_one,mul_one] at he
  exact ne_of_lt hab he

theorem smaller_first (h : u ≠ v) (hs : n < m) : drop R v u < drop L u v := by
  have hi : inv (𝟙+m) < inv (𝟙+n) := by
    have hh := mul_strict _ _ _ (add_lt_add_left 𝟙 hs)
      (mul_pos (inv_pos (weight_pos L)) (inv_pos (weight_pos R)))
    rw [← mul_assoc,mul_inv_cancel' (LocalStar.ne_zero_of_pos (weight_pos L)),one_mul,
      mul_comm (inv (𝟙+n)) (inv (𝟙+m)),← mul_assoc,
      mul_inv_cancel' (LocalStar.ne_zero_of_pos (weight_pos R)),one_mul] at hh
    exact hh
  rw [initial_drop,initial_drop,sq,sq,← LocalStar.neg_sub_eq u v,neg_mul_neg]
  exact mul_strict _ _ _ hi (mul_self_pos (fun e => h ((LocalStar.sub_eq_zero_iff _ _).mp e)))

def single (x : QStar) : Side := ⟨[TreeN.zero],fun _ => x,⟨TreeN.zero,Or.inl rfl⟩⟩

theorem one_mean (x : QStar) : mean (single x) = x := by
  change inv (natCast TreeN.one) * (x + 𝟘) = x
  rw [natCast_one,inv_one,one_mul,add_zero]

theorem tie_example :
    let A := single 𝟘
    let B := single 𝟙
    𝟘 < gap A B ∧ 𝟘 < drop A (mean A) (mean B) ∧
      drop A (mean A) (mean B) = drop B (mean B) (mean A) := by
  intro A B
  have hd : mean A ≠ mean B := by rw [one_mean,one_mean]; exact zero_ne_one
  exact ⟨(gap_positive A B).mpr hd,initial_positive A B hd,tie A B rfl⟩

theorem injective (a b : QStar) (h : update L a = update L b) : a = b := by
  have hh := update_error L a b
  rw [h,add_neg_cancel] at hh
  exact (LocalStar.sub_eq_zero_iff _ _).mp
    (eq_zero_of_mul_eq_zero_left (LocalStar.ne_zero_of_pos (inv_pos (weight_pos L))) hh.symm)

def Away (x y : QStar) : Prop := x ≠ X ∧ y ≠ Y

theorem away_initial (h : u ≠ v) : Away L R u v := by
  have hm : (𝟘 : QStar) < inv (resistance L R) := inv_pos (lt_trans zero_lt_one (resistance_gt L R))
  have hi : current L R ≠ 𝟘 := mul_ne_zero' (LocalStar.ne_zero_of_pos hm)
    (fun e => h ((LocalStar.sub_eq_zero_iff _ _).mp e))
  have hl := (solved L R).1
  have hr := (solved L R).2
  rw [flux,link] at hl hr
  constructor
  · intro e
    rw [← e,add_neg_cancel,mul_zero] at hl
    have he := congrArg Neg.neg hl
    rw [neg_zero,neg_neg] at he
    exact hi he.symm
  · intro e
    rw [← e,add_neg_cancel,mul_zero] at hr
    exact hi hr.symm

theorem away_left (x y : QStar) (h : Away L R x y) : Away L R (update L y) y :=
  ⟨fun e => h.2 (injective L y Y (e.trans (fixed L R).1.symm)),h.2⟩

theorem away_right (x y : QStar) (h : Away L R x y) : Away L R x (update R x) :=
  ⟨h.1,fun e => h.1 (injective R x X (e.trans (fixed L R).2.symm))⟩

theorem unbalanced (x y : QStar) (h : Away L R x y) : ¬ balance L R x y :=
  fun hb => h.1 ((solve_iff L R x y).mp hb).1

local notation "Pair" => QStar × QStar

def move (b : Bool) (x : Pair) : Pair :=
  if b then (x.1,update R x.1) else (update L x.2,x.2)

def greedy (b : Bool) (x : Pair) : Prop :=
  if b then drop L x.1 x.2 ≤ drop R x.2 x.1 else drop R x.2 x.1 ≤ drop L x.1 x.2

def path (a : TreeN → Bool) : TreeN → Pair
  | [] => (u,v)
  | _::j => move L R (a j) (path a j)

theorem path_away (h : u ≠ v) (a : TreeN → Bool) (j : TreeN) :
    Away L R (path L R a j).1 (path L R a j).2 := by
  induction j with
  | nil => exact away_initial L R h
  | cons c j ih =>
    rw [path]
    cases a j
    · exact away_left L R _ _ ih
    · exact away_right L R _ _ ih

theorem next_greedy (h : u ≠ v) (a : TreeN → Bool) (j : TreeN) (b : Bool) :
    greedy L R b (path L R a (TreeN.succ j)) ↔ b = !(a j) := by
  have hh := path_away L R h a (TreeN.succ j)
  have he := unbalanced L R _ _ hh
  change ¬ balance L R (move L R (a j) (path L R a j)).1 (move L R (a j) (path L R a j)).2 at he
  change greedy L R b (move L R (a j) (path L R a j)) ↔ _
  cases e : a j <;> rw [e] at he
  · have hf := force_right L R (path L R a j).2 he
    cases b
    · exact ⟨fun hbad => False.elim (not_lt_of_le hbad hf), fun hbad => nomatch hbad⟩
    · exact ⟨fun _ => rfl,fun _ => le_of_lt hf⟩
  · have hf := force_left L R (path L R a j).1 he
    cases b
    · exact ⟨fun _ => rfl,fun _ => le_of_lt hf⟩
    · exact ⟨fun hbad => False.elim (not_lt_of_le hbad hf), fun hbad => nomatch hbad⟩

theorem schedule_iff (h : u ≠ v) (a : TreeN → Bool) :
    (∀ j, greedy L R (a j) (path L R a j)) ↔
      greedy L R (a TreeN.zero) (u,v) ∧ ∀ j, a (TreeN.succ j) = !(a j) := by
  constructor
  · intro hg
    exact ⟨hg TreeN.zero,fun j => (next_greedy L R h a j _).mp (hg _)⟩
  · rintro ⟨h0,hs⟩ j
    cases j with
    | nil => exact h0
    | cons c j =>
      cases c
      exact (next_greedy L R h a j _).mpr (hs j)

def alternating (b : Bool) : TreeN → Bool
  | [] => b
  | _::j => !(alternating b j)

theorem either_start (h : u ≠ v) (hs : n = m) (b : Bool) (j : TreeN) :
    greedy L R (alternating b j) (path L R (alternating b) j) := by
  suffices hh : ∀ k, greedy L R (alternating b k) (path L R (alternating b) k) from hh j
  apply (schedule_iff L R h (alternating b)).mpr
  refine ⟨?_,fun _ => rfl⟩
  cases b
  · exact le_of_eq (tie L R hs).symm
  · exact le_of_eq (tie L R hs)

end LocalStar.Rootless.SchurConflict
