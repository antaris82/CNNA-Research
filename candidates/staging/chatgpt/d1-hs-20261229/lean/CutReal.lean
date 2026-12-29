import CutBudget

open CSR CRing TField TOField LocalStar ListOps FinSum

namespace LocalStar.Rootless.AdaptiveHS

open TreeN (succ)
local notation "C" => (natCast : TreeN → QStar)
local notation "W" => omegaSectorCylinderWeight
local notation "R" => omegaHaarEnergyRate

set_option warningAsError true

variable {b : TreeN} {w : Word (Child (succ b))}

abbrev RealVec (d : TreeN) := Child d → TreeR QStar
abbrev RealBlocks (d : TreeN) := List (Child (succ d)) → RealVec d → RealVec d

def liftVec (x : Vec b) : RealVec b := fun i => TreeR.ofQ (x i)

def coordinate (u : Word (Child (succ b))) :
    List (Child (succ b)) → Word (Child (succ b))
    | [] => u
    | c::p => coordinate (c::u) p

def realGreen (u : Word (Child (succ b))) : RealBlocks b :=
    fun p x i => TreeR.ofQ (inv (R (succ b) (Word.depth (coordinate u p)))) * x i

theorem solves (hb : TreeN.PathLT TreeN.zero b)
    (u : Word (Child (succ b))) (p : List (Child (succ b))) (x : RealVec b) (i : Child b) :
    TreeR.ofQ (R (succ b) (Word.depth (coordinate u p))) * realGreen u p x i = x i := by
    unfold realGreen
    rw [← mul_assoc, ← TreeR.ofQ_mul,
        mul_inv_cancel' (ne_zero_of_pos (r181HaarRate_pos _ _ hb)), TreeR.ofQ_one, one_mul]

def realProjection : {u : Word (Child (succ b))} → OmegaCylinderDatum (succ b) u → RealBlocks b
    | _, .atom _ _, [] => fun _ _ => 𝟘
    | _, .split _ _, [] => fun x => x
    | _, t, c::p => realProjection (descend t c) p

theorem projection_cases (t : OmegaCylinderDatum (succ b) w) (p : List (Child (succ b))) :
    (∀ x i, realProjection t p x i = 𝟘) ∨ (∀ x i, realProjection t p x i = x i) := by
    induction p generalizing w with
    | nil =>
        cases t with
        | atom => exact Or.inl (fun _ _ => rfl)
        | split => exact Or.inr (fun _ _ => rfl)
    | cons c p ih =>
        have e := ih (descend t c)
        cases t <;> exact e

theorem projection_orthogonal (t : OmegaCylinderDatum (succ b) w)
    (p : List (Child (succ b))) (x y : RealVec b) (i : Child b) :
    realProjection t p (realProjection t p x) i = realProjection t p x i ∧
        realProjection t p x i * (y i + -realProjection t p y i) = 𝟘 := by
    rcases projection_cases t p with e | e
    · rw [e, e, zero_mul]
      exact ⟨rfl,rfl⟩
    · rw [e, e, e, add_neg_cancel, mul_zero]
      exact ⟨rfl,rfl⟩

def realResidual (t : OmegaCylinderDatum (succ b) w) : RealBlocks b :=
    fun p x i => realGreen w p x i + -realGreen w p (realProjection t p x) i

theorem inverse_lift (u : Word (Child (succ b))) (p : List (Child (succ b))) (x : Vec b) :
    realGreen u p (liftVec x) = liftVec (inverse u p x) := by
    induction p generalizing u with
    | nil =>
        funext i
        change TreeR.ofQ (inv (R (succ b) (Word.depth u))) * TreeR.ofQ (x i) =
            TreeR.ofQ (inverse u [] x i)
        rw [inverse_scalar, TreeR.ofQ_mul]
    | cons c p ih => exact ih (c::u)

theorem projection_lift (t : OmegaCylinderDatum (succ b) w) (p : List (Child (succ b))) (x : Vec b) :
    realProjection t p (liftVec x) = liftVec (projection t p x) := by
    induction p generalizing w with
    | nil => cases t <;> rfl
    | cons c p ih =>
        have e := ih (descend t c)
        cases t <;> exact e

theorem residual_lift (t : OmegaCylinderDatum (succ b) w) (p : List (Child (succ b))) (x : Vec b) :
    realResidual t p (liftVec x) = liftVec (residual t p x) := by
    funext i
    unfold realResidual
    rw [projection_lift, inverse_lift, inverse_lift]
    unfold liftVec residual
    rw [TreeR.ofQ_add, TreeR.ofQ_neg]

def sumReal : (d : TreeN) → RealVec d → TreeR QStar
    | [], _ => 𝟘
    | a::d, x => sumReal d (fun i => x (Child.incl a i)) + x (Child.last a d)

theorem sum_lift {d : TreeN} (x : Vec d) :
    sumReal d (fun i => TreeR.ofQ (x i)) = TreeR.ofQ (sumC d x) := by
    induction d with
    | nil => rfl
    | cons a d ih =>
        rw [sumReal, sumC_cons, TreeR.ofQ_add, ih (fun i => x (Child.incl a i))]

def realChosen (A : RealVec b → RealVec b) (s : Child b → Bool) : TreeR QStar :=
    sumReal b (fun j => if s j then sumReal b (fun i =>
        A (liftVec (delta j 𝟙)) i * A (liftVec (delta j 𝟙)) i) else 𝟘)

theorem chosen_lift (A : RealVec b → RealVec b) (B : Vec b → Vec b)
    (h : ∀ x, A (liftVec x) = liftVec (B x)) (s : Child b → Bool) :
    realChosen A s = TreeR.ofQ (chosen B s) := by
    unfold chosen realChosen
    rw [← sum_lift]
    apply congrArg (sumReal b)
    funext j
    split
    · rw [h, ← sum_lift]
      apply congrArg (sumReal b)
      funext i
      rw [TreeR.ofQ_mul]
      rfl
    · rfl

def realSubSum : TreeN → RealBlocks b → Mask b → TreeR QStar
    | [], _, _ => 𝟘
    | _::n, A, s => realChosen (A []) (s []) + sumReal (succ b) (fun c =>
        realSubSum n (fun p => A (c::p)) (fun p => s (c::p)))

theorem subSum_lift (n : TreeN) (A : RealBlocks b) (B : Blocks b)
    (h : ∀ p x, A p (liftVec x) = liftVec (B p x)) (s : Mask b) :
    realSubSum n A s = TreeR.ofQ (subSum n B s) := by
    induction n generalizing A B s with
    | nil => rfl
    | cons a n ih =>
        rw [realSubSum, subSum, TreeR.ofQ_add, chosen_lift _ _ (h []), ← sum_lift]
        apply congrArg (_ + ·)
        apply congrArg (sumReal (succ b))
        funext c
        exact ih (fun p => A (c::p)) (fun p => B (c::p)) (fun p => h (c::p)) _

def HasRealHSSquare (A : RealBlocks b) (y : TreeR QStar) : Prop :=
    TreeR.IsLUB (fun x => ∃ (n : TreeN) (s : Mask b), x = realSubSum n A s) y

theorem real_hs_iff (hb : TreeN.PathLT TreeN.zero b)
    (t : OmegaCylinderDatum (succ b) w) (y : TreeR QStar) :
    HasRealHSSquare (realResidual t) y ↔
        y = TreeR.ofQ (factor b * p3crAdaptiveCollision t) := by
    have e : (fun x => ∃ (n : TreeN) (s : Mask b), x = realSubSum n (realResidual t) s) =
        finiteSums (residual t) := by
        funext x
        apply propext
        constructor
        · rintro ⟨n,s,rfl⟩
          exact ⟨n,s,subSum_lift n _ _ (residual_lift t) s⟩
        · rintro ⟨n,s,rfl⟩
          exact ⟨n,s,(subSum_lift n _ _ (residual_lift t) s).symm⟩
    unfold HasRealHSSquare
    rw [e]
    exact hs_iff hb t y

theorem real_hs_optimal (d s : TreeN) (hd : TreeN.PathLT TreeN.zero d) :
    ∃ (B : OmegaCylinderDatum (succ d) []) (h : TreeN),
        balanced h B ∧ splits B = C s ∧
        HasRealHSSquare (realResidual B) (TreeR.ofQ (factor d * p3crAdaptiveCollision B)) ∧
        ∀ T : OmegaCylinderDatum (succ d) [], splits T = C s →
            HasRealHSSquare (realResidual T) (TreeR.ofQ (factor d * p3crAdaptiveCollision T)) ∧
            TreeR.ofQ (factor d * p3crAdaptiveCollision B) ≤
                TreeR.ofQ (factor d * p3crAdaptiveCollision T) := by
    obtain ⟨B,h,hB,hcost,_,hmin⟩ := hs_optimal d s hd
    refine ⟨B,h,hB,hcost,(real_hs_iff hd B _).2 rfl,?_⟩
    intro T hT
    exact ⟨(real_hs_iff hd T _).2 rfl, (hmin T hT).2⟩

end LocalStar.Rootless.AdaptiveHS
