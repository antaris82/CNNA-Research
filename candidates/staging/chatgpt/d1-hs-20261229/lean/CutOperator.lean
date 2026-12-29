import Phase3_0094.HaarCoordinateTrace
import Phase3_0094.AdaptiveGreenBudget

open CSR CRing TField TOField LocalStar ListOps FinSum

namespace LocalStar.Rootless.AdaptiveHS

open TreeN (succ)
local notation "C" => (natCast : TreeN → QStar)
local notation "W" => omegaSectorCylinderWeight
local notation "R" => omegaHaarEnergyRate

set_option warningAsError true

variable {b : TreeN} {w : Word (Child (succ b))}

abbrev Vec (d : TreeN) := Child d → QStar
abbrev Blocks (d : TreeN) := List (Child (succ d)) → Vec d → Vec d

def descend (t : OmegaCylinderDatum (succ b) w) (c : Child (succ b)) :
    OmegaCylinderDatum (succ b) (c::w) :=
    match t with
    | .atom u a => .atom (c::u) a
    | .split _ f => f c

def selectBlock (t : OmegaCylinderDatum (succ b) w) (x : Vec b) : Vec b :=
    match t with
    | .atom _ _ => fun _ => 𝟘
    | .split _ _ => x

def projection : {u : Word (Child (succ b))} → OmegaCylinderDatum (succ b) u → Blocks b
    | _, t, [] => selectBlock t
    | _, t, c::p => projection (descend t c) p

def inverse (u : Word (Child (succ b))) : Blocks b
    | [] => fun x i => sumC b (fun j => p3crHaarBlockInverseMatrix b u i j * x j)
    | c::p => inverse (c::u) p

def residual (t : OmegaCylinderDatum (succ b) w) : Blocks b :=
    fun p x i => inverse w p x i + -inverse w p (projection t p x) i

theorem projection_idem (t : OmegaCylinderDatum (succ b) w)
    (p : List (Child (succ b))) (x : Vec b) :
    projection t p (projection t p x) = projection t p x := by
    induction p generalizing w with
    | nil => cases t <;> rfl
    | cons c p ih => exact ih (descend t c)

theorem projection_symmetric (t : OmegaCylinderDatum (succ b) w)
    (p : List (Child (succ b))) (x y : Vec b) :
    sumC b (fun i => projection t p x i * y i) =
        sumC b (fun i => x i * projection t p y i) := by
    induction p generalizing w with
    | nil =>
        cases t with
        | split => rfl
        | atom =>
            apply sumC_congr
            intro i
            change 𝟘 * y i = x i * 𝟘
            rw [zero_mul, mul_zero]
    | cons c p ih => exact ih (descend t c)

theorem inverse_scalar (u : Word (Child (succ b))) (x : Vec b) (i : Child b) :
    inverse u [] x i = inv (R (succ b) (Word.depth u)) * x i := by
    change sumC b (fun j => p3crHaarBlockInverseMatrix b u i j * x j) = _
    rw [sumC_congr (g := fun j => inv (R (succ b) (Word.depth u)) *
        (delta i 𝟙 j * x j)) (fun j => by
            rw [p3cr_haar_block_inverse_entry, mul_assoc]), sumC_mul_left, sumC_delta_mul]

theorem below (t : OmegaCylinderDatum (succ b) w) (c : Child (succ b)) :
    (fun p => residual t (c::p)) = residual (descend t c) := by
    rfl

theorem atom_action (a : QStar) (x : Vec b) (i : Child b) :
    residual (.atom w a) [] x i = inv (R (succ b) (Word.depth w)) * x i := by
    unfold residual
    rw [inverse_scalar, inverse_scalar]
    change _ + -(_ * (𝟘 : QStar)) = _
    rw [mul_zero, neg_zero, add_zero]

theorem split_action (f : (c : Child (succ b)) → OmegaCylinderDatum (succ b) (c::w))
    (x : Vec b) (i : Child b) : residual (.split w f) [] x i = 𝟘 := by
    exact add_neg_cancel (inverse w [] x i)

def columnSum (A : Vec b → Vec b) : QStar :=
    sumC b (fun j => sumC b (fun i => A (delta j 𝟙) i * A (delta j 𝟙) i))

theorem scalar_columns (A : Vec b → Vec b) (r : QStar)
    (h : ∀ x i, A x i = r * x i) : columnSum A = C b * (r*r) := by
    unfold columnSum
    refine (sumC_congr (g := fun _ => r*r) ?_).trans (LocalStar.sumC_const b (r*r))
    intro j
    rw [sumC_congr (g := fun i => (r*r) * (delta j 𝟙 i * delta j 𝟙 i)) (fun i => by
        rw [h, mul_mul_mul_comm]), sumC_mul_left, sumC_delta_mul j (delta j 𝟙),
        delta_self, mul_one]

theorem split_columns (f : (c : Child (succ b)) → OmegaCylinderDatum (succ b) (c::w)) :
    columnSum (residual (.split w f) []) = 𝟘 := by
    rw [scalar_columns _ 𝟘 (fun x i => by rw [split_action, zero_mul]), zero_mul, mul_zero]

def sectionSum : TreeN → Blocks b → QStar
    | [], _ => 𝟘
    | _::n, A => columnSum (A []) +
        sumC (succ b) (fun c => sectionSum n (fun p => A (c::p)))

theorem section_step (t : OmegaCylinderDatum (succ b) w) (n : TreeN) :
    sectionSum (succ n) (residual t) =
        columnSum (residual t []) + sumC (succ b) (fun c =>
            sectionSum n (residual (descend t c))) := by
    rfl

end LocalStar.Rootless.AdaptiveHS
