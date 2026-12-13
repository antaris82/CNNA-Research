import Phase3_0154.ExteriorCoordinates
import Phase3_0154.ExteriorTrace
import TreeAnalysis.RationalOrder

open CSR CRing TField TreeR
namespace LocalStar.Rootless
open Energy FTree Ground PolyId

local notation "zQ" => (TreeQ.ofZ : TreeZ → QStar)
local notation "twoZ" => ((𝟙+𝟙) : TreeZ)
local notation "sixZ" => ((twoZ+𝟙)*twoZ)

local notation "twoQ" => ((𝟙+𝟙) : QStar)
local notation "sixQ" => ((twoQ+𝟙)*twoQ)
local notation "halfQ" => (inv twoQ)
local notation "kQ" => r248CEnergy TreeN.zero TreeN.two

theorem ff_six_nat : sixQ = (natCast (TreeN.succ (TreeN.succ (TreeN.succ
    (TreeN.succ (TreeN.succ TreeN.one))))):QStar) := by
    exact of_decide_eq_true (inst := decEqK _ _) rfl

theorem ffSix_ne_zero : sixQ ≠ 𝟘 := by
    rw [ff_six_nat]
    exact TField.natCast_succ_ne_zero _

theorem ff_six_k : sixQ*kQ=𝟙 := by
    rw [p3ex_quaternary_profile_energy, ← ff_six_nat]
    exact mul_inv_cancel' ffSix_ne_zero

private theorem ff_half_two : twoQ*halfQ=𝟙 := by
    have hc : twoQ = (natCast TreeN.two : QStar) := by
        exact of_decide_eq_true (inst := decEqK _ _) rfl
    apply mul_inv_cancel'
    rw [hc]
    exact TField.natCast_succ_ne_zero TreeN.one

theorem ff_ofZ_neg (z : TreeZ) : zQ (-z) = -zQ z := by
    have h : zQ (-z) + zQ z = 𝟘 := by
        rw [← TreeQ.ofZ_add, neg_add_cancel] <;> rfl
    exact add_eq_zero_iff_eq_neg h

private theorem ff_cast_one : zQ 𝟙 = 𝟙 := rfl

private theorem ff_cast_two : zQ twoZ = twoQ := by
    simp only [TreeQ.ofZ_add,ff_cast_one]

theorem ff_cast_six : zQ sixZ = sixQ := by
    simp only [TreeQ.ofZ_mul, TreeQ.ofZ_add, ff_cast_one]

private theorem ff_cast_twelve : zQ (sixZ*twoZ) = sixQ*twoQ := by
    rw [TreeQ.ofZ_mul,ff_cast_six,ff_cast_two]

def ffScale (r : QStar) (x : P3exQ) : P3exQ :=
    let (a,b,c,u,v) := x
    (r*a,r*b,r*c,r*u,r*v)

def ffLift (x : CNNAExterior.X) : P3exQ :=
    let (a,b,c,u,v) := x
    (zQ a,zQ b,zQ c,zQ u,zQ v)

theorem ffScale_one (x : P3exQ) : ffScale 𝟙 x=x := by
    rcases x with ⟨a,b,c,u,v⟩
    simp only [ffScale,one_mul]

theorem ffScale_comp (r s : QStar) (x : P3exQ) :
    ffScale r (ffScale s x) = ffScale (r*s) x := by
    rcases x with ⟨a,b,c,u,v⟩
    simp only [ffScale,mul_assoc]

theorem ffScale_cancel (r : QStar) (hr : r ≠ 𝟘) (x y : P3exQ)
    (h : ffScale r x=ffScale r y) : x=y := by
    rcases x with ⟨a,b,c,u,v⟩
    rcases y with ⟨a',b',c',u',v'⟩
    exact Prod.ext (mul_left_cancel' hr (congrArg (fun z : P3exQ => z.1) h))
      (Prod.ext (mul_left_cancel' hr (congrArg (fun z : P3exQ => z.2.1) h))
      (Prod.ext (mul_left_cancel' hr (congrArg (fun z : P3exQ => z.2.2.1) h))
      (Prod.ext (mul_left_cancel' hr (congrArg (fun z : P3exQ => z.2.2.2.1) h))
      (mul_left_cancel' hr (congrArg (fun z : P3exQ => z.2.2.2.2) h)))))

private theorem ff_cert_A :
    polyCheck ((((PE.one + PE.one) + PE.one) * (PE.one + PE.one)) * (((PE.one + PE.one) * ((PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))) * PE.var TreeN.zero) + (((PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))) * PE.var (TreeN.succ TreeN.two)) * (PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))) * PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))) + ((PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))) * PE.var (TreeN.succ (TreeN.succ TreeN.two))) * (PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))) * (-(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))))) + (-((PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))) * PE.var TreeN.zero))))) (PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))) * ((((((PE.one + PE.one) + PE.one) * (PE.one + PE.one)) * PE.var TreeN.zero) + ((PE.var (TreeN.succ TreeN.two) * ((((PE.one + PE.one) + PE.one) * (PE.one + PE.one)) * PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))) * ((PE.one + PE.one) * PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))) + (-(((PE.var (TreeN.succ (TreeN.succ TreeN.two)) * ((((PE.one + PE.one) + PE.one) * (PE.one + PE.one)) * PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))) * ((PE.one + PE.one) * PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))) = true := by decide +kernel

private theorem ff_alg_A (a u v k h r : QStar) : ((((𝟙 + 𝟙) + 𝟙) * (𝟙 + 𝟙)) * (((𝟙 + 𝟙) * ((r * a) + (((r * u) * (k * h)) + ((r * v) * (k * (-(h))))))) + (-((r * a))))) = (r * ((((((𝟙 + 𝟙) + 𝟙) * (𝟙 + 𝟙)) * a) + ((u * ((((𝟙 + 𝟙) + 𝟙) * (𝟙 + 𝟙)) * k)) * ((𝟙 + 𝟙) * h))) + (-(((v * ((((𝟙 + 𝟙) + 𝟙) * (𝟙 + 𝟙)) * k)) * ((𝟙 + 𝟙) * h)))))) :=
    polyCheck_sound (ρ := lookup [a, 𝟘, 𝟘, u, v, k, h, r]) ff_cert_A

private theorem ff_cert_B :
    polyCheck ((((PE.one + PE.one) + PE.one) * (PE.one + PE.one)) * (((PE.one + PE.one) * ((PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))) * PE.var TreeN.one) + ((PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))) * PE.var (TreeN.succ TreeN.two)) * PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))) + (-((PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))) * PE.var TreeN.one))))) (PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))) * (((((PE.one + PE.one) + PE.one) * (PE.one + PE.one)) * PE.var TreeN.one) + (((PE.one + PE.one) * PE.var (TreeN.succ TreeN.two)) * ((((PE.one + PE.one) + PE.one) * (PE.one + PE.one)) * PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))) = true := by decide +kernel

private theorem ff_alg_B (b u k r : QStar) : ((((𝟙 + 𝟙) + 𝟙) * (𝟙 + 𝟙)) * (((𝟙 + 𝟙) * ((r * b) + ((r * u) * k))) + (-((r * b))))) = (r * (((((𝟙 + 𝟙) + 𝟙) * (𝟙 + 𝟙)) * b) + (((𝟙 + 𝟙) * u) * ((((𝟙 + 𝟙) + 𝟙) * (𝟙 + 𝟙)) * k)))) :=
    polyCheck_sound (ρ := lookup [𝟘, b, 𝟘, u, 𝟘, k, 𝟘, r]) ff_cert_B

private theorem ff_cert_C :
    polyCheck ((((PE.one + PE.one) + PE.one) * (PE.one + PE.one)) * (((PE.one + PE.one) * ((PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))) * PE.var TreeN.two) + ((PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))) * PE.var (TreeN.succ (TreeN.succ TreeN.two))) * PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))) + (-((PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))) * PE.var TreeN.two))))) (PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))) * (((((PE.one + PE.one) + PE.one) * (PE.one + PE.one)) * PE.var TreeN.two) + (((PE.one + PE.one) * PE.var (TreeN.succ (TreeN.succ TreeN.two))) * ((((PE.one + PE.one) + PE.one) * (PE.one + PE.one)) * PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))) = true := by decide +kernel

private theorem ff_alg_C (c v k r : QStar) : ((((𝟙 + 𝟙) + 𝟙) * (𝟙 + 𝟙)) * (((𝟙 + 𝟙) * ((r * c) + ((r * v) * k))) + (-((r * c))))) = (r * (((((𝟙 + 𝟙) + 𝟙) * (𝟙 + 𝟙)) * c) + (((𝟙 + 𝟙) * v) * ((((𝟙 + 𝟙) + 𝟙) * (𝟙 + 𝟙)) * k)))) :=
    polyCheck_sound (ρ := lookup [𝟘, 𝟘, c, 𝟘, v, k, 𝟘, r]) ff_cert_C

private theorem ff_cert_L :
    polyCheck ((((PE.one + PE.one) + PE.one) * (PE.one + PE.one)) * (((PE.one + PE.one) * (((PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))) * PE.var TreeN.zero) * PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))) + ((PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))) * PE.var TreeN.one) + (PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))) * PE.var (TreeN.succ TreeN.two))))) + (-((PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))) * PE.var (TreeN.succ TreeN.two)))))) (PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))) * (((((((PE.one + PE.one) + PE.one) * (PE.one + PE.one)) * PE.var TreeN.zero) * ((PE.one + PE.one) * PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))) + (((((PE.one + PE.one) + PE.one) * (PE.one + PE.one)) * (PE.one + PE.one)) * PE.var TreeN.one)) + ((((PE.one + PE.one) + PE.one) * (PE.one + PE.one)) * PE.var (TreeN.succ TreeN.two)))) = true := by decide +kernel

private theorem ff_alg_L (a b u h r : QStar) : ((((𝟙 + 𝟙) + 𝟙) * (𝟙 + 𝟙)) * (((𝟙 + 𝟙) * (((r * a) * h) + ((r * b) + (r * u)))) + (-((r * u))))) = (r * (((((((𝟙 + 𝟙) + 𝟙) * (𝟙 + 𝟙)) * a) * ((𝟙 + 𝟙) * h)) + (((((𝟙 + 𝟙) + 𝟙) * (𝟙 + 𝟙)) * (𝟙 + 𝟙)) * b)) + ((((𝟙 + 𝟙) + 𝟙) * (𝟙 + 𝟙)) * u))) :=
    polyCheck_sound (ρ := lookup [a, b, 𝟘, u, 𝟘, 𝟘, h, r]) ff_cert_L

private theorem ff_cert_R :
    polyCheck ((((PE.one + PE.one) + PE.one) * (PE.one + PE.one)) * (((PE.one + PE.one) * (((PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))) * PE.var TreeN.zero) * (-(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))) + ((PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))) * PE.var TreeN.two) + (PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))) * PE.var (TreeN.succ (TreeN.succ TreeN.two)))))) + (-((PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))) * PE.var (TreeN.succ (TreeN.succ TreeN.two))))))) (PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))) * (((-((((((PE.one + PE.one) + PE.one) * (PE.one + PE.one)) * PE.var TreeN.zero) * ((PE.one + PE.one) * PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))) + (((((PE.one + PE.one) + PE.one) * (PE.one + PE.one)) * (PE.one + PE.one)) * PE.var TreeN.two)) + ((((PE.one + PE.one) + PE.one) * (PE.one + PE.one)) * PE.var (TreeN.succ (TreeN.succ TreeN.two))))) = true := by decide +kernel

private theorem ff_alg_R (a c v h r : QStar) : ((((𝟙 + 𝟙) + 𝟙) * (𝟙 + 𝟙)) * (((𝟙 + 𝟙) * (((r * a) * (-(h))) + ((r * c) + (r * v)))) + (-((r * v))))) = (r * (((-((((((𝟙 + 𝟙) + 𝟙) * (𝟙 + 𝟙)) * a) * ((𝟙 + 𝟙) * h)))) + (((((𝟙 + 𝟙) + 𝟙) * (𝟙 + 𝟙)) * (𝟙 + 𝟙)) * c)) + ((((𝟙 + 𝟙) + 𝟙) * (𝟙 + 𝟙)) * v))) :=
    polyCheck_sound (ρ := lookup [a, 𝟘, c, 𝟘, v, 𝟘, h, r]) ff_cert_R


private theorem ff_neg_move (a r : QStar) : sixQ * -(r*a) = r * -(sixQ*a) := by
    rw [mul_neg,mul_neg,mul_left_comm sixQ r]

theorem ff_step_scaled (r : QStar) (x : CNNAExterior.X) (g : CNNAExterior.Letter) :
    ffScale sixQ (p3exStepQ (ffScale r (ffLift x)) g) =
      ffScale r (ffLift (CNNAExterior.step x g)) := by
    rcases x with ⟨a,b,c,u,v⟩
    cases g with
    | base =>
        simp only [ffScale,ffLift,p3exStepQ,CNNAExterior.step,TreeQ.ofZ_add,TreeQ.ofZ_mul,ff_ofZ_neg,
            ff_cast_one,ff_neg_move]
        rw [ff_alg_A (zQ a) (zQ u) (zQ v) kQ halfQ r, ff_alg_B (zQ b) (zQ u) kQ r, ff_alg_C (zQ c) (zQ v) kQ r, ff_half_two, ff_six_k, mul_one] <;> simp only [mul_one, add_assoc]
    | childL =>
        simp only [ffScale,ffLift,p3exStepQ,CNNAExterior.step,TreeQ.ofZ_add,TreeQ.ofZ_mul,ff_ofZ_neg,
            ff_cast_one,ff_neg_move]
        rw [ff_alg_B (zQ b) (zQ u) kQ r, ff_six_k, mul_one] <;> simp only [neg_mul]
    | childR =>
        simp only [ffScale,ffLift,p3exStepQ,CNNAExterior.step,TreeQ.ofZ_add,TreeQ.ofZ_mul,ff_ofZ_neg,
            ff_cast_one,ff_neg_move]
        rw [ff_alg_C (zQ c) (zQ v) kQ r, ff_six_k, mul_one] <;> simp only [neg_mul]
    | outerL =>
        simp only [ffScale,ffLift,p3exStepQ,CNNAExterior.step,TreeQ.ofZ_add,TreeQ.ofZ_mul,ff_ofZ_neg,
            ff_cast_one,ff_neg_move]
        rw [ff_alg_L (zQ a) (zQ b) (zQ u) halfQ r, ff_half_two, mul_one] <;> simp only [neg_mul]
    | outerR =>
        simp only [ffScale,ffLift,p3exStepQ,CNNAExterior.step,TreeQ.ofZ_add,TreeQ.ofZ_mul,ff_ofZ_neg,
            ff_cast_one,ff_neg_move]
        rw [ff_alg_R (zQ a) (zQ c) (zQ v) halfQ r, ff_half_two, mul_one] <;> simp only [neg_mul]

theorem ff_step_embed (x : CNNAExterior.X) (g : CNNAExterior.Letter) :
    ffScale sixQ (p3exStepQ (ffLift x) g) = ffLift (CNNAExterior.step x g) := by
    have h := ff_step_scaled (𝟙 : QStar) x g
    rw [ffScale_one,ffScale_one] at h
    exact h

theorem ff_lift_scale (r : TreeZ) (x : CNNAExterior.X) :
    ffLift (CNNAExterior.scaleZ r x) = ffScale (zQ r) (ffLift x) := by
    rcases x with ⟨a,b,c,u,v⟩
    simp only [CNNAExterior.scaleZ,ffLift,ffScale,TreeQ.ofZ_mul]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ffScale_cancel
#print axioms LocalStar.Rootless.ffScale_comp
#print axioms LocalStar.Rootless.ffScale_one
#print axioms LocalStar.Rootless.ffSix_ne_zero
#print axioms LocalStar.Rootless.ff_cast_six
#print axioms LocalStar.Rootless.ff_lift_scale
#print axioms LocalStar.Rootless.ff_ofZ_neg
#print axioms LocalStar.Rootless.ff_step_embed
#print axioms LocalStar.Rootless.ff_step_scaled

#print axioms LocalStar.Rootless.ff_six_k
#print axioms LocalStar.Rootless.ff_six_nat
