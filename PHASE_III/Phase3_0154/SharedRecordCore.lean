import Phase3_0154.FirstRecordLocal
import Phase3_0154.ExteriorFixedScale

open CSR CRing TField TreeR ListOps
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "S" => omegaHaarCompletion_scale
local notation "e" => p3daBinaryMode
local notation "c₀" => p3daBinaryChild
local notation "c₁" => cnnaBinaryOne
local notation "kQ" => r248CEnergy TreeN.zero TreeN.two
local notation "sixQ" => (((𝟙+𝟙)+𝟙)*(𝟙+𝟙) : QStar)

def ffSharedWord : List CNNAExterior.Letter :=
    [.outerL,.outerR,.base]

def ffSharedCut (o : N) (b : Bool) : OmegaHaarAnchorIndex :=
    if b then ffFirstCut o else p3exCut o .childL

def ffSharedMode (o : N) (b : Bool) : H o :=
    e o [if b then c₁ else c₀]

def ffSharedReadQ (b : Bool) (s : P3exQ) : QStar :=
    if b then ffFirstReadQ s else s.2.1 + s.2.2.2.1 * kQ

theorem ff_shared_projection (o : N) (b : Bool) (s : P3exQ) :
    P o (ffSharedCut o b) (p3exEvalQ o s) =
      S o (TreeR.ofQ (ffSharedReadQ b s)) (ffSharedMode o b) := by
    cases b
    · obtain ⟨a,b,c,u,v⟩ := s
      obtain ⟨hl,hr,_,_⟩ := p3ex_subcut_profiles o
      have hn : c₀ ≠ c₁ := by intro h; cases congrArg Child.idx h
      change P o (r249Deep o TreeN.zero TreeN.zero [c₀]) (p3exEvalQ o (a,b,c,u,v)) =
        S o (TreeR.ofQ (b+u*kQ)) (e o [c₀])
      simp only [p3exEvalQ,omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
          p3ex_binary_subcut_root_zero,p3ex_binary_subcut_other_child o c₀ c₁ hn,
          p3ex_binary_subcut_child_fixed,hl,hr,omegaHaarCompletion_scale_zeroVector,
          omegaHaarCompletion_zero_add,omegaHaarCompletion_add_zero,
          omegaHaarCompletion_scale_mul,← TreeR.ofQ_mul]
      rw [← omegaHaarCompletion_scale_add_scalar,← TreeR.ofQ_add]
    · exact ff_first_project_eval o s

def ffSharedProbe (o : N) (b : Bool) (gs : List CNNAExterior.Letter) (x : CNNAExterior.X) : H o :=
    P o (ffSharedCut o b) (p3exActualWord o gs (p3exEvalQ o (ffLift x)))

def ffSharedCoordinate (b : Bool) (gs : List CNNAExterior.Letter) (x : CNNAExterior.X) : QStar :=
    ffSharedReadQ b (gs.foldl p3exStepQ (ffLift x))

local notation "sixZ" => ((((𝟙+𝟙)+𝟙)*(𝟙+𝟙)) : TreeZ)
local notation "nineZ" => (TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))
local notation "nineQ" => ((TreeQ.ofZ nineZ) : QStar)
local notation "zQ" => (TreeQ.ofZ : TreeZ → QStar)

def ffSharedNumerator (b : Bool) (x : CNNAExterior.X) : TreeZ :=
    let (_,l,r,u,v) := x
    if b then sixZ*r+v else sixZ*l+u

theorem ff_shared_scalar_native (o : N) (b : Bool) (gs : List CNNAExterior.Letter) (x : CNNAExterior.X) :
    ffSharedProbe o b gs x = S o (TreeR.ofQ (ffSharedCoordinate b gs x)) (ffSharedMode o b) := by
    unfold ffSharedProbe ffSharedCoordinate
    rw [p3ex_actual_fold,ff_shared_projection]

theorem ff_shared_k_inv : kQ = inv sixQ := by
    rw [p3ex_quaternary_profile_energy,← ff_six_nat]

theorem ff_shared_scale_read (b : Bool) (s : P3exQ) (d : QStar) :
    d * ffSharedReadQ b s = ffSharedReadQ b (ffScale d s) := by
    obtain ⟨a,c,f,u,v⟩ := s
    cases b
    · change d*(c+u*kQ) = d*c+(d*u)*kQ
      rw [left_distrib,mul_assoc]
    · change d*(f+v*kQ) = d*f+(d*v)*kQ
      rw [left_distrib,mul_assoc]

theorem ff_shared_integer_cast (b : Bool) (x : CNNAExterior.X) :
    sixQ * ffSharedReadQ b (ffLift x) = zQ (ffSharedNumerator b x) := by
    obtain ⟨a,c,f,u,v⟩ := x
    cases b
    · change sixQ*(zQ c+zQ u*kQ) = zQ (sixZ*c+u)
      rw [left_distrib,mul_left_comm sixQ (zQ u),ff_six_k,mul_one,TreeQ.ofZ_add,TreeQ.ofZ_mul,ff_cast_six]
    · change sixQ*(zQ f+zQ v*kQ) = zQ (sixZ*f+v)
      rw [left_distrib,mul_left_comm sixQ (zQ v),ff_six_k,mul_one,TreeQ.ofZ_add,TreeQ.ofZ_mul,ff_cast_six]

theorem ff_shared_read_scaled (b : Bool) (s : P3exQ) (d : QStar) (x : CNNAExterior.X)
    (h : ffScale d s = ffLift x) :
    sixQ * (d * ffSharedReadQ b s) = zQ (ffSharedNumerator b x) := by
    rw [ff_shared_scale_read,h]
    exact ff_shared_integer_cast b x

def ffSharedDen : QStar := sixQ*nineQ

theorem ff_shared_den_ne_zero : ffSharedDen ≠ 𝟘 := mul_ne_zero' ffSix_ne_zero ff_nine_ne_zero

theorem ff_shared_unscale (q : QStar) (k : TreeZ)
    (h : sixQ * (nineQ*q) = zQ k) : q = zQ k*inv ffSharedDen := by
    apply mul_left_cancel' ff_shared_den_ne_zero
    calc
      ffSharedDen*q = sixQ*(nineQ*q) := mul_assoc _ _ _
      _ = zQ k := h
      _ = ffSharedDen*(zQ k*inv ffSharedDen) := by
          rw [mul_left_comm ffSharedDen (zQ k),mul_inv_cancel' ff_shared_den_ne_zero,mul_one]

theorem ff_shared_unscale_zero (q : QStar) (h : sixQ*(nineQ*q) = 𝟘) : q = 𝟘 := by
    exact eq_zero_of_mul_eq_zero_left ff_nine_ne_zero
        (eq_zero_of_mul_eq_zero_left ffSix_ne_zero h)

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_shared_scalar_native
#print axioms LocalStar.Rootless.ff_shared_projection
#print axioms LocalStar.Rootless.ff_shared_k_inv
#print axioms LocalStar.Rootless.ff_shared_scale_read
#print axioms LocalStar.Rootless.ff_shared_integer_cast
#print axioms LocalStar.Rootless.ff_shared_read_scaled
#print axioms LocalStar.Rootless.ff_shared_den_ne_zero
#print axioms LocalStar.Rootless.ff_shared_unscale
#print axioms LocalStar.Rootless.ff_shared_unscale_zero
