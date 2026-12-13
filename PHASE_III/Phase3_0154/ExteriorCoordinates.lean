import Phase3_0154.ExteriorCutBank
import Phase3_0154.ExteriorLetters

open CSR CRing TreeR TField ListOps
namespace LocalStar.Rootless
open Energy FTree Ground PolyId


local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "R" => omegaHaarCompletion_reflection
local notation "ip" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "A" => omegaHaarCompletion_add
local notation "G" => omegaHaarCompletion_neg
local notation "b₀" => TreeN.zero
local notation "c₀" => p3daBinaryChild
local notation "c₁" => cnnaBinaryOne
local notation "q4" => TreeN.two
local notation "e" => p3daBinaryMode
local notation "qL" => fun o => r249Deep o b₀ q4 [c₀,c₀]
local notation "qR" => fun o => r249Deep o b₀ q4 [c₀,c₁]
local notation "sL" => fun o => r249Deep o b₀ b₀ [c₀]
local notation "sR" => fun o => r249Deep o b₀ b₀ [c₁]
local notation "L" => fun o => r249Profile o b₀ q4 (TreeN.zero_le _) [c₀,c₀]
local notation "U" => fun o => r249Profile o b₀ q4 (TreeN.zero_le _) [c₀,c₁]
local notation "halfQ" => (inv (𝟙+𝟙) : QStar)
local notation "kQ" => r248CEnergy b₀ q4

abbrev P3exQ := QStar × QStar × QStar × QStar × QStar

def p3exEvalQ (o : N) (s : P3exQ) : H o :=
    let (a,b,c,u,t) := s
    A o (S o (TreeR.ofQ a) (e o [])) (A o (S o (TreeR.ofQ b) (e o [c₀])) (A o (S o (TreeR.ofQ c) (e o [c₁])) (A o (S o (TreeR.ofQ u) (L o)) (S o (TreeR.ofQ t) (U o)))))

def p3exStepQ (s : P3exQ) (g : CNNAExterior.Letter) : P3exQ :=
    let (a,b,c,u,t) := s
    match g with
    | .base => ((((𝟙 + 𝟙) * (a + ((u * (kQ * halfQ)) + (t * (kQ * (-(halfQ))))))) + (-(a))), (((𝟙 + 𝟙) * (b + (u * kQ))) + (-(b))), (((𝟙 + 𝟙) * (c + (t * kQ))) + (-(c))), (-(u)), (-(t)))
    | .childL => ((-(a)), (((𝟙 + 𝟙) * (b + (u * kQ))) + (-(b))), (-(c)), (-(u)), (-(t)))
    | .childR => ((-(a)), (-(b)), (((𝟙 + 𝟙) * (c + (t * kQ))) + (-(c))), (-(u)), (-(t)))
    | .outerL => ((-(a)), (-(b)), (-(c)), (((𝟙 + 𝟙) * ((a * halfQ) + (b + u))) + (-(u))), (-(t)))
    | .outerR => ((-(a)), (-(b)), (-(c)), (-(u)), (((𝟙 + 𝟙) * ((a * (-(halfQ))) + (c + t))) + (-(t))))

private theorem p3ex_cert_base :
    polyCheck
      ((((PE.one + PE.one) * ((PE.var TreeN.zero * PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))) + ((PE.var TreeN.one * PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))) + ((PE.var TreeN.two * PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))) + ((PE.var (TreeN.succ TreeN.two) * (((PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))) * PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))) * PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))) + (PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))) * PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))) + (PE.var (TreeN.succ (TreeN.succ TreeN.two)) * (((PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))) * (-(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))))) * PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))) + (PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))) * PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))))))) + (-(((PE.var TreeN.zero * PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))) + ((PE.var TreeN.one * PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))) + ((PE.var TreeN.two * PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))) + ((PE.var (TreeN.succ TreeN.two) * PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))) + (PE.var (TreeN.succ (TreeN.succ TreeN.two)) * PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))))))))))
      ((((((PE.one + PE.one) * (PE.var TreeN.zero + ((PE.var (TreeN.succ TreeN.two) * (PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))) * PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))))) + (PE.var (TreeN.succ (TreeN.succ TreeN.two)) * (PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))) * (-(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))))))))) + (-(PE.var TreeN.zero))) * PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))) + (((((PE.one + PE.one) * (PE.var TreeN.one + (PE.var (TreeN.succ TreeN.two) * PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))))) + (-(PE.var TreeN.one))) * PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))) + (((((PE.one + PE.one) * (PE.var TreeN.two + (PE.var (TreeN.succ (TreeN.succ TreeN.two)) * PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))))) + (-(PE.var TreeN.two))) * PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))) + (((-(PE.var (TreeN.succ TreeN.two))) * PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))) + ((-(PE.var (TreeN.succ (TreeN.succ TreeN.two)))) * PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))))))) = true := by decide +kernel

theorem p3ex_alg_base (a b c u t v w x y z k h : TreeR QStar) :
    (((𝟙 + 𝟙) * ((a * v) + ((b * w) + ((c * x) + ((u * (((k * h) * v) + (k * w))) + (t * (((k * (-(h))) * v) + (k * x)))))))) + (-(((a * v) + ((b * w) + ((c * x) + ((u * y) + (t * z)))))))) = (((((𝟙 + 𝟙) * (a + ((u * (k * h)) + (t * (k * (-(h))))))) + (-(a))) * v) + (((((𝟙 + 𝟙) * (b + (u * k))) + (-(b))) * w) + (((((𝟙 + 𝟙) * (c + (t * k))) + (-(c))) * x) + (((-(u)) * y) + ((-(t)) * z))))) :=
    polyCheck_sound (ρ := lookup [a ,b ,c ,u ,t ,v ,w ,x ,y ,z ,k ,h]) p3ex_cert_base

private theorem p3ex_cert_childL :
    polyCheck
      ((((PE.one + PE.one) * ((PE.var TreeN.zero * PE.zero) + ((PE.var TreeN.one * PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))) + ((PE.var TreeN.two * PE.zero) + ((PE.var (TreeN.succ TreeN.two) * (PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))) * PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))) + (PE.var (TreeN.succ (TreeN.succ TreeN.two)) * PE.zero)))))) + (-(((PE.var TreeN.zero * PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))) + ((PE.var TreeN.one * PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))) + ((PE.var TreeN.two * PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))) + ((PE.var (TreeN.succ TreeN.two) * PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))) + (PE.var (TreeN.succ (TreeN.succ TreeN.two)) * PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))))))))))
      ((((-(PE.var TreeN.zero)) * PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))) + (((((PE.one + PE.one) * (PE.var TreeN.one + (PE.var (TreeN.succ TreeN.two) * PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))))) + (-(PE.var TreeN.one))) * PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))) + (((-(PE.var TreeN.two)) * PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))) + (((-(PE.var (TreeN.succ TreeN.two))) * PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))) + ((-(PE.var (TreeN.succ (TreeN.succ TreeN.two)))) * PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))))))) = true := by decide +kernel

theorem p3ex_alg_childL (a b c u t v w x y z k h : TreeR QStar) :
    (((𝟙 + 𝟙) * ((a * 𝟘) + ((b * w) + ((c * 𝟘) + ((u * (k * w)) + (t * 𝟘)))))) + (-(((a * v) + ((b * w) + ((c * x) + ((u * y) + (t * z)))))))) = (((-(a)) * v) + (((((𝟙 + 𝟙) * (b + (u * k))) + (-(b))) * w) + (((-(c)) * x) + (((-(u)) * y) + ((-(t)) * z))))) :=
    polyCheck_sound (ρ := lookup [a ,b ,c ,u ,t ,v ,w ,x ,y ,z ,k ,h]) p3ex_cert_childL

private theorem p3ex_cert_childR :
    polyCheck
      ((((PE.one + PE.one) * ((PE.var TreeN.zero * PE.zero) + ((PE.var TreeN.one * PE.zero) + ((PE.var TreeN.two * PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))) + ((PE.var (TreeN.succ TreeN.two) * PE.zero) + (PE.var (TreeN.succ (TreeN.succ TreeN.two)) * (PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))) * PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))))) + (-(((PE.var TreeN.zero * PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))) + ((PE.var TreeN.one * PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))) + ((PE.var TreeN.two * PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))) + ((PE.var (TreeN.succ TreeN.two) * PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))) + (PE.var (TreeN.succ (TreeN.succ TreeN.two)) * PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))))))))))
      ((((-(PE.var TreeN.zero)) * PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))) + (((-(PE.var TreeN.one)) * PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))) + (((((PE.one + PE.one) * (PE.var TreeN.two + (PE.var (TreeN.succ (TreeN.succ TreeN.two)) * PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))))) + (-(PE.var TreeN.two))) * PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))) + (((-(PE.var (TreeN.succ TreeN.two))) * PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))) + ((-(PE.var (TreeN.succ (TreeN.succ TreeN.two)))) * PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))))))) = true := by decide +kernel

theorem p3ex_alg_childR (a b c u t v w x y z k h : TreeR QStar) :
    (((𝟙 + 𝟙) * ((a * 𝟘) + ((b * 𝟘) + ((c * x) + ((u * 𝟘) + (t * (k * x))))))) + (-(((a * v) + ((b * w) + ((c * x) + ((u * y) + (t * z)))))))) = (((-(a)) * v) + (((-(b)) * w) + (((((𝟙 + 𝟙) * (c + (t * k))) + (-(c))) * x) + (((-(u)) * y) + ((-(t)) * z))))) :=
    polyCheck_sound (ρ := lookup [a ,b ,c ,u ,t ,v ,w ,x ,y ,z ,k ,h]) p3ex_cert_childR

private theorem p3ex_cert_outerL :
    polyCheck
      ((((PE.one + PE.one) * ((PE.var TreeN.zero * (PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))) * PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))) + ((PE.var TreeN.one * PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))) + ((PE.var TreeN.two * PE.zero) + ((PE.var (TreeN.succ TreeN.two) * PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))) + (PE.var (TreeN.succ (TreeN.succ TreeN.two)) * PE.zero)))))) + (-(((PE.var TreeN.zero * PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))) + ((PE.var TreeN.one * PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))) + ((PE.var TreeN.two * PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))) + ((PE.var (TreeN.succ TreeN.two) * PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))) + (PE.var (TreeN.succ (TreeN.succ TreeN.two)) * PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))))))))))
      ((((-(PE.var TreeN.zero)) * PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))) + (((-(PE.var TreeN.one)) * PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))) + (((-(PE.var TreeN.two)) * PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))) + (((((PE.one + PE.one) * ((PE.var TreeN.zero * PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))) + (PE.var TreeN.one + PE.var (TreeN.succ TreeN.two)))) + (-(PE.var (TreeN.succ TreeN.two)))) * PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))) + ((-(PE.var (TreeN.succ (TreeN.succ TreeN.two)))) * PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))))))) = true := by decide +kernel

theorem p3ex_alg_outerL (a b c u t v w x y z k h : TreeR QStar) :
    (((𝟙 + 𝟙) * ((a * (h * y)) + ((b * y) + ((c * 𝟘) + ((u * y) + (t * 𝟘)))))) + (-(((a * v) + ((b * w) + ((c * x) + ((u * y) + (t * z)))))))) = (((-(a)) * v) + (((-(b)) * w) + (((-(c)) * x) + (((((𝟙 + 𝟙) * ((a * h) + (b + u))) + (-(u))) * y) + ((-(t)) * z))))) :=
    polyCheck_sound (ρ := lookup [a ,b ,c ,u ,t ,v ,w ,x ,y ,z ,k ,h]) p3ex_cert_outerL

private theorem p3ex_cert_outerR :
    polyCheck
      ((((PE.one + PE.one) * ((PE.var TreeN.zero * ((-(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))))) * PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))) + ((PE.var TreeN.one * PE.zero) + ((PE.var TreeN.two * PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))) + ((PE.var (TreeN.succ TreeN.two) * PE.zero) + (PE.var (TreeN.succ (TreeN.succ TreeN.two)) * PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))))))) + (-(((PE.var TreeN.zero * PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))) + ((PE.var TreeN.one * PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))) + ((PE.var TreeN.two * PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))) + ((PE.var (TreeN.succ TreeN.two) * PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))) + (PE.var (TreeN.succ (TreeN.succ TreeN.two)) * PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))))))))))
      ((((-(PE.var TreeN.zero)) * PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))) + (((-(PE.var TreeN.one)) * PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))) + (((-(PE.var TreeN.two)) * PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))) + (((-(PE.var (TreeN.succ TreeN.two))) * PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))) + ((((PE.one + PE.one) * ((PE.var TreeN.zero * (-(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))))) + (PE.var TreeN.two + PE.var (TreeN.succ (TreeN.succ TreeN.two))))) + (-(PE.var (TreeN.succ (TreeN.succ TreeN.two))))) * PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))))))) = true := by decide +kernel

theorem p3ex_alg_outerR (a b c u t v w x y z k h : TreeR QStar) :
    (((𝟙 + 𝟙) * ((a * ((-(h)) * z)) + ((b * 𝟘) + ((c * z) + ((u * 𝟘) + (t * z)))))) + (-(((a * v) + ((b * w) + ((c * x) + ((u * y) + (t * z)))))))) = (((-(a)) * v) + (((-(b)) * w) + (((-(c)) * x) + (((-(u)) * y) + ((((𝟙 + 𝟙) * ((a * (-(h))) + (c + t))) + (-(t))) * z))))) :=
    polyCheck_sound (ρ := lookup [a ,b ,c ,u ,t ,v ,w ,x ,y ,z ,k ,h]) p3ex_cert_outerR

def p3exCut (o : N) : CNNAExterior.Letter → OmegaHaarAnchorIndex
    | .base => r249Base o b₀
    | .childL => sL o
    | .childR => sR o
    | .outerL => qL o
    | .outerR => qR o


end LocalStar.Rootless


#print axioms LocalStar.Rootless.p3ex_alg_base
#print axioms LocalStar.Rootless.p3ex_alg_childL
#print axioms LocalStar.Rootless.p3ex_alg_childR
#print axioms LocalStar.Rootless.p3ex_alg_outerL
#print axioms LocalStar.Rootless.p3ex_alg_outerR
