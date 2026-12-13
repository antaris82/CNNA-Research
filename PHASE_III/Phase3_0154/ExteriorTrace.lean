import Phase3_0154.ExteriorLetters

open CSR CRing
namespace CNNAExterior

abbrev X := TreeZ × TreeZ × TreeZ × TreeZ × TreeZ

local notation "twoZ" => ((𝟙+𝟙) : TreeZ)
local notation "sixZ" => ((twoZ+𝟙)*twoZ)

def step (x : X) (g : Letter) : X :=
    let (a,b,c,u,v) := x
    match g with
    | .base   => (sixZ*a+u+ -v,sixZ*b+twoZ*u,sixZ*c+twoZ*v,-(sixZ*u),-(sixZ*v))
    | .childL => (-(sixZ*a),sixZ*b+twoZ*u,-(sixZ*c),-(sixZ*u),-(sixZ*v))
    | .childR => (-(sixZ*a),-(sixZ*b),sixZ*c+twoZ*v,-(sixZ*u),-(sixZ*v))
    | .outerL => (-(sixZ*a),-(sixZ*b),-(sixZ*c),sixZ*a+(sixZ*twoZ)*b+sixZ*u,-(sixZ*v))
    | .outerR => (-(sixZ*a),-(sixZ*b),-(sixZ*c),-(sixZ*u),-(sixZ*a)+(sixZ*twoZ)*c+sixZ*v)

def scaleZ (r : TreeZ) (x : X) : X :=
    let (a,b,c,u,v) := x
    (r*a,r*b,r*c,r*u,r*v)

inductive TraceOK : X → List (Letter × X) → X → Prop
    | nil (x : X) : TraceOK x [] x
    | cons {x y z : X} {g : Letter} {gs : List (Letter × X)} :
        step x g = scaleZ sixZ y → TraceOK y gs z → TraceOK x ((g,y)::gs) z

def traceAt (x : X) (gs : List (Letter × X)) : TreeN → X
    | [] => x
    | _::n => match gs with
      | [] => x
      | (_,y)::rest => traceAt y rest n

end CNNAExterior

#print axioms CNNAExterior.TraceOK
