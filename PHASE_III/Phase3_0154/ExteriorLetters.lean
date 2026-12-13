import Phase3_0152.PrimitiveWordEval

namespace CNNAExterior

inductive Letter where
    | base | childL | childR | outerL | outerR
    deriving DecidableEq

open Letter

def word : List Letter :=
    [outerL,base,outerL,childL,outerR,base,childR,outerL,childL,outerR,base,outerL,
     outerR,childR,base,outerR,outerL,childR,base,outerR,childL,outerL,base,outerR]

def descent : List Letter :=
    [outerL,outerR,base,outerL,base,outerR,childL,outerL,childR,base,
     outerR,childL,outerL,base,outerL]


def mirror : Letter → Letter
    | .base => .base
    | .childL => .childR
    | .childR => .childL
    | .outerL => .outerR
    | .outerR => .outerL

def descentRight : List Letter := descent.map mirror

end CNNAExterior

#print axioms CNNAExterior.Letter
#print axioms CNNAExterior.word
#print axioms CNNAExterior.descent
