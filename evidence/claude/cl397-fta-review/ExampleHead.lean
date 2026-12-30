import FNative
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.WordPolar CNNA.WordPolar.Track CNNA.WordPolar.Track.FTA
def zz0 : QStar := 𝟘
def zz1 : QStar := 𝟙
def h2 : QStar := TField.inv (𝟙+𝟙)
def z (a b : QStar) : Z := num (a,b)
def lists (cs : List Z) (j : TreeN) : List Point := nodesAt (monicFactors cs).val j
def lv3 : TreeN := TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))
def eqQ (a b : QStar) : Bool := decide (a ≤ b) && decide (b ≤ a)
def same : List Point → List Point → Bool
  | [],[] => true
  | x::xs,y::ys => eqQ x.1 y.1 && eqQ x.2 y.2 && same xs ys
  | _,_ => false
