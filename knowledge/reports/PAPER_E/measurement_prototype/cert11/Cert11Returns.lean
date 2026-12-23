import Cert11Orbit
import Cert11Px
import Cert11Bx

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperELimit CNNA.PaperETemporal CNNA.PaperFNativeBinary CNNA.PaperEExact CNNA.PaperEAngle
namespace CNNA.PaperECert

set_option maxHeartbeats 350000
set_option maxRecDepth 8192

open CNNA.PaperELag CNNA.PaperELag.Long
local notation "F" => TreeR QStar
local notation "p" => D TreeN.one
local notation "L" => d50
local notation "LL" => inc d50 d50

theorem denom_pos : 𝟘 < r L := r_pos (by decide +kernel)

theorem double_pos : 𝟘 < r LL := r_pos (by decide +kernel)

theorem t1 : Turn L px48a px48b nil TreeN.one := turn_one phi_bounds

def lo2 : Signed := ([false,false,false,false,true,false,true,true,false,true,true,false,false,true,true,false,false,false,true,false,true,true,false,false,false,false,true,false,false,false,true,false,false,true,true,false,false,true,false,false,true,true,true,false,true,false,true,true,true],[])
def hi2 : Signed := ([false,true,false,false,true,false,true,true,false,true,true,false,false,true,true,false,false,false,true,false,true,true,false,false,false,false,true,false,false,false,true,false,false,true,true,false,false,true,false,false,true,true,true,false,true,false,true,true,true],[])
def w2 : Signed := ([],[false])
theorem t2 : Turn L lo2 hi2 w2 TreeN.two :=
  turn_small denom_pos t1 t1 lo2 hi2 w2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def n4 := TreeN.two + TreeN.two

def lo4 : Signed := ([false,false,false,false,false,true,false,true,true,false,true,true,false,false,true,true,false,false,false,true,false,true,true,false,false,false,false,true,false,false,false,true,false,false,true,true,false,false,true,false,false,true,true,true,false,true,false,true,true,true],[])
def hi4 : Signed := ([false,false,true,false,false,true,false,true,true,false,true,true,false,false,true,true,false,false,false,true,false,true,true,false,false,false,false,true,false,false,false,true,false,false,true,true,false,false,true,false,false,true,true,true,false,true,false,true,true,true],[])
def w4 : Signed := ([],[false])
theorem t4 : Turn L lo4 hi4 w4 n4 :=
  turn_small denom_pos t2 t2 lo4 hi4 w4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def lo5 : Signed := ([false,false,false,true,false,false,false,false,true,false,false,false,false,false,false,false,true,true,false,false,false,false,false,true,false,true,false,true,false,true,false,true,true,true,true,true,true,false,true,true,true,false,false,true,true,false,false,true],[])
def hi5 : Signed := ([true,false,true,true,false,false,false,false,true,false,false,false,false,false,false,false,true,true,false,false,false,false,false,true,false,true,false,true,false,true,false,true,true,true,true,true,true,false,true,true,true,false,false,true,true,false,false,true],[])
def w5 : Signed := ([true],[])
theorem t5 : Turn L lo5 hi5 w5 Long.five :=
  turn_large denom_pos t4 t1 lo5 hi5 w5 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def n10 := Long.five + Long.five

def lo10 : Signed := ([false,false,false,false,true,false,false,false,false,true,false,false,false,false,false,false,false,true,true,false,false,false,false,false,true,false,true,false,true,false,true,false,true,true,true,true,true,true,false,true,true,true,false,false,true,true,false,false,true],[])
def hi10 : Signed := ([false,true,false,true,true,false,false,false,false,true,false,false,false,false,false,false,false,true,true,false,false,false,false,false,true,false,true,false,true,false,true,false,true,true,true,true,true,true,false,true,true,true,false,false,true,true,false,false,true],[])
def w10 : Signed := ([false,true],[])
theorem t10 : Turn L lo10 hi10 w10 n10 :=
  turn_small denom_pos t5 t5 lo10 hi10 w10 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def n20 := n10 + n10

def lo20 : Signed := ([false,false,false,false,false,true,false,false,false,false,true,false,false,false,false,false,false,false,true,true,false,false,false,false,false,true,false,true,false,true,false,true,false,true,true,true,true,true,true,false,true,true,true,false,false,true,true,false,false,true],[])
def hi20 : Signed := ([false,false,true,false,true,true,false,false,false,false,true,false,false,false,false,false,false,false,true,true,false,false,false,false,false,true,false,true,false,true,false,true,false,true,true,true,true,true,true,false,true,true,true,false,false,true,true,false,false,true],[])
def w20 : Signed := ([false,false,true],[])
theorem t20 : Turn L lo20 hi20 w20 n20 :=
  turn_small denom_pos t10 t10 lo20 hi20 w20 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def lo25 : Signed := ([false,false,false,true,false,true,false,false,true,false,true,false,false,false,false,false,true,true,true,true,false,false,false,true,false,false,true,false,true,false,true,false,false,true,true,true,true,false,true,false,true,false,false,false,false,false,false,false,true,true],[])
def hi25 : Signed := ([true,false,false,false,false,false,true,false,true,false,true,false,false,false,false,false,true,true,true,true,false,false,false,true,false,false,true,false,true,false,true,false,false,true,true,true,true,false,true,false,true,false,false,false,false,false,false,false,true,true],[])
def w25 : Signed := ([true,false,true],[])
theorem t25 : Turn L lo25 hi25 w25 Long.twentyFive :=
  turn_small denom_pos t20 t5 lo25 hi25 w25 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def n50 := Long.twentyFive + Long.twentyFive

def lo50 : Signed := ([false,false,false,false,true,false,true,false,false,true,false,true,false,false,false,false,false,true,true,true,true,false,false,false,true,false,false,true,false,true,false,true,false,false,true,true,true,true,false,true,false,true,false,false,false,false,false,false,false,true],[])
def hi50 : Signed := ([false,true,false,false,false,false,false,true,false,true,false,true,false,false,false,false,false,true,true,true,true,false,false,false,true,false,false,true,false,true,false,true,false,false,true,true,true,true,false,true,false,true,false,false,false,false,false,false,false,true],[])
def w50 : Signed := ([true,true,false,true],[])
theorem t50 : Turn L lo50 hi50 w50 n50 :=
  turn_large denom_pos t25 t25 lo50 hi50 w50 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def lo100 : Signed := ([false,false,false,false,false,true,false,true,false,false,true,false,true,false,false,false,false,false,true,true,true,true,false,false,false,true,false,false,true,false,true,false,true,false,false,true,true,true,true,false,true,false,true],[])
def hi100 : Signed := ([false,false,true,false,false,false,false,false,true,false,true,false,true,false,false,false,false,false,true,true,true,true,false,false,false,true,false,false,true,false,true,false,true,false,false,true,true,true,true,false,true,false,true],[])
def w100 : Signed := ([true,true,true,false,true],[])
theorem t100 : Turn L lo100 hi100 w100 lag100 :=
  turn_large denom_pos t50 t50 lo100 hi100 w100 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def n40 := n20 + n20

def lo40 : Signed := ([false,false,false,false,false,false,true,false,false,false,false,true,false,false,false,false,false,false,false,true,true,false,false,false,false,false,true,false,true,false,true,false,true,false,true,true,true,true,true,true,false,true,true,true,false,false,true,true],[])
def hi40 : Signed := ([false,false,false,true,false,true,true,false,false,false,false,true,false,false,false,false,false,false,false,true,true,false,false,false,false,false,true,false,true,false,true,false,true,false,true,true,true,true,true,true,false,true,true,true,false,false,true,true],[])
def w40 : Signed := ([true,false,false,true],[])
theorem t40 : Turn L lo40 hi40 w40 n40 :=
  turn_large denom_pos t20 t20 lo40 hi40 w40 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def n7 := Long.five + TreeN.two

def lo7 : Signed := ([false,false,false,true,true,false,true,true,true,true,true,false,false,true,true,false,true,true,true,false,true,true,false,true,false,true,true,true,false,true,true,true,true,false,true,false,false,false,false,false,true,false,false,false,true,true,true,false,false,true],[])
def hi7 : Signed := ([true,true,true,true,true,false,true,true,true,true,true,false,false,true,true,false,true,true,true,false,true,true,false,true,false,true,true,true,false,true,true,true,true,false,true,false,false,false,false,false,true,false,false,false,true,true,true,false,false,true],[])
def w7 : Signed := ([true],[])
theorem t7 : Turn L lo7 hi7 w7 n7 :=
  turn_small denom_pos t5 t2 lo7 hi7 w7 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def lo47 : Signed := ([false,false,false,true,true,false,false,false,false,false,false,false,true,true,true,false,true,true,true,true,false,false,true,true,false,true,false,false,false,false,true,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,true,false,true,true],[])
def hi47 : Signed := ([true,true,true,false,false,false,true,false,false,false,false,false,true,true,true,false,true,true,true,true,false,false,true,true,false,true,false,false,false,false,true,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,true,false,true,true],[])
def w47 : Signed := ([false,true,false,true],[])
theorem t47 : Turn L lo47 hi47 w47 Long.fortySeven :=
  turn_small denom_pos t40 t7 lo47 hi47 w47 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def n94 := Long.fortySeven + Long.fortySeven

def lo94 : Signed := ([false,false,false,false,true,true,false,false,false,false,false,false,false,true,true,true,false,true,true,true,true,false,false,true,true,false,true,false,false,false,false,true,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,true,false,true],[])
def hi94 : Signed := ([false,true,true,true,false,false,false,true,false,false,false,false,false,true,true,true,false,true,true,true,true,false,false,true,true,false,true,false,false,false,false,true,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,true,false,true],[])
def w94 : Signed := ([true,false,true,false,true],[])
theorem t94 : Turn L lo94 hi94 w94 n94 :=
  turn_large denom_pos t47 t47 lo94 hi94 w94 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def n188 := n94 + n94

def lo188 : Signed := ([false,false,false,false,false,true,true,false,false,false,false,false,false,false,true,true,true,false,true,true,true,true,false,false,true,true,false,true,false,false,false,false,true,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,true],[])
def hi188 : Signed := ([false,false,true,true,true,false,false,false,true,false,false,false,false,false,true,true,true,false,true,true,true,true,false,false,true,true,false,true,false,false,false,false,true,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,true],[])
def w188 : Signed := ([true,true,false,true,false,true],[])
theorem t188 : Turn L lo188 hi188 w188 n188 :=
  turn_large denom_pos t94 t94 lo188 hi188 w188 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def n376 := n188 + n188

def lo376 : Signed := ([false,false,false,false,false,false,true,true,false,false,false,false,false,false,false,true,true,true,false,true,true,true,true,false,false,true,true,false,true,false,false,false,false,true,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,true],[])
def hi376 : Signed := ([false,false,false,true,true,true,false,false,false,true,false,false,false,false,false,true,true,true,false,true,true,true,true,false,false,true,true,false,true,false,false,false,false,true,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,true],[])
def w376 : Signed := ([false,true,true,false,true,false,true],[])
theorem t376 : Turn L lo376 hi376 w376 n376 :=
  turn_small denom_pos t188 t188 lo376 hi376 w376 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def lo752 : Signed := ([false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,false,true,true,true,false,true,true,true,true,false,false,true,true,false,true,false,false,false,false,true,false,true,true],[])
def hi752 : Signed := ([false,false,false,false,true,true,true,false,false,false,true,false,false,false,false,false,true,true,true,false,true,true,true,true,false,false,true,true,false,true,false,false,false,false,true,false,true,true],[])
def w752 : Signed := ([true,false,true,true,false,true,false,true],[])
theorem t752 : Turn L lo752 hi752 w752 lag752 :=
  turn_large denom_pos t376 t376 lo752 hi752 w752 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem wide_bounds : Bounds LL (inc (inc L px48a) bx49a) (inc (inc L px48b) bx49b) wide :=
  halved (sum_bounds (sum_bounds (one_bounds L) phi_bounds) beta_bounds) (by decide +kernel)

def gapLo : Signed := ([false,false,false,false,true,false,false,false,true,false,false,false,false,true,false,true,false,false,false,true,true,false,true,false,false,true,true,true,false,true,false,true,true,true,false,true,true,false,false,false,false,false,true],[])

def gapHi : Signed := ([false,false,true,false,true,false,false,false,true,false,false,false,false,true,false,true,false,false,false,true,true,false,true,false,false,true,true,true,false,true,false,true,true,true,false,true,true,false,false,false,false,false,true],[])

def otherLo : Signed := ([false,true,false,false,true,true,false,true,false,true,true,true,false,true,true,false,true,false,false,false,false,false,true,true,false,true,true,false,true,true,false,false,false,false,false,true,false,true,true,false,false,true,false,false,true,true,false,true,true,true],[])

def otherHi : Signed := ([false,true,true,false,true,true,false,true,false,true,true,true,false,true,true,false,true,false,false,false,false,false,true,true,false,true,true,false,true,true,false,false,false,false,false,true,false,true,true,false,false,true,false,false,true,true,false,true,true,true],[])

theorem gap_bounds : Bounds LL gapLo gapHi gap :=
  widened (sum_bounds (one_bounds LL) (reverse (sum_bounds wide_bounds (rescale phi_bounds))))
    (by decide +kernel)

theorem other_bounds : Bounds LL otherLo otherHi other :=
  widened (sum_bounds (one_bounds LL) (reverse (sum_bounds wide_bounds (reverse (rescale phi_bounds)))))
    (by decide +kernel)

end CNNA.PaperECert

open CNNA.PaperELag CNNA.PaperECert
namespace CNNA.PaperELag.Long

set_option maxHeartbeats 350000
set_option maxRecDepth 8192

theorem wind100 : (TreeR.natR lag100 : TreeR QStar) * D TreeN.one = D lag100 + r w100 :=
  t100.2

theorem cert100 : Near (D lag100) ∧ gap < D lag100 := by
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩
  · exact lower_sign denom_pos t100.1 (by decide +kernel)
  · exact bound_lt denom_pos t100.1 phi_bounds (by decide +kernel)
  · exact bound_lt denom_pos t100.1 beta_bounds (by decide +kernel)
  · exact bound_lt double_pos (rescale t100.1) other_bounds (by decide +kernel)
  · exact lower_sign double_pos gap_bounds (by decide +kernel)
  · exact bound_lt double_pos gap_bounds (rescale t100.1) (by decide +kernel)

theorem wind752 : (TreeR.natR lag752 : TreeR QStar) * D TreeN.one = D lag752 + r w752 :=
  t752.2

theorem cert752 : Near (D lag752) ∧ D lag752 < gap := by
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩
  · exact lower_sign denom_pos t752.1 (by decide +kernel)
  · exact bound_lt denom_pos t752.1 phi_bounds (by decide +kernel)
  · exact bound_lt denom_pos t752.1 beta_bounds (by decide +kernel)
  · exact bound_lt double_pos (rescale t752.1) other_bounds (by decide +kernel)
  · exact lower_sign double_pos gap_bounds (by decide +kernel)
  · exact bound_lt double_pos (rescale t752.1) gap_bounds (by decide +kernel)

end CNNA.PaperELag.Long
