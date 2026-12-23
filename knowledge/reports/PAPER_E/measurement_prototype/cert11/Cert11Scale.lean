import Cert11Step

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperELimit CNNA.PaperETemporal CNNA.PaperFNativeBinary CNNA.PaperEExact CNNA.PaperEAngle
namespace CNNA.PaperECert

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def base : Signed := ([false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true],[])
def factor : Signed := ([false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true],[])
def d1 : Signed := ([false,true],[])
def d2 : Signed := ([false,false,true],[])
def d3 : Signed := ([false,false,false,true],[])
def d4 : Signed := ([false,false,false,false,true],[])
def d5 : Signed := ([false,false,false,false,false,true],[])
def d6 : Signed := ([false,false,false,false,false,false,true],[])
def d7 : Signed := ([false,false,false,false,false,false,false,true],[])
def d8 : Signed := ([false,false,false,false,false,false,false,false,true],[])
def d9 : Signed := ([false,false,false,false,false,false,false,false,false,true],[])
def d10 : Signed := ([false,false,false,false,false,false,false,false,false,false,true],[])
def d11 : Signed := ([false,false,false,false,false,false,false,false,false,false,false,true],[])
def d12 : Signed := ([false,false,false,false,false,false,false,false,false,false,false,false,true],[])
def d13 : Signed := ([false,false,false,false,false,false,false,false,false,false,false,false,false,true],[])
def d14 : Signed := ([false,false,false,false,false,false,false,false,false,false,false,false,false,false,true],[])
def d15 : Signed := ([false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true],[])
def d16 : Signed := ([false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true],[])
def d17 : Signed := ([false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true],[])
def d18 : Signed := ([false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true],[])
def d19 : Signed := ([false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true],[])
def d20 : Signed := ([false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true],[])
def d21 : Signed := ([false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true],[])
def d22 : Signed := ([false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true],[])
def d23 : Signed := ([false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true],[])
def d24 : Signed := ([false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true],[])
def d25 : Signed := ([false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true],[])
def d26 : Signed := ([false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true],[])
def d27 : Signed := ([false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true],[])
def d28 : Signed := ([false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true],[])
def d29 : Signed := ([false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true],[])
def d30 : Signed := ([false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true],[])
def d31 : Signed := ([false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true],[])
def d32 : Signed := ([false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true],[])
def d33 : Signed := ([false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true],[])
def d34 : Signed := ([false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true],[])
def d35 : Signed := ([false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true],[])
def d36 : Signed := ([false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true],[])
def d37 : Signed := ([false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true],[])
def d38 : Signed := ([false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true],[])
def d39 : Signed := ([false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true],[])
def d40 : Signed := ([false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true],[])
def d41 : Signed := ([false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true],[])
def d42 : Signed := ([false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true],[])
def d43 : Signed := ([false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true],[])
def d44 : Signed := ([false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true],[])
def d45 : Signed := ([false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true],[])
def d46 : Signed := ([false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true],[])
def d47 : Signed := ([false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true],[])
def d48 : Signed := ([false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true],[])
def d49 : Signed := ([false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true],[])
def d50 : Signed := ([false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true],[])

theorem base_pos : 𝟘 < r base := r_pos (by decide +kernel)

theorem scale_eq : (le base (prod factor four) && le (prod factor four) base) = true := by
  decide +kernel

end CNNA.PaperECert
