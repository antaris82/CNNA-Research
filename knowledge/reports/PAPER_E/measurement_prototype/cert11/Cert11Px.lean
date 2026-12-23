import Cert11Scale

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperELimit CNNA.PaperETemporal CNNA.PaperFNativeBinary CNNA.PaperEExact CNNA.PaperEAngle
namespace CNNA.PaperECert

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def px0L : Signed := ([],[true,false,false,true,false,false,false,false,true,true,true,false,false,true,false,true,false,true,false,true,false,false,false,false,true,true,true,true,true,false,false,true,false,true,false,false,true,false,false,true,true,false,false,false,true,true,true,true,false,true,false,true,true,false,true,false,true,true,true,true])
def px0H : Signed := ([],[false,false,false,false,false,false,false,false,false,true,true,true,false,true,true,false,false,true,true,false,true,false,true,false,true,false,true,false,false,true,false,false,false,false,true,false,false,false,false,true,false,true,false,false,false,true,true,true,false,true,false,true,true,false,true,false,true,true,true,true])
theorem px0 : Angular base px0L px0H unit nil unit :=
  initial _ _ _

def px1L : Signed := ([true,false,true,true,true,false,true,false,true,true,true,false,true,false,true,true,true,true,false,false,true,true,true,false,true,false,true,false,true,true,true,false,true,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,true,false,true,false,false,false,true,false,false,true],[])
def px1H : Signed := ([true,true,true,false,true,false,true,true,true,false,false,false,false,true,false,true,true,true,false,true,false,true,true,true,true,true,false,false,false,false,false,true,true,true,true,true,true,true,true,true,false,true,false,false,false,false,false,true,true,false,true,false,false,false,true,false,false,true],[])
theorem px1 : Angular base px1L px1H d1 nil unit :=
  step_up base_pos px0 _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def px2L : Signed := ([false,true,true,true,false,true,true,false,false,true,false,false,false,true,true,false,true,false,false,false,true,false,false,true,true,false,true,true,false,false,true,true,false,false,false,false,true,true,false,true,false,false,true,true,false,false,false,false,true,true,true,false,true,false,false,false,false,false,true,true],[])
def px2H : Signed := ([true,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,false,true,false,true,false,false,false,false,false,false,false,false,true,false,true,false,true,true,false,true,true,true,false,true,false,true,false,true,false,false,false,true,true,true,false,true,false,false,false,false,false,true,true],[])
theorem px2 : Angular base px2L px2H d2 nil unit :=
  step_up base_pos px1 _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def px3L : Signed := ([],[false,false,true,true,true,true,true,false,false,false,true,false,true,true,false,true,false,true,false,false,false,true,false,false,false,false,false,false,true,false,false,true,false,true,false,false,false,true,false,false,true,true,true,true,true,false,false,true,true,false,true,true,true,true,true,true,false,true,true,true])
def px3H : Signed := ([],[true,false,false,false,true,true,true,true,false,true,true,false,true,false,true,true,true,false,false,false,false,true,false,false,false,true,true,true,false,false,true,false,true,true,false,true,false,false,true,true,false,false,true,true,true,false,false,true,true,false,true,true,true,true,true,true,false,true,true,true])
def px3a : Signed := ([true,true,true],[])
def px3b : Signed := ([false,false,false,true],[])
theorem px3 : Angular base px3L px3H d3 px3a px3b :=
  step_down base_pos px2 _ _ _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def px4L : Signed := ([],[true,true,true,false,false,true,true,true,true,false,false,true,false,false,true,true,true,false,false,true,true,false,true,true,false,false,true,true,false,true,true,false,true,true,false,true,false,true,false,false,false,true,false,false,true,true,true,false,true,true,true,false,true,false,true,true,false,true])
def px4H : Signed := ([],[false,false,true,true,false,false,false,false,true,true,false,true,true,false,false,false,true,false,false,true,true,false,false,false,true,false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,false,true,true,true,false,true,true,false,true,true,true,false,true,false,true,true,false,true])
def px4a : Signed := ([false,false,false,true],[])
def px4b : Signed := ([true,false,false,true],[])
theorem px4 : Angular base px4L px4H d4 px4a px4b :=
  step_down base_pos px3 _ _ _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def px5L : Signed := ([],[false,false,true,true,true,true,false,true,false,false,false,false,true,true,false,true,true,true,true,false,true,false,true,true,true,true,false,true,true,false,false,true,false,true,false,true,true,true,false,true,true,true,true,true,false,false,false,true,false,true,false,false,false,false,true,false,false,true,false,true])
def px5H : Signed := ([],[false,false,true,true,true,true,false,true,false,false,true,false,false,false,false,true,true,true,true,false,true,false,false,false,false,false,true,true,true,true,false,true,true,false,false,false,true,true,true,false,false,true,true,true,false,false,false,true,false,true,false,false,false,false,true,false,false,true,false,true])
def px5a : Signed := ([true,true,true,false,true],[])
def px5b : Signed := ([false,false,false,true,true],[])
theorem px5 : Angular base px5L px5H d5 px5a px5b :=
  step_down base_pos px4 _ _ _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def px6L : Signed := ([false,true,true,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,false,false,false,true,true,true,true,false,true,true,false,true,false,true,true,false,false,false,false,true,true,true,true,true,false,false,false,false,true,true,false,true,true,false,false,false,true,true,false,true,true],[])
def px6H : Signed := ([true,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,false,false,true,true,false,true,false,true,true,true,false,false,true,true,true,true,false,false,false,true,false,true,false,false,true,false,false,false,true,true,false,true,true,false,false,false,true,true,false,true,true],[])
theorem px6 : Angular base px6L px6H d6 px5a px5b :=
  step_up base_pos px5 _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def px7L : Signed := ([],[true,true,true,false,false,false,false,true,false,true,true,false,false,false,true,true,true,true,true,false,false,false,true,false,false,true,true,false,true,false,false,false,false,true,true,true,false,false,false,true,false,true,false,false,false,true,false,true,true,true,true,true,true,true,true,false,true,false,true,true])
def px7H : Signed := ([],[false,true,false,true,true,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,false,true,true,true,true,true,false,false,false,true,false,false,true,false,true,false,true,false,false,true,false,false,false,true,false,true,true,true,true,true,true,true,true,false,true,false,true,true])
def px7a : Signed := ([false,false,false,true,false,true,true],[])
def px7b : Signed := ([true,false,false,true,false,true,true],[])
theorem px7 : Angular base px7L px7H d7 px7a px7b :=
  step_down base_pos px6 _ _ _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def px8L : Signed := ([],[true,true,true,true,false,false,false,false,true,true,true,false,true,false,false,false,true,false,false,false,true,false,false,false,false,true,false,false,true,true,false,true,true,true,false,true,false,true,false,true,true,false,false,false,true,true,false,false,true,false,false,true,true,true,true,false,false,false,true])
def px8H : Signed := ([],[false,false,false,true,false,false,true,false,false,true,false,false,false,true,false,false,true,true,false,false,false,false,false,false,false,true,false,false,false,false,true,false,false,false,false,true,true,true,true,false,true,false,false,false,true,true,false,false,true,false,false,true,true,true,true,false,false,false,true])
def px8a : Signed := ([true,true,true,false,true,false,false,true],[])
def px8b : Signed := ([false,false,false,true,true,false,false,true],[])
theorem px8 : Angular base px8L px8H d8 px8a px8b :=
  step_down base_pos px7 _ _ _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def px9L : Signed := ([true,false,true,false,false,true,false,false,false,true,false,true,false,true,true,true,true,false,true,true,false,false,true,false,true,false,false,true,true,false,true,false,true,false,false,true,false,true,true,false,true,false,true,true,false,false,true,false,false,true,false,true,true,false,false,true,true,false,false,true],[])
def px9H : Signed := ([true,false,false,true,true,true,false,false,true,true,false,true,true,true,true,true,false,false,true,true,false,true,true,false,false,true,true,false,false,false,true,true,false,true,true,true,true,true,true,false,true,false,true,true,false,false,true,false,false,true,false,true,true,false,false,true,true,false,false,true],[])
theorem px9 : Angular base px9L px9H d9 px8a px8b :=
  step_up base_pos px8 _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def px10L : Signed := ([],[false,false,true,true,true,true,true,true,true,false,false,true,false,true,true,true,false,false,false,true,true,false,false,true,false,false,false,true,false,false,true,true,false,true,false,true,false,true,false,false,true,false,true,false,false,false,true,true,true,true,true,true,false,false,true,false,false,true,true,true])
def px10H : Signed := ([],[true,true,false,false,false,true,true,false,true,false,true,true,true,false,false,true,false,true,false,true,false,false,false,true,true,true,false,true,false,false,true,true,false,false,true,false,false,true,false,false,true,false,true,false,false,false,true,true,true,true,true,true,false,false,true,false,false,true,true,true])
def px10a : Signed := ([false,false,false,true,false,true,true,false,true,true],[])
def px10b : Signed := ([true,false,false,true,false,true,true,false,true,true],[])
theorem px10 : Angular base px10L px10H d10 px10a px10b :=
  step_down base_pos px9 _ _ _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def px11L : Signed := ([true,false,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,true,false,true,true,true,true,false,true,true,false,false,true,false,false,false,true,true,true,false,true,false,true,false,true,false,true,true,false,true,true,false,false,true,true,false,true,false,true,true,true],[])
def px11H : Signed := ([true,true,true,false,false,false,false,true,true,false,false,true,true,true,true,false,false,false,false,false,false,false,false,true,true,true,false,true,false,true,false,true,false,false,true,false,true,true,false,true,false,true,false,true,true,false,true,true,false,false,true,true,false,true,false,true,true,true],[])
theorem px11 : Angular base px11L px11H d11 px10a px10b :=
  step_up base_pos px10 _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def px12L : Signed := ([],[true,true,false,false,false,true,true,false,true,true,true,false,true,false,true,false,true,false,true,false,true,true,false,true,true,false,false,true,true,false,false,false,false,false,false,false,true,false,false,true,true,false,true,false,false,false,true,true,true,true,false,true,false,false,false,true,false,false,true,true])
def px12H : Signed := ([],[true,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,false,true,true,true,false,true,true,false,true,false,false,false,false,false,false,true,true,true,false,false,false,true,true,false,true,false,false,false,true,true,true,true,false,true,false,false,false,true,false,false,true,true])
def px12a : Signed := ([true,true,true,false,true,false,false,true,false,false,true,true],[])
def px12b : Signed := ([false,false,false,true,true,false,false,true,false,false,true,true],[])
theorem px12 : Angular base px12L px12H d12 px12a px12b :=
  step_down base_pos px11 _ _ _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def px13L : Signed := ([false,true,true,false,true,true,false,true,true,false,false,true,true,true,false,false,true,true,true,false,false,true,false,false,true,true,true,false,true,true,false,false,false,false,false,true,true,false,true,false,false,true,false,false,true,true,false,true,true,false,false,false,false,false,true,false,true,false,true],[])
def px13H : Signed := ([true,true,false,true,false,true,false,false,false,true,true,false,false,false,true,true,false,false,true,false,true,true,true,true,true,true,false,true,false,false,true,true,true,false,false,true,true,false,true,false,false,true,false,false,true,true,false,true,true,false,false,false,false,false,true,false,true,false,true],[])
theorem px13 : Angular base px13L px13H d13 px12a px12b :=
  step_up base_pos px12 _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def px14L : Signed := ([],[true,false,true,true,true,false,true,false,true,false,true,false,false,true,true,false,false,false,true,true,true,true,true,true,false,true,true,false,true,false,true,true,true,true,false,false,false,true,false,false,false,true,false,true,true,false,true,false,false,true,false,true,false,false,false,false,true,false,true,true])
def px14H : Signed := ([],[false,true,false,false,false,true,false,false,false,true,false,false,false,false,true,false,true,false,false,false,true,false,true,true,false,true,false,true,true,false,true,false,true,true,false,false,false,true,false,false,false,true,false,true,true,false,true,false,false,true,false,true,false,false,false,false,true,false,true,true])
def px14a : Signed := ([false,false,false,true,false,true,true,false,true,true,false,false,true,true],[])
def px14b : Signed := ([true,false,false,true,false,true,true,false,true,true,false,false,true,true],[])
theorem px14 : Angular base px14L px14H d14 px14a px14b :=
  step_down base_pos px13 _ _ _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def px15L : Signed := ([true,true,false,true,true,false,false,true,false,true,true,false,true,true,true,true,true,false,true,false,true,true,true,true,true,true,true,false,true,false,false,false,true,false,false,true,true,false,true,false,false,false,false,true,false,true,false,true,true,false,true,true,true,false,true,true,false,false,true],[])
def px15H : Signed := ([true,false,false,false,true,true,false,false,true,true,false,false,false,false,true,true,false,false,false,true,false,false,false,false,false,true,true,true,true,true,true,false,true,false,false,true,true,false,true,false,false,false,false,true,false,true,false,true,true,false,true,true,true,false,true,true,false,false,true],[])
theorem px15 : Angular base px15L px15H d15 px14a px14b :=
  step_up base_pos px14 _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def px16L : Signed := ([true,false,true,true,true,false,true,false,true,false,true,false,false,true,false,false,true,true,false,true,true,true,true,true,false,true,true,true,true,false,false,true,false,true,false,false,false,true,false,false,false,true,true,false,false,false,false,true,true,true,false,true,false,true,true,true,false,false,true,true],[])
def px16H : Signed := ([true,false,true,true,true,true,false,true,false,true,false,true,false,true,false,false,true,false,true,false,true,false,false,true,false,true,true,true,true,true,false,true,false,true,false,false,false,true,false,false,false,true,true,false,false,false,false,true,true,true,false,true,false,true,true,true,false,false,true,true],[])
theorem px16 : Angular base px16L px16H d16 px14a px14b :=
  step_up base_pos px15 _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def px17L : Signed := ([],[false,false,true,true,false,false,true,true,false,false,false,false,true,false,false,true,false,true,false,true,false,true,true,true,false,true,true,true,true,true,false,true,false,false,true,false,true,false,false,false,true,false,true,false,false,true,true,true,true,false,true,false,true,true,false,false,true,true,true,true])
def px17H : Signed := ([],[true,true,false,true,false,false,false,false,false,true,true,false,true,false,false,false,true,true,false,true,true,false,false,true,false,true,true,false,true,true,false,true,false,false,true,false,true,false,false,false,true,false,true,false,false,true,true,true,true,false,true,false,true,true,false,false,true,true,true,true])
def px17a : Signed := ([true,true,true,false,true,false,false,true,false,false,true,true,false,false,true,true,true],[])
def px17b : Signed := ([false,false,false,true,true,false,false,true,false,false,true,true,false,false,true,true,true],[])
theorem px17 : Angular base px17L px17H d17 px17a px17b :=
  step_down base_pos px16 _ _ _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def px18L : Signed := ([],[false,false,true,true,false,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,false,false,true,true,false,true,true,false,true,true,false,true,true,false,false,false,false,false,false,false,false,true,true,true,false,true,false,true,true,false,false,false,false,false,true,false,true])
def px18H : Signed := ([],[false,true,true,false,true,false,false,true,true,false,true,true,false,false,false,true,true,false,true,false,false,true,true,false,false,false,false,false,false,true,true,false,true,true,false,false,false,false,false,false,false,false,true,true,true,false,true,false,true,true,false,false,false,false,false,true,false,true])
def px18a : Signed := ([false,false,false,true,false,true,true,false,true,true,false,false,true,true,false,false,false,true],[])
def px18b : Signed := ([true,false,false,true,false,true,true,false,true,true,false,false,true,true,false,false,false,true],[])
theorem px18 : Angular base px18L px18H d18 px18a px18b :=
  step_down base_pos px17 _ _ _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def px19L : Signed := ([],[true,false,true,false,true,false,false,true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true,false,false,true,false,true,true,false,false,true,true,false,true,true,true,true,true,true,false,true,false,false,false,true,false,false,true,true,false,false,false,true,true,false,false,true,false,true])
def px19H : Signed := ([],[true,false,true,true,false,true,false,true,true,true,true,true,true,false,true,true,false,true,false,false,false,false,true,false,true,false,true,false,true,false,false,true,true,false,true,true,true,true,true,true,false,true,false,false,false,true,false,false,true,true,false,false,false,true,true,false,false,true,false,true])
def px19a : Signed := ([true,true,true,false,true,false,false,true,false,false,true,true,false,false,true,true,true,false,true],[])
def px19b : Signed := ([false,false,false,true,true,false,false,true,false,false,true,true,false,false,true,true,true,false,true],[])
theorem px19 : Angular base px19L px19H d19 px19a px19b :=
  step_down base_pos px18 _ _ _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def px20L : Signed := ([false,true,false,true,true,true,true,false,true,true,true,true,false,false,false,false,false,true,true,false,false,true,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true,true,false,true,true,false,true,true,false,true,true,false,false,true,true,false,true,false,true,true],[])
def px20H : Signed := ([false,true,false,false,false,false,true,true,true,true,false,false,true,true,true,false,false,false,false,false,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,false,false,false,true,true,true,false,true,true,false,true,true,false,true,true,false,false,true,true,false,true,false,true,true],[])
theorem px20 : Angular base px20L px20H d20 px19a px19b :=
  step_up base_pos px19 _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def px21L : Signed := ([],[false,true,true,false,false,false,true,true,true,false,false,false,true,true,false,false,true,false,false,true,false,true,false,true,true,true,true,false,false,true,false,true,false,true,false,false,false,false,true,false,false,true,true,false,false,true,true,true,true,false,false,true,true,true,true,false,true,false,true,true])
def px21H : Signed := ([],[false,true,false,true,false,true,true,true,false,true,true,false,false,true,false,false,false,true,false,false,false,false,true,true,false,true,true,false,false,true,false,true,false,true,false,false,false,false,true,false,false,true,true,false,false,true,true,true,true,false,false,true,true,true,true,false,true,false,true,true])
def px21a : Signed := ([false,false,false,true,false,true,true,false,true,true,false,false,true,true,false,false,false,true,false,true,true],[])
def px21b : Signed := ([true,false,false,true,false,true,true,false,true,true,false,false,true,true,false,false,false,true,false,true,true],[])
theorem px21 : Angular base px21L px21H d21 px21a px21b :=
  step_down base_pos px20 _ _ _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def px22L : Signed := ([false,false,false,false,false,false,false,true,false,true,false,false,true,true,true,true,false,false,false,true,true,false,false,true,true,true,false,true,false,false,false,true,true,true,false,false,true,true,true,false,true,true,true,true,false,false,true,false,false,true,true,true,true,true,true,false,false,false,true],[])
def px22H : Signed := ([true,false,true,false,true,true,false,true,false,true,true,true,true,false,false,true,false,true,true,false,false,true,true,false,false,false,true,true,false,false,false,true,true,true,false,false,true,true,true,false,true,true,true,true,false,false,true,false,false,true,true,true,true,true,true,false,false,false,true],[])
theorem px22 : Angular base px22L px22H d22 px21a px21b :=
  step_up base_pos px21 _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def px23L : Signed := ([true,false,true,true,true,false,false,false,true,true,false,false,true,true,false,false,false,true,true,false,false,true,false,false,true,false,true,false,false,false,false,false,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,false,true,true,false,false,true,true,false,false,true,true],[])
def px23H : Signed := ([false,false,true,true,false,false,false,true,true,true,false,false,true,true,true,false,false,true,true,false,false,true,true,false,true,false,true,false,false,false,false,false,true,true,true,true,false,true,false,false,true,true,true,true,true,false,true,true,true,false,true,true,false,false,true,true,false,false,true,true],[])
theorem px23 : Angular base px23L px23H d23 px21a px21b :=
  step_up base_pos px22 _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def px24L : Signed := ([true,false,true,false,false,false,false,false,true,false,true,false,false,true,true,true,true,true,true,false,false,false,true,false,true,false,true,true,true,true,true,false,true,true,true,false,true,false,true,true,false,true,true,false,true,false,false,false,false,true,true,true,false,true,false,false,true,true,true,true],[])
def px24H : Signed := ([true,true,true,true,true,true,false,false,true,true,false,false,true,false,true,true,false,false,false,true,true,false,true,false,true,false,true,true,true,true,true,false,true,true,true,false,true,false,true,true,false,true,true,false,true,false,false,false,false,true,true,true,false,true,false,false,true,true,true,true],[])
theorem px24 : Angular base px24L px24H d24 px21a px21b :=
  step_up base_pos px23 _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def px25L : Signed := ([],[false,false,false,false,true,true,true,false,false,false,false,false,true,false,true,true,false,false,false,false,true,false,true,false,true,false,true,true,true,true,false,true,true,true,true,false,false,false,false,true,false,true,true,true,false,true,false,false,true,true,false,true,false,false,true,true,true,true,true,true])
def px25H : Signed := ([],[false,true,false,true,true,true,false,true,false,true,true,false,false,false,false,true,false,false,true,true,false,false,true,false,true,false,true,true,true,true,false,true,true,true,true,false,false,false,false,true,false,true,true,true,false,true,false,false,true,true,false,true,false,false,true,true,true,true,true,true])
def px25a : Signed := ([true,true,true,false,true,false,false,true,false,false,true,true,false,false,true,true,true,false,true,false,false,true,true,true,true],[])
def px25b : Signed := ([false,false,false,true,true,false,false,true,false,false,true,true,false,false,true,true,true,false,true,false,false,true,true,true,true],[])
theorem px25 : Angular base px25L px25H d25 px25a px25b :=
  step_down base_pos px24 _ _ _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def px26L : Signed := ([],[false,true,false,false,false,true,true,false,true,false,true,true,true,false,true,false,false,false,true,true,false,true,true,true,true,false,true,true,true,true,true,false,false,true,true,true,false,false,false,false,true,false,true,false,false,true,true,true,false,false,false,true,false,false,true,false,true])
def px26H : Signed := ([],[false,false,false,true,true,true,false,true,true,true,false,false,false,false,false,false,true,true,true,true,true,false,true,true,true,false,true,true,true,true,true,false,false,true,true,true,false,false,false,false,true,false,true,false,false,true,true,true,false,false,false,true,false,false,true,false,true])
def px26a : Signed := ([false,false,false,true,false,true,true,false,true,true,false,false,true,true,false,false,false,true,false,true,true,false,false,false,false,true],[])
def px26b : Signed := ([true,false,false,true,false,true,true,false,true,true,false,false,true,true,false,false,false,true,false,true,true,false,false,false,false,true],[])
theorem px26 : Angular base px26L px26H d26 px26a px26b :=
  step_down base_pos px25 _ _ _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def px27L : Signed := ([false,false,false,true,true,true,false,true,true,false,false,true,false,true,false,true,false,true,false,true,true,false,true,true,true,true,false,true,false,true,false,false,true,false,true,false,true,true,false,false,false,false,false,true,true,false,false,true,true,false,false,true,true,false,true,true,false,true,false,true],[])
def px27H : Signed := ([false,false,false,false,true,true,false,true,true,false,true,false,true,false,false,true,true,true,true,true,true,false,true,true,true,true,false,true,false,true,false,false,true,false,true,false,true,true,false,false,false,false,false,true,true,false,false,true,true,false,false,true,true,false,true,true,false,true,false,true],[])
theorem px27 : Angular base px27L px27H d27 px26a px26b :=
  step_up base_pos px26 _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def px28L : Signed := ([false,false,false,true,true,true,true,false,true,false,true,false,false,true,false,true,true,false,true,false,true,false,false,true,true,false,true,false,true,false,true,true,false,false,true,false,true,true,true,true,false,true,false,false,true,true,true,true,true,true,true,false,false,true,false,true,false,true,true,true],[])
def px28H : Signed := ([false,false,false,true,true,false,true,false,true,false,true,true,true,true,true,true,false,true,true,false,true,false,false,true,true,false,true,false,true,false,true,true,false,false,true,false,true,true,true,true,false,true,false,false,true,true,true,true,true,true,true,false,false,true,false,true,false,true,true,true],[])
theorem px28 : Angular base px28L px28H d28 px26a px26b :=
  step_up base_pos px27 _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def px29L : Signed := ([],[true,false,false,true,true,true,false,true,true,false,false,false,true,true,false,false,false,true,false,false,true,false,false,true,true,true,true,false,true,true,false,false,true,true,true,true,false,false,false,true,false,false,false,false,true,false,false,false,true,false,false,true,false,true,false,true,true,true,true,true])
def px29H : Signed := ([],[false,false,true,false,false,true,true,true,true,false,false,true,true,false,true,true,true,false,false,false,true,false,false,true,true,true,true,false,true,true,false,false,true,true,true,true,false,false,false,true,false,false,false,false,true,false,false,false,true,false,false,true,false,true,false,true,true,true,true,true])
def px29a : Signed := ([true,true,true,false,true,false,false,true,false,false,true,true,false,false,true,true,true,false,true,false,false,true,true,true,true,false,true,true,true],[])
def px29b : Signed := ([false,false,false,true,true,false,false,true,false,false,true,true,false,false,true,true,true,false,true,false,false,true,true,true,true,false,true,true,true],[])
theorem px29 : Angular base px29L px29H d29 px29a px29b :=
  step_down base_pos px28 _ _ _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def px30L : Signed := ([],[true,true,false,true,true,false,true,false,false,false,false,false,true,true,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,true,true,true,false,false,false,true,true,true,false,true,true,true,false,false,true,true,true,true,true,false,true,false,false,true,false,true,true])
def px30H : Signed := ([],[false,true,true,false,true,true,false,false,true,true,false,true,true,false,false,false,false,false,true,true,false,false,true,true,false,false,true,true,false,true,true,true,false,false,false,true,true,true,false,true,true,true,false,false,true,true,true,true,true,false,true,false,false,true,false,true,true])
def px30a : Signed := ([false,false,false,true,false,true,true,false,true,true,false,false,true,true,false,false,false,true,false,true,true,false,false,false,false,true,false,false,false,true],[])
def px30b : Signed := ([true,false,false,true,false,true,true,false,true,true,false,false,true,true,false,false,false,true,false,true,true,false,false,false,false,true,false,false,false,true],[])
theorem px30 : Angular base px30L px30H d30 px30a px30b :=
  step_down base_pos px29 _ _ _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def px31L : Signed := ([false,false,true,false,true,false,false,true,false,false,false,true,true,true,false,false,false,true,true,true,false,true,true,true,false,false,false,false,true,true,true,true,false,false,false,true,true,true,false,true,false,true,false,false,true,false,false,false,true,true,true,false,true,true,false,true,false,true,false,true],[])
def px31H : Signed := ([true,false,true,false,false,true,false,false,false,false,false,true,false,false,false,true,false,true,true,true,false,true,true,true,false,false,false,false,true,true,true,true,false,false,false,true,true,true,false,true,false,true,false,false,true,false,false,false,true,true,true,false,true,true,false,true,false,true,false,true],[])
theorem px31 : Angular base px31L px31H d31 px30a px30b :=
  step_up base_pos px30 _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def px32L : Signed := ([],[false,true,true,false,true,false,true,true,false,true,false,true,true,false,true,true,true,false,false,true,false,false,true,false,false,false,false,true,false,false,false,true,true,true,false,false,true,true,true,true,true,true,false,false,false,false,false,true,false,true,true,true,true,false,false,true,false,true,true,true])
def px32H : Signed := ([],[true,false,false,false,true,false,false,false,true,false,true,false,false,false,true,true,true,false,false,true,false,false,true,false,false,false,false,true,false,false,false,true,true,true,false,false,true,true,true,true,true,true,false,false,false,false,false,true,false,true,true,true,true,false,false,true,false,true,true,true])
def px32a : Signed := ([true,true,true,false,true,false,false,true,false,false,true,true,false,false,true,true,true,false,true,false,false,true,true,true,true,false,true,true,true,false,true,true],[])
def px32b : Signed := ([false,false,false,true,true,false,false,true,false,false,true,true,false,false,true,true,true,false,true,false,false,true,true,true,true,false,true,true,true,false,true,true],[])
theorem px32 : Angular base px32L px32H d32 px32a px32b :=
  step_down base_pos px31 _ _ _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def px33L : Signed := ([true,true,true,true,false,true,true,false,true,false,true,true,false,false,true,true,false,false,true,false,false,false,false,true,true,true,false,true,false,true,false,false,false,true,false,false,true,true,false,false,false,false,false,true,true,false,true,true,false,true,false,false,true,false,true,false,true,true],[])
def px33H : Signed := ([true,false,false,false,false,true,false,true,true,true,true,false,false,true,true,true,false,false,true,false,false,false,false,true,true,true,false,true,false,true,false,false,false,true,false,false,true,true,false,false,false,false,false,true,true,false,true,true,false,true,false,false,true,false,true,false,true,true],[])
theorem px33 : Angular base px33L px33H d33 px32a px32b :=
  step_up base_pos px32 _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def px34L : Signed := ([],[false,false,false,false,true,false,false,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,false,true,false,true,false,true,false,false,false,false,true,true,true,true,false,true,true,true,false,false,false,true,true,true,true,false,true,true,true,false,true,true,false,false,false,true,true])
def px34H : Signed := ([],[true,true,false,false,false,true,false,false,true,true,false,false,true,true,true,true,true,true,true,true,true,true,false,false,true,false,true,false,true,false,false,false,false,true,true,true,true,false,true,true,true,false,false,false,true,true,true,true,false,true,true,true,false,true,true,false,false,false,true,true])
def px34a : Signed := ([false,false,false,true,false,true,true,false,true,true,false,false,true,true,false,false,false,true,false,true,true,false,false,false,false,true,false,false,false,true,false,false,true,true],[])
def px34b : Signed := ([true,false,false,true,false,true,true,false,true,true,false,false,true,true,false,false,false,true,false,true,true,false,false,false,false,true,false,false,false,true,false,false,true,true],[])
theorem px34 : Angular base px34L px34H d34 px34a px34b :=
  step_down base_pos px33 _ _ _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def px35L : Signed := ([true,true,true,false,false,false,true,true,false,true,true,true,true,false,false,true,false,false,true,true,false,true,false,true,false,false,true,true,false,true,true,true,true,true,true,false,true,false,true,true,false,false,true,false,true,true,true,false,true,true,true,false,true,false,true,false,true,false,true],[])
def px35H : Signed := ([true,false,true,false,true,false,false,false,true,false,true,false,false,true,false,true,false,false,true,true,false,true,false,true,false,false,true,true,false,true,true,true,true,true,true,false,true,false,true,true,false,false,true,false,true,true,true,false,true,true,true,false,true,false,true,false,true,false,true],[])
theorem px35 : Angular base px35L px35H d35 px34a px34b :=
  step_up base_pos px34 _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def px36L : Signed := ([],[true,true,false,true,true,true,false,false,false,false,true,false,false,true,true,true,false,true,false,false,false,false,false,false,false,false,true,false,true,true,false,false,false,true,true,true,true,false,false,false,true,false,true,false,false,false,false,false,true,false,false,false,true,false,false,false,true,false,true,true])
def px36H : Signed := ([],[true,false,true,true,false,false,true,false,false,true,false,false,false,true,true,true,false,true,false,false,false,false,false,false,false,false,true,false,true,true,false,false,false,true,true,true,true,false,false,false,true,false,true,false,false,false,false,false,true,false,false,false,true,false,false,false,true,false,true,true])
def px36a : Signed := ([true,true,true,false,true,false,false,true,false,false,true,true,false,false,true,true,true,false,true,false,false,true,true,true,true,false,true,true,true,false,true,true,false,false,true,true],[])
def px36b : Signed := ([false,false,false,true,true,false,false,true,false,false,true,true,false,false,true,true,true,false,true,false,false,true,true,true,true,false,true,true,true,false,true,true,false,false,true,true],[])
theorem px36 : Angular base px36L px36H d36 px36a px36b :=
  step_down base_pos px35 _ _ _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def px37L : Signed := ([],[true,false,true,true,true,true,false,true,true,true,false,false,true,false,true,false,false,true,false,false,false,false,true,false,true,true,false,false,true,false,false,false,false,false,true,false,false,false,false,false,false,true,false,true,false,true,false,false,false,false,false,true,true,false,true,true,false,false,true])
def px37H : Signed := ([],[false,true,true,false,false,true,false,false,false,true,false,false,true,false,true,false,false,true,false,false,false,false,true,false,true,true,false,false,true,false,false,false,false,false,true,false,false,false,false,false,false,true,false,true,false,true,false,false,false,false,false,true,true,false,true,true,false,false,true])
def px37a : Signed := ([false,false,false,true,false,true,true,false,true,true,false,false,true,true,false,false,false,true,false,true,true,false,false,false,false,true,false,false,false,true,false,false,true,true,false,false,true],[])
def px37b : Signed := ([true,false,false,true,false,true,true,false,true,true,false,false,true,true,false,false,false,true,false,true,true,false,false,false,false,true,false,false,false,true,false,false,true,true,false,false,true],[])
theorem px37 : Angular base px37L px37H d37 px37a px37b :=
  step_down base_pos px36 _ _ _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def px38L : Signed := ([false,true,false,false,true,true,false,true,false,true,true,true,false,false,true,true,false,false,true,true,true,true,true,true,false,true,false,true,true,true,false,true,false,true,true,false,true,false,true,false,true,true,false,true,false,true,true,false,false,true,false,false,true,true,true,false,true,false,false,true],[])
def px38H : Signed := ([false,true,true,true,true,false,true,false,true,true,true,true,false,false,true,true,false,false,true,true,true,true,true,true,false,true,false,true,true,true,false,true,false,true,true,false,true,false,true,false,true,true,false,true,false,true,true,false,false,true,false,false,true,true,true,false,true,false,false,true],[])
theorem px38 : Angular base px38L px38H d38 px37a px37b :=
  step_up base_pos px37 _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def px39L : Signed := ([],[false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,false,true,false,false,true,true,false,false,true,false,false,false,true,true,true,true,true,false,false,false,true,false,false,true,true,false,true,true,false,false,true,false,false,true,false,false,false,true,false,false,true,true,true])
def px39H : Signed := ([],[false,false,false,false,true,false,true,true,true,true,true,false,true,true,true,true,true,false,true,false,false,true,true,false,false,true,false,false,false,true,true,true,true,true,false,false,false,true,false,false,true,true,false,true,true,false,false,true,false,false,true,false,false,false,true,false,false,true,true,true])
def px39a : Signed := ([true,true,true,false,true,false,false,true,false,false,true,true,false,false,true,true,true,false,true,false,false,true,true,true,true,false,true,true,true,false,true,true,false,false,true,true,false,true,true],[])
def px39b : Signed := ([false,false,false,true,true,false,false,true,false,false,true,true,false,false,true,true,true,false,true,false,false,true,true,true,true,false,true,true,true,false,true,true,false,false,true,true,false,true,true],[])
theorem px39 : Angular base px39L px39H d39 px39a px39b :=
  step_down base_pos px38 _ _ _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def px40L : Signed := ([false,false,false,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true,true,true,false,false,false,true,true,false,true,false,false,true,false,true,false,true,false,false,true,true,true,false,true,false,true,true,false,true,true,true,false,false,false,true,true,true,false,true,true,true],[])
def px40H : Signed := ([true,true,false,false,false,false,false,false,true,true,true,false,true,false,true,true,false,true,true,true,false,false,false,true,true,false,true,false,false,true,false,true,false,true,false,false,true,true,true,false,true,false,true,true,false,true,true,true,false,false,false,true,true,true,false,true,true,true],[])
theorem px40 : Angular base px40L px40H d40 px39a px39b :=
  step_up base_pos px39 _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def px41L : Signed := ([false,false,true,true,false,false,true,true,true,false,false,false,false,true,false,true,true,true,true,true,true,false,true,false,false,false,true,false,true,true,false,true,false,true,false,false,false,true,true,false,false,true,true,true,true,false,false,true,true,true,true,true,false,false,false,true,false,false,true,true],[])
def px41H : Signed := ([false,false,true,true,true,false,true,true,true,false,false,false,false,true,false,true,true,true,true,true,true,false,true,false,false,false,true,false,true,true,false,true,false,true,false,false,false,true,true,false,false,true,true,true,true,false,false,true,true,true,true,true,false,false,false,true,false,false,true,true],[])
theorem px41 : Angular base px41L px41H d41 px39a px39b :=
  step_up base_pos px40 _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def px42L : Signed := ([],[false,true,false,false,false,true,true,false,true,false,true,true,false,true,false,false,false,true,true,true,true,true,false,false,true,true,false,false,true,true,true,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,false,true,true,false,true,true,true,false,false,false,true,true,true,true])
def px42H : Signed := ([],[false,true,true,true,true,false,true,false,true,false,true,true,false,true,false,false,false,true,true,true,true,true,false,false,true,true,false,false,true,true,true,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,false,true,true,false,true,true,true,false,false,false,true,true,true,true])
def px42a : Signed := ([false,false,false,true,false,true,true,false,true,true,false,false,true,true,false,false,false,true,false,true,true,false,false,false,false,true,false,false,false,true,false,false,true,true,false,false,true,false,false,true,true,true],[])
def px42b : Signed := ([true,false,false,true,false,true,true,false,true,true,false,false,true,true,false,false,false,true,false,true,true,false,false,false,false,true,false,false,false,true,false,false,true,true,false,false,true,false,false,true,true,true],[])
theorem px42 : Angular base px42L px42H d42 px42a px42b :=
  step_down base_pos px41 _ _ _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def px43L : Signed := ([],[false,false,false,true,false,true,false,false,true,false,true,false,true,true,true,false,false,true,false,true,false,false,true,true,false,false,true,false,false,true,true,true,true,true,false,true,false,true,true,true,false,true,false,true,true,false,true,true,false,false,false,true,false,true,false,true,false,true])
def px43H : Signed := ([],[false,false,true,false,false,true,false,false,true,false,true,false,true,true,true,false,false,true,false,true,false,false,true,true,false,false,true,false,false,true,true,true,true,true,false,true,false,true,true,true,false,true,false,true,true,false,true,true,false,false,false,true,false,true,false,true,false,true])
def px43a : Signed := ([true,true,true,false,true,false,false,true,false,false,true,true,false,false,true,true,true,false,true,false,false,true,true,true,true,false,true,true,true,false,true,true,false,false,true,true,false,true,true,false,false,false,true],[])
def px43b : Signed := ([false,false,false,true,true,false,false,true,false,false,true,true,false,false,true,true,true,false,true,false,false,true,true,true,true,false,true,true,true,false,true,true,false,false,true,true,false,true,true,false,false,false,true],[])
theorem px43 : Angular base px43L px43H d43 px43a px43b :=
  step_down base_pos px42 _ _ _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def px44L : Signed := ([],[false,false,false,false,true,false,false,true,true,false,false,false,true,false,false,true,false,false,true,true,false,false,false,false,true,false,false,false,false,false,true,false,true,true,false,true,true,true,true,false,false,false,false,true,false,true,false,true,false,false,true,false,true,false,true,false,false,true,false,true])
def px44H : Signed := ([],[true,true,true,true,false,false,false,true,true,false,false,false,true,false,false,true,false,false,true,true,false,false,false,false,true,false,false,false,false,false,true,false,true,true,false,true,true,true,true,false,false,false,false,true,false,true,false,true,false,false,true,false,true,false,true,false,false,true,false,true])
def px44a : Signed := ([false,false,false,true,false,true,true,false,true,true,false,false,true,true,false,false,false,true,false,true,true,false,false,false,false,true,false,false,false,true,false,false,true,true,false,false,true,false,false,true,true,true,false,true],[])
def px44b : Signed := ([true,false,false,true,false,true,true,false,true,true,false,false,true,true,false,false,false,true,false,true,true,false,false,false,false,true,false,false,false,true,false,false,true,true,false,false,true,false,false,true,true,true,false,true],[])
theorem px44 : Angular base px44L px44H d44 px44a px44b :=
  step_down base_pos px43 _ _ _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def px45L : Signed := ([],[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,false,false,false,true,true,false,false,true,true,false,false,false,false,false,false,true,true,true,true,false,true,false,true,true])
def px45H : Signed := ([],[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,false,false,false,true,true,false,false,true,true,false,false,false,false,false,false,true,true,true,true,false,true,false,true,true])
def px45a : Signed := ([true,true,true,false,true,false,false,true,false,false,true,true,false,false,true,true,true,false,true,false,false,true,true,true,true,false,true,true,true,false,true,true,false,false,true,true,false,true,true,false,false,false,true,false,true],[])
def px45b : Signed := ([false,false,false,true,true,false,false,true,false,false,true,true,false,false,true,true,true,false,true,false,false,true,true,true,true,false,true,true,true,false,true,true,false,false,true,true,false,true,true,false,false,false,true,false,true],[])
theorem px45 : Angular base px45L px45H d45 px45a px45b :=
  step_down base_pos px44 _ _ _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def px46L : Signed := ([false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,true,true,true,false,false,true,false,false,false,true],[])
def px46H : Signed := ([false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,true,true,true,false,false,true,false,false,false,true],[])
theorem px46 : Angular base px46L px46H d46 px45a px45b :=
  step_up base_pos px45 _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def px47L : Signed := ([false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,true,true,true],[])
def px47H : Signed := ([false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,true,true,true],[])
theorem px47 : Angular base px47L px47H d47 px45a px45b :=
  step_up base_pos px46 _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def px48L : Signed := ([],[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true])
def px48H : Signed := ([],[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true])
def px48a : Signed := ([false,false,false,true,false,true,true,false,true,true,false,false,true,true,false,false,false,true,false,true,true,false,false,false,false,true,false,false,false,true,false,false,true,true,false,false,true,false,false,true,true,true,false,true,false,true,true,true],[])
def px48b : Signed := ([true,false,false,true,false,true,true,false,true,true,false,false,true,true,false,false,false,true,false,true,true,false,false,false,false,true,false,false,false,true,false,false,true,true,false,false,true,false,false,true,true,true,false,true,false,true,true,true],[])
theorem px48 : Angular base px48L px48H d48 px48a px48b :=
  step_down base_pos px47 _ _ _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def px49L : Signed := ([false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true],[])
def px49H : Signed := ([false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true],[])
theorem px49 : Angular base px49L px49H d49 px48a px48b :=
  step_up base_pos px48 _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def px50L : Signed := ([false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true],[])
def px50H : Signed := ([false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true],[])
theorem px50 : Angular base px50L px50H d50 px48a px48b :=
  step_up base_pos px49 _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phi_bounds : Bounds d50 px48a px48b (CNNA.PaperELag.D TreeN.one) := by
  rw [CNNA.PaperELag.phi_eq]
  exact px50 _ (lifted_seed scale_eq three nil phi_eq_seed (by decide +kernel))

end CNNA.PaperECert
