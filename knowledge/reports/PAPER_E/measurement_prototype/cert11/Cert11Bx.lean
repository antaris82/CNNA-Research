import Cert11Scale

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperELimit CNNA.PaperETemporal CNNA.PaperFNativeBinary CNNA.PaperEExact CNNA.PaperEAngle
namespace CNNA.PaperECert

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def bx0L : Signed := ([],[true,false,false,false,true,false,false,false,false,false,true,true,true,true,false,false,false,true,false,false,true,true,true,true,false,false,false,true,true,true,false,true,false,false,false,true,true,true,false,false,true,false,true,false,true,false,true,false,true,false,true,true,true,true,true,true,true,false,false,true])
def bx0H : Signed := ([],[true,true,false,true,false,false,false,false,false,false,true,false,true,true,true,true,false,false,true,true,false,true,true,true,true,true,true,true,false,false,true,true,false,false,false,false,false,false,false,false,false,false,true,true,false,false,true,false,true,false,true,false,true,true,true,true,true,false,false,true])
theorem bx0 : Angular base bx0L bx0H unit nil unit :=
  initial _ _ _

def bx1L : Signed := ([false,false,true,true,false,true,false,true,true,false,false,false,false,true,false,false,false,true,false,false,false,true,false,true,true,true,false,true,true,false,false,false,false,true,false,false,false,false,true,true,false,false,false,true,false,true,false,false,true,true,true,true,false,true,true,true,false,true,true],[])
def bx1H : Signed := ([true,false,false,false,false,true,true,true,true,true,false,true,false,false,false,false,true,false,false,false,true,false,true,true,false,true,true,false,false,true,false,false,true,true,false,true,false,true,true,true,true,false,false,true,false,false,true,true,true,true,false,false,true,true,true,true,false,true,true],[])
theorem bx1 : Angular base bx1L bx1H d1 nil unit :=
  step_up base_pos bx0 _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def bx2L : Signed := ([],[false,false,false,true,true,true,true,false,true,false,false,true,true,false,false,false,true,true,true,true,true,true,false,false,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,true,false,false,true,true,true,true,false,false,true,true,false,false,false,true,true,false,true,true])
def bx2H : Signed := ([],[false,true,true,true,false,true,false,false,false,true,true,false,true,true,true,true,false,true,false,false,true,true,false,true,false,false,false,false,true,false,true,false,false,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true,true,true,false,true,false,false,false,true,true,false,true,true])
def bx2a : Signed := ([true,true],[])
def bx2b : Signed := ([false,false,true],[])
theorem bx2 : Angular base bx2L bx2H d2 bx2a bx2b :=
  step_down base_pos bx1 _ _ _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def bx3L : Signed := ([],[true,false,true,true,true,true,false,false,false,false,true,true,false,true,true,true,false,true,false,true,true,false,false,true,true,true,false,false,false,true,false,false,true,false,true,false,false,false,false,true,true,false,true,false,true,true,true,false,false,true,true,true,false,true,true,false,false,false,true])
def bx3H : Signed := ([],[true,true,false,false,true,true,true,false,false,true,false,false,true,true,false,false,false,false,false,false,false,true,false,false,true,false,true,true,true,true,true,false,false,false,false,false,false,false,false,true,true,false,false,true,true,true,false,false,true,false,true,true,false,true,true,false,false,false,true])
def bx3a : Signed := ([false,false,true],[])
def bx3b : Signed := ([true,false,true],[])
theorem bx3 : Angular base bx3L bx3H d3 bx3a bx3b :=
  step_down base_pos bx2 _ _ _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def bx4L : Signed := ([],[false,true,true,true,false,true,true,true,true,true,true,false,false,false,false,true,false,false,false,false,true,false,true,false,true,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,false,false,true,false,false,true,false,true,true,true,true,true,false,false,true,true,false,false,true])
def bx4H : Signed := ([],[true,true,false,true,true,true,true,false,false,true,true,false,false,false,false,false,false,true,true,true,true,true,true,true,false,false,true,true,true,false,false,true,true,true,false,true,true,false,false,false,true,false,true,false,false,false,true,true,false,true,true,true,true,false,false,true,true,false,false,true])
def bx4a : Signed := ([true,true,false,true],[])
def bx4b : Signed := ([false,false,true,true],[])
theorem bx4 : Angular base bx4L bx4H d4 bx4a bx4b :=
  step_down base_pos bx3 _ _ _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def bx5L : Signed := ([true,true,false,true,false,false,false,false,false,true,true,true,true,true,true,true,false,true,true,false,true,false,true,false,false,false,false,false,false,true,true,false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,false,true,false,false,true,false,false,true,false,false,true,true,true],[])
def bx5H : Signed := ([true,true,true,true,false,false,false,false,false,false,false,true,true,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,false,true,true,false,true,true,true,true,true,true,true,false,false,true,false,false,true,true,true,false,false,true,false,false,true,false,false,true,true,true],[])
theorem bx5 : Angular base bx5L bx5H d5 bx4a bx4b :=
  step_up base_pos bx4 _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def bx6L : Signed := ([],[true,true,true,false,false,true,false,false,false,true,false,false,false,false,false,false,true,false,false,true,false,true,true,true,true,false,true,true,true,false,false,false,false,true,false,false,false,true,true,false,false,true,false,true,false,true,true,false,true,true,false,true,true,false,false,true,true,false,true,true])
def bx6H : Signed := ([],[false,true,false,true,true,true,false,false,true,false,true,true,false,false,false,true,false,true,true,true,true,true,true,true,false,false,true,false,true,true,false,true,true,false,false,false,false,false,true,true,false,false,true,false,true,false,true,false,true,true,false,true,true,false,false,true,true,false,true,true])
def bx6a : Signed := ([false,false,true,false,true,true],[])
def bx6b : Signed := ([true,false,true,false,true,true],[])
theorem bx6 : Angular base bx6L bx6H d6 bx6a bx6b :=
  step_down base_pos bx5 _ _ _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def bx7L : Signed := ([],[true,true,false,true,true,false,false,false,true,false,true,true,true,true,false,true,false,true,true,false,false,false,false,true,false,true,true,false,true,true,false,true,false,false,false,true,false,false,false,true,true,true,true,false,false,true,false,false,false,false,false,false,false,true,true,false,false,false,true])
def bx7H : Signed := ([],[true,false,true,false,false,true,false,false,false,true,true,false,true,true,true,false,false,true,true,true,true,true,false,false,false,false,false,false,false,true,true,false,true,true,false,false,false,false,true,true,true,true,false,false,true,false,false,false,false,false,false,false,false,true,true,false,false,false,true])
def bx7a : Signed := ([true,true,false,true,false,false,true],[])
def bx7b : Signed := ([false,false,true,true,false,false,true],[])
theorem bx7 : Angular base bx7L bx7H d7 bx7a bx7b :=
  step_down base_pos bx6 _ _ _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def bx8L : Signed := ([],[false,false,true,true,true,true,true,false,true,false,false,false,true,true,false,true,true,false,true,true,true,true,true,true,false,false,true,true,false,false,true,false,true,false,false,true,true,false,false,false,false,true,true,true,true,true,false,true,false,false,true,false,false,true,false,true,true,false,false,true])
def bx8H : Signed := ([],[false,false,false,true,false,true,false,false,true,false,false,false,false,true,false,false,true,true,false,false,false,false,true,false,false,true,false,true,false,true,true,true,true,false,true,false,false,true,true,true,true,false,true,false,true,true,false,true,false,false,true,false,false,true,false,true,true,false,false,true])
def bx8a : Signed := ([false,false,true,false,true,true,false,true],[])
def bx8b : Signed := ([true,false,true,false,true,true,false,true],[])
theorem bx8 : Angular base bx8L bx8H d8 bx8a bx8b :=
  step_down base_pos bx7 _ _ _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def bx9L : Signed := ([true,false,true,false,false,false,false,true,false,true,false,true,false,true,false,true,true,true,false,true,false,true,false,false,true,true,false,true,true,false,false,true,false,false,false,false,false,true,false,false,false,false,true,true,false,false,false,true,true,false,false,false,false,true,false,false,true,true,true],[])
def bx9H : Signed := ([false,true,true,false,true,false,true,false,false,true,false,true,false,true,false,true,false,false,true,true,false,true,false,false,false,false,true,false,true,true,false,false,false,true,false,true,true,true,false,true,false,false,false,false,true,false,false,true,true,false,false,false,false,true,false,false,true,true,true],[])
theorem bx9 : Angular base bx9L bx9H d9 bx8a bx8b :=
  step_up base_pos bx8 _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def bx10L : Signed := ([],[true,false,false,false,false,false,true,false,true,false,false,false,true,false,true,false,false,true,false,true,false,true,false,true,false,false,true,true,false,false,true,true,true,true,true,true,false,false,true,true,true,true,true,true,false,true,true,false,false,true,false,true,true,false,false,true,true,false,true,true])
def bx10H : Signed := ([],[false,true,true,false,true,false,true,true,false,true,false,true,false,true,false,true,true,false,false,true,true,true,false,true,true,true,true,false,false,false,false,true,true,false,true,false,true,true,true,false,false,true,true,true,false,true,true,false,false,true,false,true,true,false,false,true,true,false,true,true])
def bx10a : Signed := ([true,true,false,true,false,false,true,false,true,true],[])
def bx10b : Signed := ([false,false,true,true,false,false,true,false,true,true],[])
theorem bx10 : Angular base bx10L bx10H d10 bx10a bx10b :=
  step_down base_pos bx9 _ _ _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def bx11L : Signed := ([],[true,true,false,true,true,false,false,false,false,false,true,true,true,false,true,false,true,true,false,true,false,true,true,false,true,false,true,true,false,false,true,false,false,false,true,true,true,true,true,true,true,false,false,true,true,true,true,true,false,false,false,false,false,true,true,false,false,false,true])
def bx11H : Signed := ([],[false,false,true,false,true,true,true,false,false,true,true,false,true,false,true,false,true,true,false,true,false,false,false,false,true,false,true,true,true,true,true,true,true,true,true,true,true,true,false,true,false,false,false,true,true,true,true,true,false,false,false,false,false,true,true,false,false,false,true])
def bx11a : Signed := ([false,false,true,false,true,true,false,true,false,false,true],[])
def bx11b : Signed := ([true,false,true,false,true,true,false,true,false,false,true],[])
theorem bx11 : Angular base bx11L bx11H d11 bx11a bx11b :=
  step_down base_pos bx10 _ _ _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def bx12L : Signed := ([false,false,true,false,true,false,true,false,true,true,false,false,false,true,false,true,false,true,false,true,true,true,true,true,false,false,true,true,true,true,false,false,true,false,false,true,true,false,false,true,false,true,true,true,true,false,true,false,false,false,true,false,false,true,false,true,true,false,false,true],[])
def bx12H : Signed := ([true,false,false,false,true,false,false,false,true,true,false,true,true,true,false,true,true,false,false,true,false,true,true,true,true,false,true,false,true,true,true,false,false,false,true,true,true,false,false,false,true,true,true,true,true,false,true,false,false,false,true,false,false,true,false,true,true,false,false,true],[])
theorem bx12 : Angular base bx12L bx12H d12 bx11a bx11b :=
  step_up base_pos bx11 _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def bx13L : Signed := ([false,true,true,false,false,false,true,true,false,false,true,true,false,false,true,true,false,false,false,true,true,true,true,true,true,true,true,false,false,true,false,true,false,false,true,true,false,true,false,false,true,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,true,true],[])
def bx13H : Signed := ([false,true,true,false,false,false,false,true,false,false,false,true,true,true,false,true,false,true,true,false,false,false,true,true,true,false,true,true,false,false,true,false,true,false,false,false,true,false,true,false,true,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,true,true],[])
theorem bx13 : Angular base bx13L bx13H d13 bx11a bx11b :=
  step_up base_pos bx12 _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def bx14L : Signed := ([],[true,true,false,false,true,true,true,false,true,true,false,false,true,true,false,false,false,true,false,true,false,false,true,true,false,false,true,false,false,false,true,false,false,true,false,true,false,true,true,false,true,true,false,false,true,true,false,false,true,true,false,false,true,false,false,true,true,true,true,true])
def bx14H : Signed := ([],[true,false,true,true,true,false,false,true,false,false,false,false,true,false,false,true,false,true,true,false,true,false,true,false,true,true,false,true,true,false,true,true,false,false,false,false,false,true,true,false,true,true,false,false,true,true,false,false,true,true,false,false,true,false,false,true,true,true,true,true])
def bx14a : Signed := ([true,true,false,true,false,false,true,false,true,true,false,true,true,true],[])
def bx14b : Signed := ([false,false,true,true,false,false,true,false,true,true,false,true,true,true],[])
theorem bx14 : Angular base bx14L bx14H d14 bx14a bx14b :=
  step_down base_pos bx13 _ _ _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def bx15L : Signed := ([false,true,false,false,false,true,false,false,false,false,true,true,false,false,true,true,true,true,true,false,true,false,false,true,true,true,false,true,false,false,true,false,false,true,false,false,true,true,true,true,true,false,false,true,false,false,false,false,false,false,false,true,true,false,true,true,true],[])
def bx15H : Signed := ([false,false,false,false,true,true,true,true,false,true,true,true,false,true,false,false,false,true,false,false,true,true,true,false,false,true,true,false,true,true,false,true,false,true,true,false,false,false,false,false,false,true,false,true,false,false,false,false,false,false,false,true,true,false,true,true,true],[])
theorem bx15 : Angular base bx15L bx15H d15 bx14a bx14b :=
  step_up base_pos bx14 _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def bx16L : Signed := ([],[true,true,true,false,true,true,false,false,true,true,false,true,false,false,false,false,true,false,true,true,true,false,true,true,false,true,true,false,false,true,true,false,true,false,true,false,true,false,false,true,false,true,true,false,false,true,false,true,false,true,false,false,true,true,true,true,true,true,false,true])
def bx16H : Signed := ([],[false,false,true,false,true,true,false,false,false,false,false,true,true,false,false,true,true,false,false,true,true,true,true,true,false,false,false,false,true,false,false,true,false,true,true,true,false,false,false,true,false,true,true,false,false,true,false,true,false,true,false,false,true,true,true,true,true,true,false,true])
def bx16a : Signed := ([false,false,true,false,true,true,false,true,false,false,true,false,false,false,true,true],[])
def bx16b : Signed := ([true,false,true,false,true,true,false,true,false,false,true,false,false,false,true,true],[])
theorem bx16 : Angular base bx16L bx16H d16 bx16a bx16b :=
  step_down base_pos bx15 _ _ _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def bx17L : Signed := ([false,false,true,true,false,false,false,false,true,false,true,false,false,true,false,true,false,true,false,false,false,true,true,false,true,true,true,false,true,true,true,true,false,false,false,false,false,false,true,false,false,false,false,false,true,false,false,true,true,false,false,false,true,true,false,true,true,false,true],[])
def bx17H : Signed := ([false,true,false,true,true,false,true,true,false,true,true,false,false,false,false,true,true,false,false,false,false,false,true,true,false,false,true,false,false,false,true,true,true,false,true,false,false,false,true,false,false,false,false,false,true,false,false,true,true,false,false,false,true,true,false,true,true,false,true],[])
theorem bx17 : Angular base bx17L bx17H d17 bx16a bx16b :=
  step_up base_pos bx16 _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def bx18L : Signed := ([true,true,false,true,false,false,false,true,false,true,false,true,true,false,false,true,true,false,false,false,true,true,true,false,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,true,true,false,true,true,true,true,true,false,false,false,true,true,false,true,false,false,true,false,true,true],[])
def bx18H : Signed := ([true,false,true,true,true,false,false,false,false,false,true,true,false,true,false,true,false,false,false,true,true,true,false,true,true,true,true,false,false,false,true,true,true,true,false,true,false,false,true,true,true,false,true,true,true,true,true,false,false,false,true,true,false,true,false,false,true,false,true,true],[])
theorem bx18 : Angular base bx18L bx18H d18 bx16a bx16b :=
  step_up base_pos bx17 _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def bx19L : Signed := ([],[false,false,false,false,false,true,true,false,false,false,false,true,false,false,false,false,false,true,false,false,false,true,false,true,true,true,false,false,false,true,true,false,false,false,false,false,false,false,true,false,true,false,false,false,true,true,true,true,false,true,true,false,false,false,true,false,true,true,true,true])
def bx19H : Signed := ([],[false,false,true,true,false,false,false,false,false,true,false,true,true,false,true,true,true,false,true,false,false,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,true,false,false,false,true,true,true,true,false,true,true,false,false,false,true,false,true,true,true,true])
def bx19a : Signed := ([true,true,false,true,false,false,true,false,true,true,false,true,true,true,false,false,true,true,true],[])
def bx19b : Signed := ([false,false,true,true,false,false,true,false,true,true,false,true,true,true,false,false,true,true,true],[])
theorem bx19 : Angular base bx19L bx19H d19 bx19a bx19b :=
  step_down base_pos bx18 _ _ _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def bx20L : Signed := ([false,false,false,false,false,false,true,true,true,false,true,false,false,false,true,true,true,true,true,true,true,false,false,true,false,true,true,false,false,false,true,true,false,false,true,true,false,false,true,true,false,false,false,false,false,true,false,true,true,true,true,false,false,true,true,false,false,true],[])
def bx20H : Signed := ([false,false,false,false,false,true,false,true,false,true,false,false,false,true,true,true,false,false,false,false,true,true,false,false,true,false,false,true,false,true,true,false,true,false,true,true,false,false,true,true,false,false,false,false,false,true,false,true,true,true,true,false,false,true,true,false,false,true],[])
theorem bx20 : Angular base bx20L bx20H d20 bx19a bx19b :=
  step_up base_pos bx19 _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def bx21L : Signed := ([],[true,true,false,false,true,false,true,true,false,false,true,false,true,true,false,true,false,true,false,false,true,false,true,false,false,false,false,false,true,false,true,true,false,false,true,false,false,false,true,true,true,false,false,true,true,false,true,false,false,true,false,false,false,true,false,false,false,false,true,true])
def bx21H : Signed := ([],[false,true,false,true,false,true,false,false,true,false,true,true,true,true,false,true,true,true,false,true,true,true,false,true,false,true,false,true,true,false,false,true,false,false,true,false,false,false,true,true,true,false,false,true,true,false,true,false,false,true,false,false,false,true,false,false,false,false,true,true])
def bx21a : Signed := ([false,false,true,false,true,true,false,true,false,false,true,false,false,false,true,true,false,false,false,true,true],[])
def bx21b : Signed := ([true,false,true,false,true,true,false,true,false,false,true,false,false,false,true,true,false,false,false,true,true],[])
theorem bx21 : Angular base bx21L bx21H d21 bx21a bx21b :=
  step_down base_pos bx20 _ _ _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def bx22L : Signed := ([],[true,true,true,true,true,false,false,true,true,true,false,false,true,true,true,true,false,true,false,false,false,true,true,false,true,false,true,true,false,false,false,false,true,false,true,true,false,true,true,false,false,false,false,true,false,true,false,true,true,true,true,true,false,false,false,true,true,false,true])
def bx22H : Signed := ([],[false,true,false,true,true,false,false,true,true,false,false,false,false,false,true,false,true,true,true,false,true,false,true,true,false,true,true,false,false,true,true,true,false,false,true,true,false,true,true,false,false,false,false,true,false,true,false,true,true,true,true,true,false,false,false,true,true,false,true])
def bx22a : Signed := ([true,true,false,true,false,false,true,false,true,true,false,true,true,true,false,false,true,true,true,false,false,true],[])
def bx22b : Signed := ([false,false,true,true,false,false,true,false,true,true,false,true,true,true,false,false,true,true,true,false,false,true],[])
theorem bx22 : Angular base bx22L bx22H d22 bx22a bx22b :=
  step_down base_pos bx21 _ _ _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def bx23L : Signed := ([],[false,true,false,true,true,true,false,false,false,true,true,false,false,false,false,false,true,true,true,true,true,true,true,false,true,false,false,true,true,false,true,true,false,true,false,false,false,true,true,false,true,true,true,true,false,true,true,false,true,true,false,false,false,true,false,false,true,false,false,true])
def bx23H : Signed := ([],[true,true,true,false,false,false,false,true,true,true,true,true,false,false,true,true,true,true,true,true,true,false,false,true,false,false,false,true,false,false,true,true,false,true,false,false,false,true,true,false,true,true,true,true,false,true,true,false,true,true,false,false,false,true,false,false,true,false,false,true])
def bx23a : Signed := ([false,false,true,false,true,true,false,true,false,false,true,false,false,false,true,true,false,false,false,true,true,false,true],[])
def bx23b : Signed := ([true,false,true,false,true,true,false,true,false,false,true,false,false,false,true,true,false,false,false,true,true,false,true],[])
theorem bx23 : Angular base bx23L bx23H d23 bx23a bx23b :=
  step_down base_pos bx22 _ _ _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def bx24L : Signed := ([],[true,false,true,false,true,true,true,false,false,true,true,false,false,true,false,false,true,true,true,true,false,false,false,true,true,false,false,true,false,true,true,false,false,true,false,false,true,true,true,false,true,false,false,false,true,true,false,true,false,false,false,true,false,true,true,false,true,true,true])
def bx24H : Signed := ([],[true,true,false,true,false,false,true,false,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,false,false,false,false,false,true,true,false,false,true,false,false,true,true,true,false,true,false,false,false,true,true,false,true,false,false,false,true,false,true,true,false,true,true,true])
def bx24a : Signed := ([true,true,false,true,false,false,true,false,true,true,false,true,true,true,false,false,true,true,true,false,false,true,false,true],[])
def bx24b : Signed := ([false,false,true,true,false,false,true,false,true,true,false,true,true,true,false,false,true,true,true,false,false,true,false,true],[])
theorem bx24 : Angular base bx24L bx24H d24 bx24a bx24b :=
  step_down base_pos bx23 _ _ _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def bx25L : Signed := ([true,false,true,false,true,false,false,false,false,false,false,false,true,true,false,false,true,false,true,true,true,false,false,true,false,true,true,true,true,true,true,true,true,false,false,false,true,true,false,false,false,true,true,true,false,false,true,false,false,true,false,true,false,false,true,false,false,false,false,true],[])
def bx25H : Signed := ([true,true,false,false,true,false,true,false,true,true,true,true,false,false,true,false,false,true,false,false,false,false,false,false,true,true,false,false,false,false,false,false,false,true,false,false,true,true,false,false,false,true,true,true,false,false,true,false,false,true,false,true,false,false,true,false,false,false,false,true],[])
theorem bx25 : Angular base bx25L bx25H d25 bx24a bx24b :=
  step_up base_pos bx24 _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def bx26L : Signed := ([],[true,false,false,true,true,false,true,true,true,true,false,true,true,false,false,true,false,false,false,true,false,true,false,false,false,true,true,true,true,true,true,false,true,true,true,true,false,true,false,false,false,false,false,false,false,true,false,true,false,false,false,false,true,true,true,true,true,false,true,true])
def bx26H : Signed := ([],[true,true,false,true,false,true,false,true,false,true,false,false,false,false,true,true,true,false,true,false,false,true,true,true,false,false,true,true,true,true,true,false,true,true,true,true,false,true,false,false,false,false,false,false,false,true,false,true,false,false,false,false,true,true,true,true,true,false,true,true])
def bx26a : Signed := ([false,false,true,false,true,true,false,true,false,false,true,false,false,false,true,true,false,false,false,true,true,false,true,false,true,true],[])
def bx26b : Signed := ([true,false,true,false,true,true,false,true,false,false,true,false,false,false,true,true,false,false,false,true,true,false,true,false,true,true],[])
theorem bx26 : Angular base bx26L bx26H d26 bx26a bx26b :=
  step_down base_pos bx25 _ _ _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def bx27L : Signed := ([],[false,false,true,false,false,false,false,true,false,false,true,true,false,true,false,false,true,false,true,true,false,true,false,false,true,true,false,false,true,true,false,false,false,false,true,false,true,true,false,true,false,true,false,false,false,false,true,false,true,true,true,true,false,false,false,false,false,false,true])
def bx27H : Signed := ([],[true,true,true,false,true,true,true,true,false,false,false,false,true,false,false,false,true,true,true,true,false,true,true,true,true,false,false,false,true,true,false,false,false,false,true,false,true,true,false,true,false,true,false,false,false,false,true,false,true,true,true,true,false,false,false,false,false,false,true])
def bx27a : Signed := ([true,true,false,true,false,false,true,false,true,true,false,true,true,true,false,false,true,true,true,false,false,true,false,true,false,false,true],[])
def bx27b : Signed := ([false,false,true,true,false,false,true,false,true,true,false,true,true,true,false,false,true,true,true,false,false,true,false,true,false,false,true],[])
theorem bx27 : Angular base bx27L bx27H d27 bx27a bx27b :=
  step_down base_pos bx26 _ _ _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def bx28L : Signed := ([],[true,false,false,false,false,true,true,true,true,false,true,true,true,false,false,true,true,false,false,false,false,false,true,false,false,true,true,false,true,true,true,true,true,false,true,false,false,true,false,false,false,true,false,true,false,false,false,false,false,true,true,false,false,false,true,true,true,false,false,true])
def bx28H : Signed := ([],[false,true,false,false,true,false,false,false,true,false,true,true,false,true,true,false,true,true,true,true,true,true,false,true,true,false,true,false,true,true,true,true,true,false,true,false,false,true,false,false,false,true,false,true,false,false,false,false,false,true,true,false,false,false,true,true,true,false,false,true])
def bx28a : Signed := ([false,false,true,false,true,true,false,true,false,false,true,false,false,false,true,true,false,false,false,true,true,false,true,false,true,true,false,true],[])
def bx28b : Signed := ([true,false,true,false,true,true,false,true,false,false,true,false,false,false,true,true,false,false,false,true,true,false,true,false,true,true,false,true],[])
theorem bx28 : Angular base bx28L bx28H d28 bx28a bx28b :=
  step_down base_pos bx27 _ _ _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def bx29L : Signed := ([],[false,false,true,false,false,true,true,false,true,true,false,true,true,true,true,false,false,false,true,true,true,true,false,true,false,false,true,false,false,true,false,false,false,true,false,true,false,false,false,false,false,true,true,false,false,false,true,true,false,true,true,true,false,false,false,false,true,true,true])
def bx29H : Signed := ([],[false,true,true,false,true,false,false,false,false,true,false,false,true,true,false,true,false,true,false,false,true,true,true,false,false,false,true,false,false,true,false,false,false,true,false,true,false,false,false,false,false,true,true,false,false,false,true,true,false,true,true,true,false,false,false,false,true,true,true])
def bx29a : Signed := ([true,true,false,true,false,false,true,false,true,true,false,true,true,true,false,false,true,true,true,false,false,true,false,true,false,false,true,false,true],[])
def bx29b : Signed := ([false,false,true,true,false,false,true,false,true,true,false,true,true,true,false,false,true,true,true,false,false,true,false,true,false,false,true,false,true],[])
theorem bx29 : Angular base bx29L bx29H d29 bx29a bx29b :=
  step_down base_pos bx28 _ _ _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def bx30L : Signed := ([false,true,true,false,false,false,false,true,true,true,false,false,false,false,true,true,false,true,false,true,false,false,true,false,false,false,false,false,true,false,false,true,true,false,false,true,false,true,false,true,true,false,false,false,false,false,true,false,true,false,true,false,true,true,true,false,false,false,false,true],[])
def bx30H : Signed := ([false,true,true,false,true,true,false,true,false,false,false,true,false,true,false,true,true,false,true,true,false,true,true,false,false,false,false,false,true,false,false,true,true,false,false,true,false,true,false,true,true,false,false,false,false,false,true,false,true,false,true,false,true,true,true,false,false,false,false,true],[])
theorem bx30 : Angular base bx30L bx30H d30 bx29a bx29b :=
  step_up base_pos bx29 _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def bx31L : Signed := ([false,false,true,true,false,false,false,false,true,true,false,false,false,false,false,false,true,false,false,false,true,true,true,true,true,false,false,true,true,true,false,false,false,true,false,true,true,false,true,true,true,false,true,true,false,true,true,true,false,false,true,true,true,true,true,true,true,false,true,true],[])
def bx31H : Signed := ([true,true,false,false,true,false,false,true,true,false,true,true,true,true,true,true,false,true,false,true,true,true,true,true,true,false,false,true,true,true,false,false,false,true,false,true,true,false,true,true,true,false,true,true,false,true,true,true,false,false,true,true,true,true,true,true,true,false,true,true],[])
theorem bx31 : Angular base bx31L bx31H d31 bx29a bx29b :=
  step_up base_pos bx30 _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def bx32L : Signed := ([],[true,true,false,true,false,true,false,false,true,true,true,true,false,true,true,true,false,false,false,false,false,true,true,false,true,false,true,false,true,true,true,true,true,true,true,false,true,false,true,false,false,false,true,false,false,true,false,false,true,false,true,true,true,true,true,false,true,true,true,true])
def bx32H : Signed := ([],[false,true,true,false,true,true,true,false,true,true,false,true,true,false,true,false,false,true,true,true,true,false,true,false,true,false,true,false,true,true,true,true,true,true,true,false,true,false,true,false,false,false,true,false,false,true,false,false,true,false,true,true,true,true,true,false,true,true,true,true])
def bx32a : Signed := ([false,false,true,false,true,true,false,true,false,false,true,false,false,false,true,true,false,false,false,true,true,false,true,false,true,true,false,true,false,true,true,true],[])
def bx32b : Signed := ([true,false,true,false,true,true,false,true,false,false,true,false,false,false,true,true,false,false,false,true,true,false,true,false,true,true,false,true,false,true,true,true],[])
theorem bx32 : Angular base bx32L bx32H d32 bx32a bx32b :=
  step_down base_pos bx31 _ _ _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def bx33L : Signed := ([],[false,true,true,false,false,false,true,false,false,false,true,false,false,false,true,true,false,true,true,false,true,true,true,false,false,true,false,false,false,false,false,false,false,false,true,true,true,true,false,false,true,true,true,true,false,true,false,true,true,false,true,false,false,false,false,false,false,true])
def bx33H : Signed := ([],[false,false,true,true,true,false,true,false,true,true,false,true,false,true,false,true,true,false,false,false,true,true,true,false,false,true,false,false,false,false,false,false,false,false,true,true,true,true,false,false,true,true,true,true,false,true,false,true,true,false,true,false,false,false,false,false,false,true])
def bx33a : Signed := ([true,true,false,true,false,false,true,false,true,true,false,true,true,true,false,false,true,true,true,false,false,true,false,true,false,false,true,false,true,false,false,false,true],[])
def bx33b : Signed := ([false,false,true,true,false,false,true,false,true,true,false,true,true,true,false,false,true,true,true,false,false,true,false,true,false,false,true,false,true,false,false,false,true],[])
theorem bx33 : Angular base bx33L bx33H d33 bx33a bx33b :=
  step_down base_pos bx32 _ _ _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def bx34L : Signed := ([],[false,false,true,false,false,true,false,false,false,true,true,true,true,false,false,true,false,false,false,true,false,false,false,true,true,false,true,false,false,true,false,false,false,true,true,false,true,false,false,true,true,false,false,true,true,false,false,false,true,true,false,false,true,false,false,true,false,true,false,true])
def bx34H : Signed := ([],[false,true,false,true,false,false,false,true,false,false,false,false,true,true,false,true,false,true,true,false,false,false,false,true,true,false,true,false,false,true,false,false,false,true,true,false,true,false,false,true,true,false,false,true,true,false,false,false,true,true,false,false,true,false,false,true,false,true,false,true])
def bx34a : Signed := ([false,false,true,false,true,true,false,true,false,false,true,false,false,false,true,true,false,false,false,true,true,false,true,false,true,true,false,true,false,true,true,true,false,true],[])
def bx34b : Signed := ([true,false,true,false,true,true,false,true,false,false,true,false,false,false,true,true,false,false,false,true,true,false,true,false,true,true,false,true,false,true,true,true,false,true],[])
theorem bx34 : Angular base bx34L bx34H d34 bx34a bx34b :=
  step_down base_pos bx33 _ _ _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def bx35L : Signed := ([],[true,true,true,true,true,false,false,false,true,true,true,true,true,false,true,false,false,true,true,false,false,true,true,false,false,true,false,true,false,false,false,true,true,true,false,true,false,false,false,false,false,true,true,true,false,false,false,true,false,true,true,false,true,false,false,true,false,true,true])
def bx35H : Signed := ([],[false,true,true,true,false,true,true,false,true,true,false,false,true,true,false,false,true,false,true,false,false,true,true,false,false,true,false,true,false,false,false,true,true,true,false,true,false,false,false,false,false,true,true,true,false,false,false,true,false,true,true,false,true,false,false,true,false,true,true])
def bx35a : Signed := ([true,true,false,true,false,false,true,false,true,true,false,true,true,true,false,false,true,true,true,false,false,true,false,true,false,false,true,false,true,false,false,false,true,false,true],[])
def bx35b : Signed := ([false,false,true,true,false,false,true,false,true,true,false,true,true,true,false,false,true,true,true,false,false,true,false,true,false,false,true,false,true,false,false,false,true,false,true],[])
theorem bx35 : Angular base bx35L bx35H d35 bx35a bx35b :=
  step_down base_pos bx34 _ _ _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def bx36L : Signed := ([],[true,true,false,true,true,false,false,false,true,false,false,false,true,false,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true,false,false,false,false,true,true,true,true,false,false,false,false,true,false,false,false,true,true,false,true,false,true,true,false,true,false,true,false,false,false,true])
def bx36H : Signed := ([],[true,false,true,false,true,true,true,true,false,true,true,false,false,false,true,false,false,true,true,false,true,true,true,false,false,true,true,false,true,false,false,false,false,true,true,true,true,false,false,false,false,true,false,false,false,true,true,false,true,false,true,true,false,true,false,true,false,false,false,true])
def bx36a : Signed := ([false,false,true,false,true,true,false,true,false,false,true,false,false,false,true,true,false,false,false,true,true,false,true,false,true,true,false,true,false,true,true,true,false,true,false,true],[])
def bx36b : Signed := ([true,false,true,false,true,true,false,true,false,false,true,false,false,false,true,true,false,false,false,true,true,false,true,false,true,true,false,true,false,true,true,true,false,true,false,true],[])
theorem bx36 : Angular base bx36L bx36H d36 bx36a bx36b :=
  step_down base_pos bx35 _ _ _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def bx37L : Signed := ([],[true,false,false,true,true,false,false,true,true,true,true,false,false,false,true,true,false,false,true,true,false,true,false,true,false,false,false,false,false,false,false,true,true,false,false,true,true,true,false,false,false,false,true,false,false,true,true,false,true,true,true,false,false,true,false,true,true,true,true])
def bx37H : Signed := ([],[true,true,true,false,false,true,true,false,true,true,true,true,true,true,true,false,false,false,true,true,false,true,false,true,false,false,false,false,false,false,false,true,true,false,false,true,true,true,false,false,false,false,true,false,false,true,true,false,true,true,true,false,false,true,false,true,true,true,true])
def bx37a : Signed := ([true,true,false,true,false,false,true,false,true,true,false,true,true,true,false,false,true,true,true,false,false,true,false,true,false,false,true,false,true,false,false,false,true,false,true,false,true],[])
def bx37b : Signed := ([false,false,true,true,false,false,true,false,true,true,false,true,true,true,false,false,true,true,true,false,false,true,false,true,false,false,true,false,true,false,false,false,true,false,true,false,true],[])
theorem bx37 : Angular base bx37L bx37H d37 bx37a bx37b :=
  step_down base_pos bx36 _ _ _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def bx38L : Signed := ([],[false,true,true,false,true,false,false,false,true,true,false,false,false,true,false,false,false,false,true,false,true,false,false,false,false,false,true,false,true,true,true,true,false,true,false,true,false,false,true,true,true,false,true,false,true,false,true,true,true,true,false,true,false,true,false,false,false,false,false,true])
def bx38H : Signed := ([],[true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,false,true,false,false,false,false,false,true,false,true,true,true,true,false,true,false,true,false,false,true,true,true,false,true,false,true,false,true,true,true,true,false,true,false,true,false,false,false,false,false,true])
def bx38a : Signed := ([false,false,true,false,true,true,false,true,false,false,true,false,false,false,true,true,false,false,false,true,true,false,true,false,true,true,false,true,false,true,true,true,false,true,false,true,false,true],[])
def bx38b : Signed := ([true,false,true,false,true,true,false,true,false,false,true,false,false,false,true,true,false,false,false,true,true,false,true,false,true,true,false,true,false,true,true,true,false,true,false,true,false,true],[])
theorem bx38 : Angular base bx38L bx38H d38 bx38a bx38b :=
  step_down base_pos bx37 _ _ _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def bx39L : Signed := ([true,false,false,false,true,false,false,false,false,false,true,false,false,false,false,false,false,false,true,false,true,false,false,true,true,true,false,false,true,false,false,false,true,false,false,false,false,false,true,true,false,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,true,true,true],[])
def bx39H : Signed := ([true,false,true,true,false,true,true,true,true,false,true,false,true,false,false,false,false,false,true,false,true,false,false,true,true,true,false,false,true,false,false,false,true,false,false,false,false,false,true,true,false,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,true,true,true],[])
theorem bx39 : Angular base bx39L bx39H d39 bx38a bx38b :=
  step_up base_pos bx38 _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def bx40L : Signed := ([],[true,true,true,false,false,true,false,false,false,true,true,true,true,true,true,true,true,false,false,true,true,false,true,true,true,true,false,true,false,true,true,true,false,false,false,false,false,false,false,true,true,true,true,true,true,false,true,true,false,false,true,false,true,false,true,true,true,false,true,true])
def bx40H : Signed := ([],[true,false,true,true,true,true,true,true,false,false,false,true,true,true,true,true,true,false,false,true,true,false,true,true,true,true,false,true,false,true,true,true,false,false,false,false,false,false,false,true,true,true,true,true,true,false,true,true,false,false,true,false,true,false,true,true,true,false,true,true])
def bx40a : Signed := ([true,true,false,true,false,false,true,false,true,true,false,true,true,true,false,false,true,true,true,false,false,true,false,true,false,false,true,false,true,false,false,false,true,false,true,false,true,false,true,true],[])
def bx40b : Signed := ([false,false,true,true,false,false,true,false,true,true,false,true,true,true,false,false,true,true,true,false,false,true,false,true,false,false,true,false,true,false,false,false,true,false,true,false,true,false,true,true],[])
theorem bx40 : Angular base bx40L bx40H d40 bx40a bx40b :=
  step_down base_pos bx39 _ _ _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def bx41L : Signed := ([],[false,true,true,false,true,true,true,true,false,false,false,false,false,false,true,true,false,true,true,false,false,true,true,true,false,true,true,true,true,true,false,false,true,true,true,true,false,false,true,false,true,false,false,false,false,false,true,false,false,true,false,true,false,true,false,false,false,false,true])
def bx41H : Signed := ([],[false,true,false,false,false,false,false,false,false,false,true,true,true,true,false,true,false,true,true,false,false,true,true,true,false,true,true,true,true,true,false,false,true,true,true,true,false,false,true,false,true,false,false,false,false,false,true,false,false,true,false,true,false,true,false,false,false,false,true])
def bx41a : Signed := ([false,false,true,false,true,true,false,true,false,false,true,false,false,false,true,true,false,false,false,true,true,false,true,false,true,true,false,true,false,true,true,true,false,true,false,true,false,true,false,false,true],[])
def bx41b : Signed := ([true,false,true,false,true,true,false,true,false,false,true,false,false,false,true,true,false,false,false,true,true,false,true,false,true,true,false,true,false,true,true,true,false,true,false,true,false,true,false,false,true],[])
theorem bx41 : Angular base bx41L bx41H d41 bx41a bx41b :=
  step_down base_pos bx40 _ _ _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def bx42L : Signed := ([true,false,false,false,true,true,false,true,false,true,false,false,false,true,true,true,true,true,false,false,false,true,false,true,false,true,true,false,false,false,false,true,true,false,false,true,true,false,false,true,true,true,true,false,true,true,true,true,false,true,false,true,true,true,false,true,true,false,false,true],[])
def bx42H : Signed := ([false,true,false,true,true,true,false,true,false,false,true,false,false,true,true,true,true,true,false,false,false,true,false,true,false,true,true,false,false,false,false,true,true,false,false,true,true,false,false,true,true,true,true,false,true,true,true,true,false,true,false,true,true,true,false,true,true,false,false,true],[])
theorem bx42 : Angular base bx42L bx42H d42 bx41a bx41b :=
  step_up base_pos bx41 _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def bx43L : Signed := ([],[false,false,false,false,true,true,true,false,true,false,true,true,false,true,false,false,false,false,true,false,true,true,true,false,false,true,false,true,true,false,false,true,false,true,false,true,false,true,true,false,true,true,false,false,false,true,true,true,false,false,false,true,true,false,true,false,false,true,true,true])
def bx43H : Signed := ([],[true,true,true,true,true,false,true,true,false,false,true,true,false,true,false,false,false,false,true,false,true,true,true,false,false,true,false,true,true,false,false,true,false,true,false,true,false,true,true,false,true,true,false,false,false,true,true,true,false,false,false,true,true,false,true,false,false,true,true,true])
def bx43a : Signed := ([true,true,false,true,false,false,true,false,true,true,false,true,true,true,false,false,true,true,true,false,false,true,false,true,false,false,true,false,true,false,false,false,true,false,true,false,true,false,true,true,false,true,true],[])
def bx43b : Signed := ([false,false,true,true,false,false,true,false,true,true,false,true,true,true,false,false,true,true,true,false,false,true,false,true,false,false,true,false,true,false,false,false,true,false,true,false,true,false,true,true,false,true,true],[])
theorem bx43 : Angular base bx43L bx43H d43 bx43a bx43b :=
  step_down base_pos bx42 _ _ _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def bx44L : Signed := ([true,false,true,true,false,false,true,false,false,false,false,true,false,false,true,false,true,true,true,false,false,true,true,true,true,false,true,true,true,true,true,true,false,true,false,true,true,false,false,true,false,false,false,false,false,true,true,true,false,true,false,false,false,true,false,true,true,true],[])
def bx44H : Signed := ([true,true,false,true,false,true,true,true,false,false,false,true,false,false,true,false,true,true,true,false,false,true,true,true,true,false,true,true,true,true,true,true,false,true,false,true,true,false,false,true,false,false,false,false,false,true,true,true,false,true,false,false,false,true,false,true,true,true],[])
theorem bx44 : Angular base bx44L bx44H d44 bx43a bx43b :=
  step_up base_pos bx43 _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def bx45L : Signed := ([true,true,true,true,true,true,false,true,true,false,false,false,false,false,false,false,true,true,true,false,false,true,false,false,false,true,true,true,true,true,false,true,true,true,true,false,true,false,true,true,false,true,true,false,true,false,false,true,false,false,false,true,false,false,false,true,false,false,true,true],[])
def bx45H : Signed := ([true,false,false,false,true,true,true,true,true,false,false,false,false,false,false,false,true,true,true,false,false,true,false,false,false,true,true,true,true,true,false,true,true,true,true,false,true,false,true,true,false,true,true,false,true,false,false,true,false,false,false,true,false,false,false,true,false,false,true,true],[])
theorem bx45 : Angular base bx45L bx45H d45 bx43a bx43b :=
  step_up base_pos bx44 _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def bx46L : Signed := ([],[true,true,false,false,true,true,false,true,true,true,false,true,false,true,false,false,false,false,false,false,true,false,false,false,true,true,true,false,false,true,false,false,true,true,true,false,true,true,false,false,false,true,false,true,false,false,true,true,true,true,false,true,true,false,false,false,true,true,true,true])
def bx46H : Signed := ([],[false,true,true,false,false,true,false,true,true,true,false,true,false,true,false,false,false,false,false,false,true,false,false,false,true,true,true,false,false,true,false,false,true,true,true,false,true,true,false,false,false,true,false,true,false,false,true,true,true,true,false,true,true,false,false,false,true,true,true,true])
def bx46a : Signed := ([false,false,true,false,true,true,false,true,false,false,true,false,false,false,true,true,false,false,false,true,true,false,true,false,true,true,false,true,false,true,true,true,false,true,false,true,false,true,false,false,true,false,false,true,true,true],[])
def bx46b : Signed := ([true,false,true,false,true,true,false,true,false,false,true,false,false,false,true,true,false,false,false,true,true,false,true,false,true,true,false,true,false,true,true,true,false,true,false,true,false,true,false,false,true,false,false,true,true,true],[])
theorem bx46 : Angular base bx46L bx46H d46 bx46a bx46b :=
  step_down base_pos bx45 _ _ _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def bx47L : Signed := ([true,false,false,false,true,true,true,false,false,true,false,true,false,false,false,true,true,true,false,false,true,true,false,true,false,true,true,false,false,true,true,false,false,false,true,false,true,false,true,true,true,false,true,false,false,true,false,true,true,true,false,true,false,true,false,true,false,true],[])
def bx47H : Signed := ([false,false,true,false,false,false,false,true,false,true,false,true,false,false,false,true,true,true,false,false,true,true,false,true,false,true,true,false,false,true,true,false,false,false,true,false,true,false,true,true,true,false,true,false,false,true,false,true,true,true,false,true,false,true,false,true,false,true],[])
theorem bx47 : Angular base bx47L bx47H d47 bx46a bx46b :=
  step_up base_pos bx46 _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def bx48L : Signed := ([],[false,false,true,false,true,true,false,true,false,true,true,false,true,true,false,true,true,true,false,true,false,false,true,false,true,false,false,true,true,false,true,false,true,true,false,true,true,false,true,false,true,false,false,false,true,true,false,true,false,false,false,true,true,true,false,false,false,false,true,true])
def bx48H : Signed := ([],[false,true,true,true,false,true,false,true,false,true,true,false,true,true,false,true,true,true,false,true,false,false,true,false,true,false,false,true,true,false,true,false,true,true,false,true,true,false,true,false,true,false,false,false,true,true,false,true,false,false,false,true,true,true,false,false,false,false,true,true])
def bx48a : Signed := ([true,true,false,true,false,false,true,false,true,true,false,true,true,true,false,false,true,true,true,false,false,true,false,true,false,false,true,false,true,false,false,false,true,false,true,false,true,false,true,true,false,true,true,false,false,false,true,true],[])
def bx48b : Signed := ([false,false,true,true,false,false,true,false,true,true,false,true,true,true,false,false,true,true,true,false,false,true,false,true,false,false,true,false,true,false,false,false,true,false,true,false,true,false,true,true,false,true,true,false,false,false,true,true],[])
theorem bx48 : Angular base bx48L bx48H d48 bx48a bx48b :=
  step_down base_pos bx47 _ _ _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def bx49L : Signed := ([],[false,false,false,true,false,true,false,false,true,false,true,true,true,true,false,true,false,true,false,true,false,true,true,true,false,false,false,true,true,true,true,false,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,true])
def bx49H : Signed := ([],[true,false,true,false,false,true,false,false,true,false,true,true,true,true,false,true,false,true,false,true,false,true,true,true,false,false,false,true,true,true,true,false,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,false,true])
def bx49a : Signed := ([false,false,true,false,true,true,false,true,false,false,true,false,false,false,true,true,false,false,false,true,true,false,true,false,true,true,false,true,false,true,true,true,false,true,false,true,false,true,false,false,true,false,false,true,true,true,false,false,true],[])
def bx49b : Signed := ([true,false,true,false,true,true,false,true,false,false,true,false,false,false,true,true,false,false,false,true,true,false,true,false,true,true,false,true,false,true,true,true,false,true,false,true,false,true,false,false,true,false,false,true,true,true,false,false,true],[])
theorem bx49 : Angular base bx49L bx49H d49 bx49a bx49b :=
  step_down base_pos bx48 _ _ _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def bx50L : Signed := ([true,true,true,false,true,true,false,true,true,false,false,true,false,true,true,true,false,false,false,true,true,true,true,true,false,true,false,false,true,false,true,true,true,false,false,true,false,true,false,true,true,true,true,true,true,true,true,false,false,true,false,true,false,true,false,false,true,false,false,true],[])
def bx50H : Signed := ([false,false,false,true,true,true,false,true,true,false,false,true,false,true,true,true,false,false,false,true,true,true,true,true,false,true,false,false,true,false,true,true,true,false,false,true,false,true,false,true,true,true,true,true,true,true,true,false,false,true,false,true,false,true,false,false,true,false,false,true],[])
theorem bx50 : Angular base bx50L bx50H d50 bx49a bx49b :=
  step_up base_pos bx49 _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem beta_bounds : Bounds d50 bx49a bx49b beta :=
  bx50 _ (lifted_seed scale_eq (opp three) two beta_eq_seed (by decide +kernel))

end CNNA.PaperECert
