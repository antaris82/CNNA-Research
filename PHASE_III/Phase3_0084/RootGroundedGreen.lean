import LocalStar.GreenCore

open CSR CRing TField TOField ListOps
namespace LocalStar.Rootless
open FTree Ground Shunt Green

section
variable (q N : TreeN)
local notation "T" => (Tfull q N)
local notation "g" => (natCast (K := QStar) q)
local notation "H" => (actS T (levelShunt N g))
local notation "z" => ([] : Word (Child q))

def p3chCoreSolve (j : Word (Child q) → QStar) (x : Word (Child q)) : QStar :=
  sumL (Tfull q N).verts (fun y => j y * gcol N g y x)

theorem p3ch_core_solve (hq : TreeN.PathLT TreeN.zero q) (j : Word (Child q) → QStar)
    (x : Word (Child q)) (hx : InL x (Tfull q N).verts) : H (p3chCoreSolve q N j) x = j x := by
  unfold p3chCoreSolve
  rw [actS_sumL]
  calc
    _ = sumL (Tfull q N).verts (fun y => j y * pt y x) := by
      apply sumL_congr
      intro y hy
      rw [actS_smul,gcol_act hq (natCast_pos hq) hy hx]
    _ = _ := by
      rw [@sumL_congr _ _ _ (fun y => pt x y * j y) (fun y _ => by rw [pt_comm y x,mul_comm])]
      exact sumL_pt_mem (Tfull q N).nodup hx j

def p3chRootGreen : Word (Child q) → QStar := gcol N g z

theorem p3ch_root_green_positive (hq : TreeN.PathLT TreeN.zero q) : 𝟘 < p3chRootGreen q N z := by
  have hz : InL z (Tfull q N).verts := (Tfull_mem N z).mpr (TreeN.zero_le N)
  have hs := levelShunt_nonneg T N (natCast_nonneg q)
  have hv := (harmS_spec hs (sing_nonempty hz) (pt z)).1 z hz (decide_eq_true rfl)
  unfold p3chRootGreen gcol hsing
  rw [hv,pt_self,mul_one]
  exact inv_pos (csing_pos hq (natCast_pos hq) hz)

def p3chRootGroundAction (a : Word (Child q) → QStar) (x : Word (Child q)) : QStar :=
  H a x + pt z x * a z

def p3chGroundCoefficient (j : Word (Child q) → QStar) : QStar :=
  p3chCoreSolve q N j z * inv (𝟙 + p3chRootGreen q N z)

def p3chRootGroundSolve (j : Word (Child q) → QStar) (x : Word (Child q)) : QStar :=
  p3chCoreSolve q N j x + -(p3chGroundCoefficient q N j * p3chRootGreen q N x)

private theorem rootCoefficient (hq : TreeN.PathLT TreeN.zero q) (j : Word (Child q) → QStar) :
    p3chRootGroundSolve q N j z = p3chGroundCoefficient q N j := by
  let u := p3chCoreSolve q N j z
  let w := p3chRootGreen q N z
  let k := p3chGroundCoefficient q N j
  have hn : (𝟙 + w) ≠ 𝟘 := ne_zero_of_pos (LocalStar.Wired.one_add_pos (le_of_lt (p3ch_root_green_positive q N hq)))
  have hk : k * (𝟙 + w) = u := by
    change (u * inv (𝟙 + w)) * (𝟙 + w) = u
    rw [mul_assoc,inv_mul_cancel' hn,mul_one]
  have h : u = k + k*w := by
    calc
      u = k * (𝟙 + w) := hk.symm
      _ = _ := by rw [left_distrib,mul_one]
  change u + -(k*w) = k
  rw [h,add_assoc,add_neg_cancel,add_zero]

theorem p3ch_root_ground_solve (hq : TreeN.PathLT TreeN.zero q) (j : Word (Child q) → QStar)
    (x : Word (Child q)) (hx : InL x (Tfull q N).verts) : p3chRootGroundAction q N (p3chRootGroundSolve q N j) x = j x := by
  have hz : InL z (Tfull q N).verts := (Tfull_mem N z).mpr (TreeN.zero_le N)
  have hw : H (p3chRootGreen q N) x = pt z x := gcol_act hq (natCast_pos hq) hz hx
  unfold p3chRootGroundAction
  rw [rootCoefficient q N hq j]
  change H (fun y => p3chCoreSolve q N j y + -(p3chGroundCoefficient q N j * p3chRootGreen q N y)) x +
    pt z x * p3chGroundCoefficient q N j = j x
  rw [actS_sub,actS_smul,p3ch_core_solve q N hq j x hx,hw,
    mul_comm (pt z x) (p3chGroundCoefficient q N j),add_assoc,neg_add_cancel,add_zero]

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3chCoreSolve
#print axioms LocalStar.Rootless.p3ch_core_solve
#print axioms LocalStar.Rootless.p3chRootGreen
#print axioms LocalStar.Rootless.p3ch_root_green_positive
#print axioms LocalStar.Rootless.p3chRootGroundAction
#print axioms LocalStar.Rootless.p3chGroundCoefficient
#print axioms LocalStar.Rootless.p3chRootGroundSolve
#print axioms LocalStar.Rootless.p3ch_root_ground_solve
