import Phase3_0084.FinitePotentialBridge
import Phase3_0084.RootGroundedGreen

open CSR CRing TField TOField FinSum ListOps TreeR
namespace LocalStar.Rootless
open Energy Ground FTree Shunt

section
variable (q N : TreeN)

def p3ciIncomingCurrent (u : Word (Child q) → QStar) : Word (Child q) → QStar
  | [] => 𝟘
  | c::w => u (c::w) + -u w

def p3ciOutgoingCurrent (u : Word (Child q) → QStar) (w : Word (Child q)) : QStar :=
  sumC q (fun c => ind (present (Tfull q N) w c) * (u w + -u (c::w)))

theorem p3ci_full_current_row (u : Word (Child q) → QStar) (w : Word (Child q))
    (hw : InL w (Tfull q N).verts) :
    actT (Tfull q N) u w = p3ciIncomingCurrent q u w + p3ciOutgoingCurrent q N u w := by
  rw [actT_local _ u hw,upT_Tfull N u hw]
  change p3ciOutgoingCurrent q N u w + p3ciIncomingCurrent q u w = _
  exact add_comm _ _

theorem p3ci_outgoing_shunt (u : Word (Child q) → QStar) (w : Word (Child q))
    (hw : InL w (Tfull q N).verts) (hv : VanishFrom u (TreeN.succ N)) :
    p3ciOutgoingCurrent q N u w + levelShunt N (natCast (K := QStar) q) w * u w =
      sumC q (fun c => u w + -u (c::w)) := by
  cases TreeN.eq_or_lt_of_le ((Tfull_mem N w).mp hw) with
  | inl he =>
    have hz : p3ciOutgoingCurrent q N u w = 𝟘 := by
      unfold p3ciOutgoingCurrent
      apply sumC_eq_zero
      intro c
      rw [present_Tfull_level he c,ind_false,zero_mul]
    rw [hz,zero_add,levelShunt_at _ he]
    rw [← sumC_const]
    apply sumC_congr
    intro c
    have hc : u (c::w) = 𝟘 := hv _ (by rw [Ground.depth_cons,he]; exact TreeN.le_refl _)
    rw [hc,neg_zero,add_zero]
  | inr hl =>
    rw [levelShunt_off _ (fun he => by rw [he] at hl; exact TreeN.not_lt_of_le (TreeN.le_refl _) hl),zero_mul,add_zero]
    unfold p3ciOutgoingCurrent
    apply sumC_congr
    intro c
    rw [present_Tfull hl c,ind_true,one_mul]

end

section
variable (b N : TreeN) (a : FinPot (TreeN.succ b))

private theorem incomingGround (w : Word (Child (TreeN.succ b))) :
    p3ciIncomingCurrent (TreeN.succ b) a.fn w + pt ([] : Word (Child (TreeN.succ b))) w * a.fn [] =
      a.fn w + -p3chWordParentValue b a w := by
  cases w with
  | nil =>
    change 𝟘 + pt ([] : Word (Child (TreeN.succ b))) [] * a.fn [] = a.fn [] + -𝟘
    rw [pt_self,one_mul,zero_add,neg_zero,add_zero]
  | cons c w =>
    change a.fn (c::w) + -a.fn w + pt ([] : Word (Child (TreeN.succ b))) (c::w) * a.fn [] = a.fn (c::w) + -a.fn w
    rw [pt_ne (List.cons_ne_nil c w),zero_mul,add_zero]

theorem p3ci_ground_action_row (w : Word (Child (TreeN.succ b)))
    (hw : InL w (Tfull (TreeN.succ b) N).verts) (hv : VanishFrom a.fn (TreeN.succ N)) :
    p3chRootGroundAction (TreeN.succ b) N a.fn w =
      a.fn w + -p3chWordParentValue b a w + sumC (TreeN.succ b) (fun c => a.fn w + -a.fn (c::w)) := by
  unfold p3chRootGroundAction actS
  rw [shD_mem _ _ hw,p3ci_full_current_row _ _ _ _ hw]
  let i := p3ciIncomingCurrent (TreeN.succ b) a.fn w
  let o := p3ciOutgoingCurrent (TreeN.succ b) N a.fn w
  let s := levelShunt N (natCast (K := QStar) (TreeN.succ b)) w * a.fn w
  let r := pt ([] : Word (Child (TreeN.succ b))) w * a.fn []
  change ((i+o)+s)+r = _
  calc
    _ = (i+o)+(s+r) := add_assoc _ _ _
    _ = (i+o)+(r+s) := congrArg (fun z => (i+o)+z) (add_comm s r)
    _ = (i+r)+(o+s) := add_add_add_comm _ _ _ _
    _ = _ := by
      change (p3ciIncomingCurrent (TreeN.succ b) a.fn w + pt ([] : Word (Child (TreeN.succ b))) w * a.fn []) +
        (p3ciOutgoingCurrent (TreeN.succ b) N a.fn w + levelShunt N (natCast (K := QStar) (TreeN.succ b)) w * a.fn w) = _
      rw [incomingGround b a w,p3ci_outgoing_shunt _ _ _ _ hw hv]

theorem p3ci_normal_ground_action (p root : OmegaNode TreeN.zero) (w : Word (Child (TreeN.succ b)))
    (hw : InL w (Tfull (TreeN.succ b) N).verts) (hv : VanishFrom a.fn (TreeN.succ N)) :
    omegaHaarCompletion_pair p (p3chFiniteNormalVector p root b a)
      (p3boMarkedNormal p (omegaSelectedWordNode TreeN.zero root w) (omegaSelectedChildIndices b)) =
      TreeR.ofQ (p3chRootGroundAction (TreeN.succ b) N a.fn w) := by
  rw [p3ch_finite_normal_row,p3ci_ground_action_row b N a w hw hv]

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3ciIncomingCurrent
#print axioms LocalStar.Rootless.p3ciOutgoingCurrent
#print axioms LocalStar.Rootless.p3ci_full_current_row
#print axioms LocalStar.Rootless.p3ci_outgoing_shunt
#print axioms LocalStar.Rootless.p3ci_ground_action_row
#print axioms LocalStar.Rootless.p3ci_normal_ground_action
