import Phase3_0174.GenesisOrientedAdjacency
import Phase3_0119.EdgeTransport
import Phase3_0148.GenesisEdgePreparation

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => OmegaOrientedEdge o
local notation "u" => r163EdgeUnit
local notation "T" => p3selTransport
local notation "W" => ffGenesisAdjacentWedge

def ffHistoryLabelOdd : TreeN → Bool
  | [] => false
  | _::n => !(ffHistoryLabelOdd n)

def ffHistoryRawEntry (m n : TreeN) : QStar :=
  if ffHistoryLabelOdd m = ffHistoryLabelOdd n then 𝟘
  else inv ((natCast m : QStar) + -(natCast n)) +
    (if ffHistoryLabelOdd n then -inv (natCast (s (s (m+n))))
      else inv (natCast (s (s (m+n)))))

def ffHistoryRawColumn (p v : N) (n : TreeN) (F : List E) : H p :=
  r164EdgeSum p F (fun e => if e.1 = v then ofQ (ffHistoryRawEntry e.2 n) else 𝟘)

theorem ff_history_raw_column_coord (p v : N) (n : TreeN) (F : List E)
    (hF : NodupL F) (e : E) (he : InL e F) :
    r164EdgeCoord p (ffHistoryRawColumn p v n F) e =
      if e.1 = v then ofQ (ffHistoryRawEntry e.2 n) else 𝟘 :=
  r164EdgeSum_coord_in p F hF _ e he

theorem ff_history_raw_column_out (p v : N) (n : TreeN) (F : List E)
    (hF : NodupL F) (e : E) (he : ¬ InL e F) :
    r164EdgeCoord p (ffHistoryRawColumn p v n F) e = 𝟘 :=
  r164EdgeSum_coord_out p F hF _ e he

theorem ff_history_raw_diagonal (n : TreeN) : ffHistoryRawEntry n n = 𝟘 := by
  unfold ffHistoryRawEntry
  simp only [eq_self,ite_true]

set_option maxHeartbeats 1500000 in
theorem ff_history_raw_first :
    ffHistoryRawEntry (s o) o = (𝟙 : QStar) + inv (natCast (s (s (s o)))) := by
  exact of_decide_eq_true (inst := decEqK _ _) (by decide +kernel)

set_option maxHeartbeats 1500000 in
theorem ff_history_raw_second :
    ffHistoryRawEntry (s (s o)) (s o) = (𝟙 : QStar) + -inv (natCast (s (s (s (s (s o)))))) := by
  exact of_decide_eq_true (inst := decEqK _ _) (by decide +kernel)

theorem ff_history_adjacent_transport (p v : N) (t : TreeZ) (c : TreeN) (x : H p) :
    T t p (W p v c x) = W p (omegaTranslate o (-t) v) c (T t p x) := by
  have h₀ := p3sel_transport_pair t p (u p (v,c)) x
  have h₁ := p3sel_transport_pair t p (u p (v,s c)) x
  rw [p3dq_transport_edge_unit] at h₀ h₁
  change B p (u p (omegaTranslate o (-t) v,c)) (T t p x) = B p (u p (v,c)) x at h₀
  change B p (u p (omegaTranslate o (-t) v,s c)) (T t p x) = B p (u p (v,s c)) x at h₁
  unfold ffGenesisAdjacentWedge r184Outer
  rw [p3gp_transport_difference,p3sel_transport_scale,p3sel_transport_scale,
    p3dq_transport_edge_unit,p3dq_transport_edge_unit,h₀,h₁] <;> rfl

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_history_raw_column_coord
#print axioms LocalStar.Rootless.ff_history_raw_column_out
#print axioms LocalStar.Rootless.ff_history_raw_diagonal
#print axioms LocalStar.Rootless.ff_history_raw_first
#print axioms LocalStar.Rootless.ff_history_raw_second
#print axioms LocalStar.Rootless.ff_history_adjacent_transport
