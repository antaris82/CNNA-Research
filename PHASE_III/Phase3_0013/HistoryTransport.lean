import Phase3_0013.OrderedPair
import LocalStar.HistoryDuality
import LocalStar.ResponseLorentzB13GenesisHistoryZorn
import LocalStar.ComplexStructure
import LocalStar.SkewSectors
import LocalStar.LongTrans
import LocalStar.ComplexObstruction

open CSR CRing TField TOField ListOps TreeR FinSum
namespace LocalStar.Rootless
open Energy FTree Ground

theorem p3m_hist_left {a : TreeN} {i j : Child a} (h : i ≠ j) (v : CV a) : cact (histJ i j) v i = -v j := by
  unfold histJ
  rw [comp_RR_eq,cact_cwedge,dot_ind_single,dot_ind_pairSel h]
  change ind (pairSel i j i) * v i + -(ind (single i i) * (v i + v j)) = _
  rw [single_sub_pairSel i j i (single_self i),single_self,ind_true,one_mul,one_mul,neg_add,← add_assoc,add_neg_cancel,zero_add]

theorem p3m_hist_right {a : TreeN} {i j : Child a} (h : i ≠ j) (v : CV a) : cact (histJ i j) v j = v i := by
  unfold histJ
  rw [comp_RR_eq,cact_cwedge,dot_ind_single,dot_ind_pairSel h]
  change ind (pairSel i j j) * v i + -(ind (single i j) * (v i + v j)) = _
  rw [pairSel_right,single_ne (fun e => h e.symm),ind_true,ind_false,one_mul,zero_mul,neg_zero,add_zero]

def p3mHistoryTransport (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
    (n : TreeN) {a : TreeN} (i j : Child a) (v : CV a) : P3hPairSpace o b x ρ :=
  p3mPairFrame o b x ρ n (TreeR.ofQ (v i)) (TreeR.ofQ (v j))

theorem p3m_history_intertwine (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
    (n : TreeN) {a : TreeN} {i j : Child a} (h : i ≠ j) (v : CV a) :
    p3mHistoryTransport o b x ρ n i j (cact (histJ i j) v) =
      p3hPairJ o b x ρ (p3mHistoryTransport o b x ρ n i j v) := by
  unfold p3mHistoryTransport
  rw [p3m_hist_left h,p3m_hist_right h,TreeR.ofQ_neg,p3m_pair_frame_J]

theorem p3m_b20_intertwine (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
    (n : TreeN) (v : CV four) :
    p3mHistoryTransport o b x ρ n q1 q2 (cact PLie.b20FirstComplex v) =
      p3hPairJ o b x ρ (p3mHistoryTransport o b x ρ n q1 q2 v) := by
  rw [PLie.b20_first_complex_eq_histJ]
  exact p3m_history_intertwine o b x ρ n (by decide) v

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3m_hist_left
#print axioms LocalStar.Rootless.p3m_hist_right
#print axioms LocalStar.Rootless.p3mHistoryTransport
#print axioms LocalStar.Rootless.p3m_history_intertwine
#print axioms LocalStar.Rootless.p3m_b20_intertwine
