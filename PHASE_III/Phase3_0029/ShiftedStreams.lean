import Phase3_0028.ParametrizedStages
import LocalStar.RealTopologyBridge
import LocalStar.ZornCoord

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground PolyId Zorn

def p3acShiftStreams (m : TreeN → Bool) (a d : CSeq QStar) (c : P3gStreams) : P3gStreams where
  evenName := fun n => match n with
    | [] => c.evenName TreeN.zero
    | _::k => if m k then addSeq (mulSeq a (c.evenName (TreeN.succ k))) (mulSeq d (c.oddName k))
      else c.evenName (TreeN.succ k)
  oddName := fun n => if m n then addSeq (mulSeq a (c.oddName n)) (negSeq (mulSeq d (c.evenName (TreeN.succ n))))
    else c.oddName n

local notation "ev" => p3gTwice
local notation "od" => (fun n => TreeN.succ (p3gTwice n))
local notation "S" => (fun c n => p3gSquareSum (p3gStreamCoeff c) n)

theorem p3ac_shift_zero (m : TreeN → Bool) (a d : CSeq QStar) (c : P3gStreams) :
    p3gStreamCoeff (p3acShiftStreams m a d c) TreeN.zero = p3gStreamCoeff c TreeN.zero := rfl

theorem p3ac_shift_even (m : TreeN → Bool) (a d : CSeq QStar) (c : P3gStreams) (n : TreeN) :
    p3gStreamCoeff (p3acShiftStreams m a d c) (ev (TreeN.succ n)) =
      if m n then mkR a*p3gStreamCoeff c (ev (TreeN.succ n))+mkR d*p3gStreamCoeff c (od n)
      else p3gStreamCoeff c (ev (TreeN.succ n)) := by
  simp only [p3g_stream_even,p3g_stream_odd]
  change mkR (if m n then addSeq (mulSeq a (c.evenName (TreeN.succ n))) (mulSeq d (c.oddName n)) else c.evenName (TreeN.succ n)) = _
  cases h : m n <;> rfl

theorem p3ac_shift_odd (m : TreeN → Bool) (a d : CSeq QStar) (c : P3gStreams) (n : TreeN) :
    p3gStreamCoeff (p3acShiftStreams m a d c) (od n) =
      if m n then mkR a*p3gStreamCoeff c (od n)+ -(mkR d*p3gStreamCoeff c (ev (TreeN.succ n)))
      else p3gStreamCoeff c (od n) := by
  simp only [p3g_stream_even,p3g_stream_odd]
  change mkR (if m n then addSeq (mulSeq a (c.oddName n)) (negSeq (mulSeq d (c.evenName (TreeN.succ n)))) else c.oddName n) = _
  cases h : m n <;> rfl

private theorem p3ac_rotation_cert : polyCheck
    (((PE.var i0*PE.var i3+PE.var i1*PE.var i2)*(PE.var i0*PE.var i3+PE.var i1*PE.var i2))+
     ((PE.var i0*PE.var i2+ -(PE.var i1*PE.var i3))*(PE.var i0*PE.var i2+ -(PE.var i1*PE.var i3))))
    ((PE.var i0*PE.var i0+PE.var i1*PE.var i1)*(PE.var i3*PE.var i3+PE.var i2*PE.var i2)) = true := by decide +kernel

private theorem p3ac_rotation_alg (a d x y : TreeR QStar) :
    (a*y+d*x)*(a*y+d*x)+(a*x+ -(d*y))*(a*x+ -(d*y)) = (a*a+d*d)*(y*y+x*x) :=
  polyCheck_sound (ρ := lookup [a,d,x,y]) p3ac_rotation_cert

theorem p3ac_shift_pair_energy (m : TreeN → Bool) (a d : CSeq QStar) (c : P3gStreams) (n : TreeN)
    (h : mkR a*mkR a+mkR d*mkR d = 𝟙) :
    p3gStreamCoeff (p3acShiftStreams m a d c) (ev (TreeN.succ n))*p3gStreamCoeff (p3acShiftStreams m a d c) (ev (TreeN.succ n))+
      p3gStreamCoeff (p3acShiftStreams m a d c) (od n)*p3gStreamCoeff (p3acShiftStreams m a d c) (od n) =
    p3gStreamCoeff c (ev (TreeN.succ n))*p3gStreamCoeff c (ev (TreeN.succ n))+
      p3gStreamCoeff c (od n)*p3gStreamCoeff c (od n) := by
  simp only [p3ac_shift_even,p3ac_shift_odd]
  cases hm : m n
  · rfl
  · change (mkR a* _+mkR d* _)*(mkR a* _+mkR d* _)+
        (mkR a* _+ -(mkR d* _))*(mkR a* _+ -(mkR d* _)) = _
    rw [p3ac_rotation_alg,h,one_mul]

theorem p3ac_shift_prefix_step (c : P3gStreams) (n : TreeN) :
    S c (od (TreeN.succ n)) =
      (p3gStreamCoeff c (ev (TreeN.succ n))*p3gStreamCoeff c (ev (TreeN.succ n))+
        p3gStreamCoeff c (od n)*p3gStreamCoeff c (od n))+S c (od n) := by
  change p3gStreamCoeff c (ev (TreeN.succ n))*p3gStreamCoeff c (ev (TreeN.succ n))+
    (p3gStreamCoeff c (od n)*p3gStreamCoeff c (od n)+S c (od n)) = _
  rw [CSR.add_assoc]

theorem p3ac_shift_prefix_invariant (m : TreeN → Bool) (a d : CSeq QStar) (c : P3gStreams)
    (h : mkR a*mkR a+mkR d*mkR d = 𝟙) (n : TreeN) :
    S (p3acShiftStreams m a d c) (od n) = S c (od n) := by
  induction n with
  | nil => rfl
  | cons u n ih =>
    cases u
    change S (p3acShiftStreams m a d c) (od (TreeN.succ n)) = S c (od (TreeN.succ n))
    simp only [p3ac_shift_prefix_step,p3ac_shift_pair_energy m a d c n h,ih]

theorem p3ac_even_le_shift (c : P3gStreams) (n : TreeN) : S c (ev n) ≤ S c (od n) := by
  change S c (ev n) ≤ p3gStreamCoeff c (ev n)*p3gStreamCoeff c (ev n)+S c (ev n)
  have h := TreeR.add_le_add_right (S c (ev n)) (omegaReal_square_nonneg (p3gStreamCoeff c (ev n)))
  rw [zero_add] at h
  exact h

theorem p3ac_shift_le_next_even (c : P3gStreams) (n : TreeN) : S c (od n) ≤ S c (ev (TreeN.succ n)) := by
  change S c (od n) ≤ p3gStreamCoeff c (od n)*p3gStreamCoeff c (od n)+S c (od n)
  have h := TreeR.add_le_add_right (S c (od n)) (omegaReal_square_nonneg (p3gStreamCoeff c (od n)))
  rw [zero_add] at h
  exact h

theorem p3ac_shift_tail (D : P3gBlockData) (m : TreeN → Bool) (a d : CSeq QStar)
    (h : mkR a*mkR a+mkR d*mkR d = 𝟙) :
    p3gBlockTail (p3acShiftStreams m a d D.streams) (fun k => TreeN.succ (D.modulus k)) := by
  intro k n r hn hr
  cases n with
  | nil => cases hn
  | cons u n =>
    cases u
    change TreeN.PathLE (TreeN.succ (D.modulus k)) (TreeN.succ n) at hn
    change TreeN.PathLE (TreeN.succ n) r at hr
    let c := p3acShiftStreams m a d D.streams
    change S c (ev r)+ -S c (ev (TreeN.succ n)) ≤ TreeR.ofQ (eps k)
    have hp := TreeN.le_of_lt_succ (TreeN.lt_of_succ_le hn)
    have hnr := TreeN.le_trans (TreeN.le_of_lt (TreeN.lt_succ_self n)) (TreeN.le_trans hr (TreeN.le_of_lt (TreeN.lt_succ_self r)))
    have h1 := TreeR.add_le_add (p3ac_even_le_shift c r) (TreeR.neg_le_neg (p3ac_shift_le_next_even c n))
    change S c (ev r)+ -S c (ev (TreeN.succ n)) ≤ S (p3acShiftStreams m a d D.streams) (od r)+ -S (p3acShiftStreams m a d D.streams) (od n) at h1
    rw [p3ac_shift_prefix_invariant m a d D.streams h r,p3ac_shift_prefix_invariant m a d D.streams h n] at h1
    have h2 := TreeR.add_le_add (p3ac_shift_le_next_even D.streams r) (TreeR.neg_le_neg (p3ac_even_le_shift D.streams n))
    exact TreeR.le_trans h1 (TreeR.le_trans h2 (D.tail k n (TreeN.succ r) hp hnr))

def p3acShiftBlock (D : P3gBlockData) (m : TreeN → Bool) (a d : CSeq QStar)
    (h : mkR a*mkR a+mkR d*mkR d = 𝟙) : P3gBlockData :=
  ⟨p3acShiftStreams m a d D.streams,fun k => TreeN.succ (D.modulus k),p3ac_shift_tail D m a d h⟩

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3acShiftStreams
#print axioms LocalStar.Rootless.p3ac_shift_zero
#print axioms LocalStar.Rootless.p3ac_shift_even
#print axioms LocalStar.Rootless.p3ac_shift_odd
#print axioms LocalStar.Rootless.p3ac_shift_pair_energy
#print axioms LocalStar.Rootless.p3ac_shift_prefix_step
#print axioms LocalStar.Rootless.p3ac_shift_prefix_invariant
#print axioms LocalStar.Rootless.p3ac_even_le_shift
#print axioms LocalStar.Rootless.p3ac_shift_le_next_even
#print axioms LocalStar.Rootless.p3ac_shift_tail
#print axioms LocalStar.Rootless.p3acShiftBlock
