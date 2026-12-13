import Phase3_0007.SquareSeries
import Rootless_Global.G306TightEnergySuprema

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

def p3gTwice : TreeN → TreeN
  | [] => []
  | _::n => TreeN.succ (TreeN.succ (p3gTwice n))

theorem p3g_twice_mono (n m : TreeN) (h : TreeN.PathLE n m) : TreeN.PathLE (p3gTwice n) (p3gTwice m) := by
  induction h with
  | zero_le k => exact TreeN.zero_le _
  | succ_le a b h ih => exact TreeN.PathLE.succ_le _ _ (TreeN.PathLE.succ_le _ _ ih)

theorem p3g_le_twice (n : TreeN) : TreeN.PathLE n (p3gTwice n) := by
  induction n with
  | nil => exact TreeN.zero_le _
  | cons u n ih =>
    exact TreeN.PathLE.succ_le _ _ (TreeN.le_trans ih (TreeN.le_succ (p3gTwice n)))

def p3gPairAddress : TreeN → TreeN × Bool
  | [] => (TreeN.zero,false)
  | _::[] => (TreeN.zero,true)
  | _::_::n => (TreeN.succ (p3gPairAddress n).1,(p3gPairAddress n).2)

theorem p3g_address_even (n : TreeN) : p3gPairAddress (p3gTwice n) = (n,false) := by
  induction n with
  | nil => rfl
  | cons u n ih =>
    cases u
    change (TreeN.succ (p3gPairAddress (p3gTwice n)).1,(p3gPairAddress (p3gTwice n)).2) = _
    rw [ih]; rfl

theorem p3g_address_odd (n : TreeN) : p3gPairAddress (TreeN.succ (p3gTwice n)) = (n,true) := by
  induction n with
  | nil => rfl
  | cons u n ih =>
    cases u
    change (TreeN.succ (p3gPairAddress (TreeN.succ (p3gTwice n))).1,(p3gPairAddress (TreeN.succ (p3gTwice n))).2) = _
    rw [ih]; rfl

structure P3gStreams where
  evenName : TreeN → CSeq QStar
  oddName : TreeN → CSeq QStar

def p3gStreamName (c : P3gStreams) (i : TreeN) : CSeq QStar :=
  match (p3gPairAddress i).2 with
  | false => c.evenName (p3gPairAddress i).1
  | true => c.oddName (p3gPairAddress i).1

def p3gStreamCoeff (c : P3gStreams) (i : TreeN) : TreeR QStar := TreeR.mkR (p3gStreamName c i)

theorem p3g_stream_even (c : P3gStreams) (n : TreeN) : p3gStreamCoeff c (p3gTwice n) = TreeR.mkR (c.evenName n) := by
  unfold p3gStreamCoeff p3gStreamName
  rw [p3g_address_even]

theorem p3g_stream_odd (c : P3gStreams) (n : TreeN) : p3gStreamCoeff c (TreeN.succ (p3gTwice n)) = TreeR.mkR (c.oddName n) := by
  unfold p3gStreamCoeff p3gStreamName
  rw [p3g_address_odd]

def p3gRotateStreams (c : P3gStreams) : P3gStreams := ⟨fun n => negSeq (c.oddName n),c.evenName⟩
def p3gSplitStreams (c : P3gStreams) : P3gStreams := ⟨c.evenName,fun n => negSeq (c.oddName n)⟩
def p3gNegStreams (c : P3gStreams) : P3gStreams := ⟨fun n => negSeq (c.evenName n),fun n => negSeq (c.oddName n)⟩

theorem p3g_block_square_step (c : P3gStreams) (n : TreeN) :
    p3gSquareSum (p3gStreamCoeff c) (p3gTwice (TreeN.succ n)) =
      (TreeR.mkR (c.oddName n)*TreeR.mkR (c.oddName n)) +
      ((TreeR.mkR (c.evenName n)*TreeR.mkR (c.evenName n)) + p3gSquareSum (p3gStreamCoeff c) (p3gTwice n)) := by
  change (p3gStreamCoeff c (TreeN.succ (p3gTwice n))*p3gStreamCoeff c (TreeN.succ (p3gTwice n))) +
    ((p3gStreamCoeff c (p3gTwice n)*p3gStreamCoeff c (p3gTwice n)) + p3gSquareSum (p3gStreamCoeff c) (p3gTwice n)) = _
  rw [p3g_stream_even,p3g_stream_odd]

theorem p3g_block_square_rotate (c : P3gStreams) (n : TreeN) :
    p3gSquareSum (p3gStreamCoeff (p3gRotateStreams c)) (p3gTwice n) = p3gSquareSum (p3gStreamCoeff c) (p3gTwice n) := by
  induction n with
  | nil => rfl
  | cons u n ih =>
    cases u; change p3gSquareSum _ (p3gTwice (TreeN.succ n)) = p3gSquareSum _ (p3gTwice (TreeN.succ n))
    rw [p3g_block_square_step,p3g_block_square_step,ih]
    change (TreeR.mkR (c.evenName n)*TreeR.mkR (c.evenName n)) +
      ((-TreeR.mkR (c.oddName n))*(-TreeR.mkR (c.oddName n)) + p3gSquareSum (p3gStreamCoeff c) (p3gTwice n)) = _
    rw [neg_mul_neg,add_left_comm]

theorem p3g_block_square_split (c : P3gStreams) (n : TreeN) :
    p3gSquareSum (p3gStreamCoeff (p3gSplitStreams c)) (p3gTwice n) = p3gSquareSum (p3gStreamCoeff c) (p3gTwice n) := by
  induction n with
  | nil => rfl
  | cons u n ih =>
    cases u; change p3gSquareSum _ (p3gTwice (TreeN.succ n)) = p3gSquareSum _ (p3gTwice (TreeN.succ n))
    rw [p3g_block_square_step,p3g_block_square_step,ih]
    change ((-TreeR.mkR (c.oddName n))*(-TreeR.mkR (c.oddName n))) +
      ((TreeR.mkR (c.evenName n)*TreeR.mkR (c.evenName n)) + p3gSquareSum (p3gStreamCoeff c) (p3gTwice n)) = _
    rw [neg_mul_neg]

def p3gBlockTail (c : P3gStreams) (μ : TreeN → TreeN) : Prop :=
  ∀ k n m, TreeN.PathLE (μ k) n → TreeN.PathLE n m →
    p3gSquareSum (p3gStreamCoeff c) (p3gTwice m) + -p3gSquareSum (p3gStreamCoeff c) (p3gTwice n) ≤ TreeR.ofQ (eps (K := QStar) k)

structure P3gBlockData where
  streams : P3gStreams
  modulus : TreeN → TreeN
  tail : p3gBlockTail streams modulus

def p3gBlockJ (D : P3gBlockData) : P3gBlockData := ⟨p3gRotateStreams D.streams,D.modulus,by
  intro k n m hn hm
  rw [p3g_block_square_rotate,p3g_block_square_rotate]
  exact D.tail k n m hn hm⟩

def p3gBlockK (D : P3gBlockData) : P3gBlockData := ⟨p3gSplitStreams D.streams,D.modulus,by
  intro k n m hn hm
  rw [p3g_block_square_split,p3g_block_square_split]
  exact D.tail k n m hn hm⟩

def p3gBlockPartial (o : OmegaNode TreeN.zero) (b : TreeN) (π : R248Word b) (D : P3gBlockData) (n : TreeN) : R174Vector o :=
  p3gPartial o b π (p3gStreamCoeff D.streams) (p3gTwice n)

theorem p3g_block_cauchy (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b) (D : P3gBlockData) :
    OmegaPinnedRealEnergyCauchy (fun n => omegaHaarNamedEnergyCompletion_pinned o (p3gBlockPartial o b (x::ρ) D n)) D.modulus := by
  apply (r73_haarCauchy_iff_sqDist o _ D.modulus).2
  intro k n m hn hm
  unfold p3gBlockPartial
  rcases TreeN.lt_or_eq_or_gt n m with hlt | he | hgt
  · rw [p3g_sqdist_symm o,p3g_partial_sqdist o b x ρ _ _ _ (p3g_twice_mono n m (TreeN.le_of_lt hlt))]
    exact D.tail k n m hn (TreeN.le_of_lt hlt)
  · subst m
    rw [p3g_partial_sqdist o b x ρ _ _ _ (TreeN.le_refl (p3gTwice n))]
    exact D.tail k n n hn (TreeN.le_refl n)
  · rw [p3g_partial_sqdist o b x ρ _ _ _ (p3g_twice_mono m n (TreeN.le_of_lt hgt))]
    exact D.tail k m n hm (TreeN.le_of_lt hgt)

def p3gBlockNames (o : OmegaNode TreeN.zero) (b : TreeN) (π : R248Word b) (D : P3gBlockData) (n : TreeN) : OmegaHaarNamedEnergyCauchy o :=
  p3fNamedLinearSum o b π (p3gPrefix (p3gTwice n)) (p3gStreamName D.streams)

theorem p3g_block_names_class (o : OmegaNode TreeN.zero) (b : TreeN) (π : R248Word b) (D : P3gBlockData) (n : TreeN) :
    omegaHaarNamedEnergy_class o (p3gBlockNames o b π D n) = p3gBlockPartial o b π D n :=
  p3f_named_linear_sum_class o b π (p3gPrefix (p3gTwice n)) (p3gStreamName D.streams)

theorem p3g_block_names_cauchy (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b) (D : P3gBlockData) :
    OmegaPinnedRealEnergyCauchy (fun n => omegaHaarNamedEnergyLimit o (p3gBlockNames o b (x::ρ) D n)) D.modulus := by
  have he : (fun n => omegaHaarNamedEnergyLimit o (p3gBlockNames o b (x::ρ) D n)) =
      fun n => omegaHaarNamedEnergyCompletion_pinned o (p3gBlockPartial o b (x::ρ) D n) := by
    funext n
    exact congrArg (omegaHaarNamedEnergyCompletion_pinned o) (p3g_block_names_class o b (x::ρ) D n)
  rw [he]
  exact p3g_block_cauchy o b x ρ D

def p3gBlockLimit (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b) (D : P3gBlockData) : R174Vector o :=
  omegaHaarNamedEnergy_class o (omegaHaarNamedDiagonal o (p3gBlockNames o b (x::ρ) D) D.modulus (p3g_block_names_cauchy o b x ρ D))

theorem p3g_block_limit_converges (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b) (D : P3gBlockData) :
    OmegaHaarCompletionConverges o (p3gBlockPartial o b (x::ρ) D) (p3gBlockLimit o b x ρ D) := by
  have he : (fun n => omegaHaarNamedEnergyLimit o (p3gBlockNames o b (x::ρ) D n)) =
      fun n => omegaHaarNamedEnergyCompletion_pinned o (p3gBlockPartial o b (x::ρ) D n) := by
    funext n
    exact congrArg (omegaHaarNamedEnergyCompletion_pinned o) (p3g_block_names_class o b (x::ρ) D n)
  unfold OmegaHaarCompletionConverges p3gBlockLimit
  rw [← he]
  exact omegaHaarNamedDiagonal_strong o _ D.modulus (p3g_block_names_cauchy o b x ρ D)

theorem p3g_block_limit_coefficient (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b) (D : P3gBlockData) (i : TreeN) :
    omegaHaarCompletion_pair o (p3fUnitIncrement o b (x::ρ) i) (p3gBlockLimit o b x ρ D) = p3gStreamCoeff D.streams i := by
  apply p3g_pair_eventually_constant o _ _ _ (p3g_block_limit_converges o b x ρ D) _ (TreeN.succ i)
  intro n hn
  exact p3f_unit_coefficient o b x ρ _ (p3g_prefix_nodup (p3gTwice n)) _ i
    ((p3g_prefix_mem (p3gTwice n) i).mpr (TreeN.lt_of_lt_of_le (TreeN.lt_of_succ_le hn) (p3g_le_twice n)))

theorem p3g_block_limit_congr (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b) (D F : P3gBlockData)
    (h : ∀ i, p3gStreamCoeff D.streams i = p3gStreamCoeff F.streams i) : p3gBlockLimit o b x ρ D = p3gBlockLimit o b x ρ F := by
  apply omegaHaarCompletion_limit_unique o (p3gBlockPartial o b (x::ρ) D) _ _ (p3g_block_limit_converges o b x ρ D)
  have he : p3gBlockPartial o b (x::ρ) D = p3gBlockPartial o b (x::ρ) F := by
    unfold p3gBlockPartial
    rw [show p3gStreamCoeff D.streams = p3gStreamCoeff F.streams from funext h]
  rw [he]
  exact p3g_block_limit_converges o b x ρ F

theorem p3g_block_limit_injective_classes (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b) (D F : P3gBlockData)
    (h : p3gBlockLimit o b x ρ D = p3gBlockLimit o b x ρ F) : ∀ i, p3gStreamCoeff D.streams i = p3gStreamCoeff F.streams i := by
  intro i
  rw [← p3g_block_limit_coefficient o b x ρ D i,← p3g_block_limit_coefficient o b x ρ F i,h]

theorem p3g_stream_congr_J (D F : P3gBlockData) (he : ∀ n, TreeR.mkR (D.streams.evenName n) = TreeR.mkR (F.streams.evenName n))
    (ho : ∀ n, TreeR.mkR (D.streams.oddName n) = TreeR.mkR (F.streams.oddName n)) (i : TreeN) :
    p3gStreamCoeff (p3gBlockJ D).streams i = p3gStreamCoeff (p3gBlockJ F).streams i := by
  unfold p3gStreamCoeff p3gStreamName
  cases h : (p3gPairAddress i).2 with
  | false =>
    change -TreeR.mkR (D.streams.oddName (p3gPairAddress i).1) = -TreeR.mkR (F.streams.oddName (p3gPairAddress i).1)
    rw [ho]
  | true => exact he _

theorem p3g_stream_congr_K (D F : P3gBlockData) (he : ∀ n, TreeR.mkR (D.streams.evenName n) = TreeR.mkR (F.streams.evenName n))
    (ho : ∀ n, TreeR.mkR (D.streams.oddName n) = TreeR.mkR (F.streams.oddName n)) (i : TreeN) :
    p3gStreamCoeff (p3gBlockK D).streams i = p3gStreamCoeff (p3gBlockK F).streams i := by
  unfold p3gStreamCoeff p3gStreamName
  cases h : (p3gPairAddress i).2 with
  | false => exact he _
  | true =>
    change -TreeR.mkR (D.streams.oddName (p3gPairAddress i).1) = -TreeR.mkR (F.streams.oddName (p3gPairAddress i).1)
    rw [ho]

theorem p3g_block_J_well_defined (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b) (D F : P3gBlockData)
    (h : p3gBlockLimit o b x ρ D = p3gBlockLimit o b x ρ F) :
    p3gBlockLimit o b x ρ (p3gBlockJ D) = p3gBlockLimit o b x ρ (p3gBlockJ F) := by
  have hc := p3g_block_limit_injective_classes o b x ρ D F h
  apply p3g_block_limit_congr o b x ρ
  apply p3g_stream_congr_J D F
  · intro n
    have hh := hc (p3gTwice n)
    rw [p3g_stream_even,p3g_stream_even] at hh
    exact hh
  · intro n
    have hh := hc (TreeN.succ (p3gTwice n))
    rw [p3g_stream_odd,p3g_stream_odd] at hh
    exact hh

theorem p3g_block_K_well_defined (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b) (D F : P3gBlockData)
    (h : p3gBlockLimit o b x ρ D = p3gBlockLimit o b x ρ F) :
    p3gBlockLimit o b x ρ (p3gBlockK D) = p3gBlockLimit o b x ρ (p3gBlockK F) := by
  have hc := p3g_block_limit_injective_classes o b x ρ D F h
  apply p3g_block_limit_congr o b x ρ
  apply p3g_stream_congr_K D F
  · intro n
    have hh := hc (p3gTwice n)
    rw [p3g_stream_even,p3g_stream_even] at hh
    exact hh
  · intro n
    have hh := hc (TreeN.succ (p3gTwice n))
    rw [p3g_stream_odd,p3g_stream_odd] at hh
    exact hh

theorem p3g_block_K_square (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b) (D : P3gBlockData) :
    p3gBlockLimit o b x ρ (p3gBlockK (p3gBlockK D)) = p3gBlockLimit o b x ρ D := by
  apply p3g_block_limit_congr o b x ρ
  intro i
  unfold p3gStreamCoeff p3gStreamName
  cases h : (p3gPairAddress i).2 with
  | false => rfl
  | true =>
    change -(-TreeR.mkR (D.streams.oddName (p3gPairAddress i).1)) = TreeR.mkR (D.streams.oddName (p3gPairAddress i).1)
    exact neg_neg _

theorem p3g_stream_J_square (D : P3gBlockData) (i : TreeN) :
    p3gStreamCoeff (p3gBlockJ (p3gBlockJ D)).streams i = -p3gStreamCoeff D.streams i := by
  unfold p3gStreamCoeff p3gStreamName
  cases h : (p3gPairAddress i).2 <;> rfl

theorem p3g_stream_JK_anticommute (D : P3gBlockData) (i : TreeN) :
    p3gStreamCoeff (p3gBlockJ (p3gBlockK D)).streams i =
      -p3gStreamCoeff (p3gBlockK (p3gBlockJ D)).streams i := by
  unfold p3gStreamCoeff p3gStreamName
  cases h : (p3gPairAddress i).2 with
  | false => rfl
  | true =>
    change TreeR.mkR (D.streams.evenName (p3gPairAddress i).1) = -(-TreeR.mkR (D.streams.evenName (p3gPairAddress i).1))
    exact (neg_neg _).symm

theorem p3g_strong_energy_converges (o : OmegaNode TreeN.zero)
    (V : TreeN → R174Vector o) (L : R174Vector o) (h : OmegaHaarCompletionConverges o V L) :
    TreeR.ConvergesTo (fun n => omegaHaarCompletion_energy o (V n)) (omegaHaarCompletion_energy o L) := by
  induction L using Quotient.ind with
  | _ A =>
    exact omegaPinnedRealStrong_supData_energy_converges
      (fun n => omegaHaarNamedEnergyCompletion_pinned o (V n))
      (omegaHaarNamedEnergyLimit o A) h
      (fun n => omegaHaarCompletion_energy o (V n))
      (fun n => omegaHaarCompletion_energy_exact o (V n))
      (omegaPrimitiveTruncation_supData o (omegaHaarNamedEnergyLimit o A).potential (omegaHaarNamedEnergyLimit_truncation o A))

theorem p3g_block_partial_energy (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b) (D : P3gBlockData) (n : TreeN) :
    omegaHaarCompletion_energy o (p3gBlockPartial o b (x::ρ) D n) = p3gSquareSum (p3gStreamCoeff D.streams) (p3gTwice n) := by
  rw [← omegaHaarCompletion_pair_self]
  exact p3g_partial_cross o b x ρ _ _ _ (TreeN.le_refl _)

theorem p3g_block_J_energy (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b) (D : P3gBlockData) :
    omegaHaarCompletion_energy o (p3gBlockLimit o b x ρ (p3gBlockJ D)) = omegaHaarCompletion_energy o (p3gBlockLimit o b x ρ D) := by
  have hJ := p3g_strong_energy_converges o _ _ (p3g_block_limit_converges o b x ρ (p3gBlockJ D))
  have hD := p3g_strong_energy_converges o _ _ (p3g_block_limit_converges o b x ρ D)
  have he : (fun n => omegaHaarCompletion_energy o (p3gBlockPartial o b (x::ρ) (p3gBlockJ D) n)) =
      (fun n => omegaHaarCompletion_energy o (p3gBlockPartial o b (x::ρ) D n)) := by
    funext n
    rw [p3g_block_partial_energy,p3g_block_partial_energy]
    exact p3g_block_square_rotate D.streams n
  rw [he] at hJ
  exact TreeR.limit_unique hJ hD

theorem p3g_block_K_energy (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b) (D : P3gBlockData) :
    omegaHaarCompletion_energy o (p3gBlockLimit o b x ρ (p3gBlockK D)) = omegaHaarCompletion_energy o (p3gBlockLimit o b x ρ D) := by
  have hK := p3g_strong_energy_converges o _ _ (p3g_block_limit_converges o b x ρ (p3gBlockK D))
  have hD := p3g_strong_energy_converges o _ _ (p3g_block_limit_converges o b x ρ D)
  have he : (fun n => omegaHaarCompletion_energy o (p3gBlockPartial o b (x::ρ) (p3gBlockK D) n)) =
      (fun n => omegaHaarCompletion_energy o (p3gBlockPartial o b (x::ρ) D n)) := by
    funext n
    rw [p3g_block_partial_energy,p3g_block_partial_energy]
    exact p3g_block_square_split D.streams n
  rw [he] at hK
  exact TreeR.limit_unique hK hD

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3gTwice
#print axioms LocalStar.Rootless.p3g_twice_mono
#print axioms LocalStar.Rootless.p3g_le_twice
#print axioms LocalStar.Rootless.p3gPairAddress
#print axioms LocalStar.Rootless.p3g_address_even
#print axioms LocalStar.Rootless.p3g_address_odd
#print axioms LocalStar.Rootless.P3gStreams
#print axioms LocalStar.Rootless.p3gStreamName
#print axioms LocalStar.Rootless.p3gStreamCoeff
#print axioms LocalStar.Rootless.p3g_stream_even
#print axioms LocalStar.Rootless.p3g_stream_odd
#print axioms LocalStar.Rootless.p3gRotateStreams
#print axioms LocalStar.Rootless.p3gSplitStreams
#print axioms LocalStar.Rootless.p3gNegStreams
#print axioms LocalStar.Rootless.p3g_block_square_step
#print axioms LocalStar.Rootless.p3g_block_square_rotate
#print axioms LocalStar.Rootless.p3g_block_square_split
#print axioms LocalStar.Rootless.p3gBlockTail
#print axioms LocalStar.Rootless.P3gBlockData
#print axioms LocalStar.Rootless.p3gBlockJ
#print axioms LocalStar.Rootless.p3gBlockK
#print axioms LocalStar.Rootless.p3gBlockPartial
#print axioms LocalStar.Rootless.p3g_block_cauchy
#print axioms LocalStar.Rootless.p3gBlockNames
#print axioms LocalStar.Rootless.p3g_block_names_class
#print axioms LocalStar.Rootless.p3g_block_names_cauchy
#print axioms LocalStar.Rootless.p3gBlockLimit
#print axioms LocalStar.Rootless.p3g_block_limit_converges
#print axioms LocalStar.Rootless.p3g_block_limit_coefficient
#print axioms LocalStar.Rootless.p3g_block_limit_congr
#print axioms LocalStar.Rootless.p3g_block_limit_injective_classes
#print axioms LocalStar.Rootless.p3g_stream_congr_J
#print axioms LocalStar.Rootless.p3g_stream_congr_K
#print axioms LocalStar.Rootless.p3g_block_J_well_defined
#print axioms LocalStar.Rootless.p3g_block_K_well_defined
#print axioms LocalStar.Rootless.p3g_block_K_square

#print axioms LocalStar.Rootless.p3g_stream_J_square
#print axioms LocalStar.Rootless.p3g_stream_JK_anticommute
#print axioms LocalStar.Rootless.p3g_strong_energy_converges
#print axioms LocalStar.Rootless.p3g_block_partial_energy
#print axioms LocalStar.Rootless.p3g_block_J_energy
#print axioms LocalStar.Rootless.p3g_block_K_energy
