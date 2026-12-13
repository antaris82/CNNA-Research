import Phase3_0163.GenesisComplementEnergy
import Phase3_0119.SelectionTransport

open CSR CRing TField TOField TreeR LocalStar.PolyId
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "D" => omegaHaarCompletion_difference
local notation "J" => omegaHaarCompletion_add
local notation "Z" => omegaHaarCompletion_zero
local notation "R" => TreeR QStar
local notation "s" => TreeN.succ
local notation "z" => TreeN.zero
local notation "F" => TreeR.ofQ

def ffFlagCell (o u : N) : TreeN → H o → H o
  | .zero => P o ⟨u,z⟩
  | .succ k => p3netDelta o ⟨u,s k⟩ ⟨u,k⟩

private theorem ffFlagLE (u : N) (k : TreeN) :
    OmegaHaarAnchorLE ⟨u,k⟩ ⟨u,s k⟩ :=
  ⟨TreeN.le_of_lt (TreeN.lt_succ_self k),.origin⟩

def ffFlagSum (f : TreeN → R) : TreeN → R
  | .zero => f z
  | .succ k => ffFlagSum f k + f (s k)

def ffFlagCellEnergy (o u : N) (x : H o) (k : TreeN) : R :=
  B o (ffFlagCell o u k x) (ffFlagCell o u k x)

private theorem ffDiffNormCert : polyCheck
    ((PE.var z + -PE.var (s z)) + -(PE.var (s z) + -PE.var (s z)))
    (PE.var z + -PE.var (s z)) = true := by decide +kernel

theorem ff_flag_cell_difference (o u : N) (k : TreeN) (x : H o) :
    ffFlagCellEnergy o u x (s k) =
      B o (P o ⟨u,s k⟩ x) (P o ⟨u,s k⟩ x) +
        -B o (P o ⟨u,k⟩ x) (P o ⟨u,k⟩ x) := by
  let a := (⟨u,s k⟩ : OmegaHaarAnchorIndex)
  let d := (⟨u,k⟩ : OmegaHaarAnchorIndex)
  have hc : B o (P o a x) (P o d x) = B o (P o d x) (P o d x) := by
    calc
      _ = B o x (P o a (P o d x)) := omegaHaarCompletion_reminimize_selfAdjoint o a x _
      _ = B o x (P o d x) := congrArg (B o x) (omegaHaarCompletion_reminimize_nested_up _ _ _ (ffFlagLE u k) x)
      _ = B o x (P o d (P o d x)) := congrArg (B o x) (omegaHaarCompletion_reminimize_idem o d x).symm
      _ = _ := (omegaHaarCompletion_reminimize_selfAdjoint o d x _).symm
  change B o (D o (P o a x) (P o d x)) (D o (P o a x) (P o d x)) = _
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_comm o (P o d x) (P o a x),hc]
  exact polyCheck_sound (ρ := lookup [B o (P o a x) (P o a x),B o (P o d x) (P o d x)]) ffDiffNormCert

theorem ff_flag_energy_telescope (o u : N) (x : H o) (k : TreeN) :
    ffFlagSum (ffFlagCellEnergy o u x) k = B o (P o ⟨u,k⟩ x) (P o ⟨u,k⟩ x) := by
  induction k with
  | nil => rfl
  | cons h k ih =>
    cases h
    
    rw [ffFlagSum,ih,ff_flag_cell_difference,add_comm (B o (P o ⟨u,k⟩ x) (P o ⟨u,k⟩ x)),
      add_assoc,neg_add_cancel,add_zero]
    rfl

theorem ff_flag_energy_bound (o u : N) (x : H o) (k : TreeN) :
    ffFlagSum (ffFlagCellEnergy o u x) k ≤ B o x x := by
  rw [ff_flag_energy_telescope,omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self]
  exact omegaHaarCompletion_reminimize_energy_le o ⟨u,k⟩ x

def ffFlagComm (o u v : N) (i j : TreeN) (x : H o) : H o :=
  D o (ffFlagCell o u i (ffFlagCell o v j x)) (ffFlagCell o v j (ffFlagCell o u i x))

def ffFlagForm (o u v : N) (i j : TreeN) (x y : H o) : R :=
  ffFlagSum (fun a => ffFlagSum (fun b => B o (ffFlagComm o u v a b x) (ffFlagComm o u v a b y)) j) i

private theorem ff_le_add {a b c d : R} (ha : a ≤ c) (hb : b ≤ d) : a+b ≤ c+d :=
  le_trans (TreeR.add_le_add_right b ha) (TreeR.add_le_add_left c hb)

private theorem ff_sum_mono {f g : TreeN → R} (h : ∀ i, f i ≤ g i) (n : TreeN) :
    ffFlagSum f n ≤ ffFlagSum g n := by
  induction n with
  | nil => exact h z
  | cons h n ih =>
    cases h
    exact ff_le_add ih (h (s n))

private theorem ff_sum_add (f g : TreeN → R) (n : TreeN) :
    ffFlagSum (fun i => f i + g i) n = ffFlagSum f n + ffFlagSum g n := by
  induction n with
  | nil => rfl
  | cons h n ih =>
    cases h
    
    change ffFlagSum (fun i => f i + g i) n + (f (s n)+g (s n)) =
      (ffFlagSum f n+f (s n))+(ffFlagSum g n+g (s n))
    rw [ih,add_add_add_comm]

private theorem ff_sum_swap (f : TreeN → TreeN → R) (m n : TreeN) :
    ffFlagSum (fun a => ffFlagSum (f a) n) m =
      ffFlagSum (fun b => ffFlagSum (fun a => f a b) m) n := by
  induction m with
  | nil => rfl
  | cons h m ih =>
    cases h
    
    change ffFlagSum (fun a => ffFlagSum (f a) n) m + ffFlagSum (f (s m)) n =
      ffFlagSum (fun b => ffFlagSum (fun a => f a b) m + f (s m) b) n
    rw [ih,ff_sum_add]

theorem ff_flag_form_nonneg (o u v : N) (m n : TreeN) (x : H o) :
    𝟘 ≤ ffFlagForm o u v m n x x := by
  have hz (k : TreeN) : ffFlagSum (fun _ => (𝟘 : R)) k = 𝟘 := by
    induction k with
    | nil => rfl
    | cons h k ih =>
      cases h
      rw [ffFlagSum,ih,zero_add]
  unfold ffFlagForm
  rw [← hz m]
  apply ff_sum_mono
  intro i
  rw [← hz n]
  exact ff_sum_mono (fun j => omegaHaarCompletion_pair_nonneg o (ffFlagComm o u v i j x)) n

private def f0 : PE := PE.var z
private def f1 : PE := PE.var (s z)
private def f2 : PE := PE.var (s (s z))
private def f3 : PE := PE.var (s (s (s z)))

private theorem ff_norm_parallelogram_cert : polyCheck
    (((f0 + -f1) + -(f2 + -f3)) + ((f0+f1)+(f2+f3)))
    ((f0+f0)+(f3+f3)) = true := by decide +kernel

private theorem ff_diff_bound (o : N) (x y : H o) :
    B o (D o x y) (D o x y) ≤ (B o x x+B o x x)+(B o y y+B o y y) := by
  have h := TreeR.add_le_add_left (B o (D o x y) (D o x y))
    (omegaHaarCompletion_pair_nonneg o (J o x y))
  rw [add_zero] at h
  have he : B o (D o x y) (D o x y) + B o (J o x y) (J o x y) =
      (B o x x+B o x x)+(B o y y+B o y y) := by
    simp only [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
      omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right]
    exact polyCheck_sound (ρ := lookup [B o x x,B o y x,B o x y,B o y y]) ff_norm_parallelogram_cert
  rw [← he]
  exact h

theorem ff_flag_form_bound (o u v : N) (m n : TreeN) (x : H o) :
    ffFlagForm o u v m n x x ≤
      (B o x x+B o x x)+(B o x x+B o x x) := by
  let f : TreeN → TreeN → R := fun a b => ffFlagCellEnergy o u (ffFlagCell o v b x) a
  let g : TreeN → TreeN → R := fun a b => ffFlagCellEnergy o v (ffFlagCell o u a x) b
  let fs : R := ffFlagSum (fun a => ffFlagSum (f a) n) m
  let gs : R := ffFlagSum (fun a => ffFlagSum (g a) n) m
  have hf : fs ≤ B o x x := by
    unfold fs
    rw [ff_sum_swap]
    exact le_trans (ff_sum_mono (fun b => ff_flag_energy_bound o u (ffFlagCell o v b x) m) n)
      (ff_flag_energy_bound o v x n)
  have hg : gs ≤ B o x x := by
    exact le_trans (ff_sum_mono (fun a => ff_flag_energy_bound o v (ffFlagCell o u a x) n) m)
      (ff_flag_energy_bound o u x m)
  have hmain : ffFlagForm o u v m n x x ≤ ffFlagSum
      (fun a => ffFlagSum (fun b => (f a b+f a b)+(g a b+g a b)) n) m := by
    exact ff_sum_mono (fun a => ff_sum_mono (fun b => ff_diff_bound o _ _) n) m
  have hs : ffFlagSum (fun a => ffFlagSum (fun b => (f a b+f a b)+(g a b+g a b)) n) m =
      (fs+fs)+(gs+gs) := by
    have hh (a : TreeN) : ffFlagSum (fun b => (f a b+f a b)+(g a b+g a b)) n =
        (ffFlagSum (f a) n+ffFlagSum (f a) n)+(ffFlagSum (g a) n+ffFlagSum (g a) n) := by
      rw [ff_sum_add,ff_sum_add,ff_sum_add]
    rw [funext hh,ff_sum_add,ff_sum_add,ff_sum_add]
  rw [hs] at hmain
  exact le_trans hmain (ff_le_add (ff_le_add hf hf) (ff_le_add hg hg))

private theorem ffFlagCommZero (o u v : N) (h : OmegaHaarAnchorLE ⟨v,z⟩ ⟨u,z⟩) (x : H o) :
    ffFlagComm o u v z z x = Z o := by
  change D o (P o ⟨u,z⟩ (P o ⟨v,z⟩ x)) (P o ⟨v,z⟩ (P o ⟨u,z⟩ x)) = _
  rw [omegaHaarCompletion_reminimize_nested_up _ _ _ h,omegaHaarCompletion_reminimize_nested_down _ _ _ h]
  exact (omegaHaarCompletion_difference_zero_iff _ _ _).mpr rfl

theorem ff_flag_base_cross (o u v : N) (h : OmegaHaarAnchorLE ⟨v,z⟩ ⟨u,z⟩) (x : H o) :
    ffFlagComm o u v z (s z) x = omegaHaarCompletion_commutator o ⟨u,z⟩ ⟨v,s z⟩ x := by
  change D o (P o ⟨u,z⟩ (D o (P o ⟨v,s z⟩ x) (P o ⟨v,z⟩ x)))
    (D o (P o ⟨v,s z⟩ (P o ⟨u,z⟩ x)) (P o ⟨v,z⟩ (P o ⟨u,z⟩ x))) = _
  rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_nested_up _ _ _ h,
    omegaHaarCompletion_reminimize_nested_down _ _ _ h]
  apply omegaHaarCompletion_pair_ext o
  intro y
  unfold omegaHaarCompletion_commutator
  simp only [omegaHaarCompletion_pair_difference_right,neg_add,neg_neg]
  rw [add_add_add_comm,neg_add_cancel,add_zero]

theorem ff_flag_actual_cross_sample (o : N) (c : Child (r248Arity z)) :
    let x := r249Eta o z [c]
    let l := r249Lambda z (s z) (Word.depth [c])
    ffFlagForm o o (omegaStep z o c.idx) z (s z) x x = F ((𝟙 + -l)*l) := by
  dsimp only
  let v := omegaStep z o c.idx
  have h : OmegaHaarAnchorLE ⟨v,z⟩ ⟨o,z⟩ := p3gp_anchor_le o z c.idx c.lt
  change B o (ffFlagComm o o v z z _) (ffFlagComm o o v z z _) +
    B o (ffFlagComm o o v z (s z) _) (ffFlagComm o o v z (s z) _) = _
  rw [ffFlagCommZero o o v h,omegaHaarCompletion_pair_zero_right,zero_add,ff_flag_base_cross o o v h]
  change B o (omegaHaarCompletion_commutator o (r249Base o z) (r249Deep o z (s z) [c]) (r249Eta o z [c]))
    (omegaHaarCompletion_commutator o (r249Base o z) (r249Deep o z (s z) [c]) (r249Eta o z [c])) = _
  rw [p3og_angle_sample o (r249Base o z) (r249Deep o z (s z) [c]) _ _ _ (p3cy_adjacent_angle_mode o z c),
    omegaHaarCompletion_pair_self,p3cy_adjacent_angle_unit,mul_one]
  rw [← TreeR.ofQ_one (K := QStar),← TreeR.ofQ_neg,← TreeR.ofQ_add,← TreeR.ofQ_mul]

theorem ff_flag_actual_cross_positive (o : N) (c : Child (r248Arity z)) :
    𝟘 < ffFlagForm o o (omegaStep z o c.idx) z (s z) (r249Eta o z [c]) (r249Eta o z [c]) := by
  rw [ff_flag_actual_cross_sample]
  apply TreeR.ofQ_lt_ofQ (q := _)
  have h := p3cy_adjacent_angle_strict z c
  apply TOField.mul_pos _ h.1
  have hh := TOField.add_lt_add_left (-r249Lambda z (s z) (Word.depth [c])) h.2
  rw [neg_add_cancel,add_comm] at hh
  exact hh

theorem ff_flag_cell_transport (o u : N) (t : TreeZ) (i : TreeN) (x : H o) :
    p3selTransport t o (ffFlagCell o u i x) =
      ffFlagCell o (r237TranslateAnchor (-t) ⟨u,z⟩).root i (p3selTransport t o x) := by
  cases i with
  | nil => exact p3sel_transport_covariant t o ⟨u,z⟩ x
  | cons h n =>
    cases h
    change p3selTransport t o (D o (P o ⟨u,s n⟩ x) (P o ⟨u,n⟩ x)) = _
    rw [p3gp_transport_difference,p3sel_transport_covariant,p3sel_transport_covariant]
    rfl

theorem ff_flag_form_transport (o u v : N) (t : TreeZ) (m n : TreeN) (x y : H o) :
    ffFlagForm o (r237TranslateAnchor (-t) ⟨u,z⟩).root (r237TranslateAnchor (-t) ⟨v,z⟩).root
      m n (p3selTransport t o x) (p3selTransport t o y) = ffFlagForm o u v m n x y := by
  unfold ffFlagForm
  congr 1
  funext a
  congr 1
  funext b
  have hc (w : H o) :
      p3selTransport t o (ffFlagComm o u v a b w) =
        ffFlagComm o (r237TranslateAnchor (-t) ⟨u,z⟩).root (r237TranslateAnchor (-t) ⟨v,z⟩).root a b
          (p3selTransport t o w) := by
    unfold ffFlagComm
    rw [p3gp_transport_difference,ff_flag_cell_transport,ff_flag_cell_transport,ff_flag_cell_transport,
      ff_flag_cell_transport]
  rw [← hc x,← hc y,p3sel_transport_pair]

def ffComplementAdjacent (o : N) (a b c d : OmegaHaarAnchorIndex) : Prop :=
  ∃ x : H o, p3ogComm o a b c d x ≠ Z o

theorem ff_complement_same_edge_clique (o : N) (b d : TreeN) (hlt : TreeN.PathLT b d)
    (c : Child (r248Arity b)) :
    let v := omegaStep z o c.idx
    ffComplementAdjacent o ⟨o,d⟩ ⟨v,d⟩ ⟨o,b⟩ ⟨v,b⟩ := by
  dsimp only
  let v := omegaStep z o c.idx
  let l := r249Lambda b d (Word.depth [c])
  let x := r249Eta o b [c]
  have hbd := TreeN.le_of_lt hlt
  have hp := r249C_lambda_pos b d hlt c []
  have hq := r249C_lambda_lt_one b d hbd (Word.depth [c])
  have hg : (𝟘 : QStar) < (𝟙 + -l)*l := by
    refine TOField.mul_pos ?_ hp
    have hh := TOField.add_lt_add_left (-l) hq
    rw [neg_add_cancel,add_comm] at hh
    exact hh
  refine ⟨x,?_⟩
  intro hz
  have h := p3og_same_path o o v b d hbd
    (show OmegaSelectedWordReach z o (r248Arity b) v from (p3gp_anchor_le o b c.idx c.lt).2) x
  have hx : omegaHaarCompletion_commutator o (r249Base o b) (r249Deep o b d [c]) x = Z o :=
    h.symm.trans hz
  have he := p3og_angle_energy o (r249Base o b) (r249Deep o b d [c]) (F l) x
    (r249_eta_angleMode o b d hbd [c])
  change omegaHaarCompletion_energy o _ = ((𝟙 + -(F l))*(F l))*omegaHaarCompletion_energy o (r249Eta o b [c]) at he
  rw [hx,← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_zero_right,
    p3cy_adjacent_angle_unit,mul_one,← TreeR.ofQ_one (K := QStar),← TreeR.ofQ_neg,
    ← TreeR.ofQ_add,← TreeR.ofQ_mul] at he
  exact TreeR.lt_irrefl _ (he.symm ▸ (TreeR.ofQ_lt_ofQ hg))

theorem ff_flag_cell_selfAdjoint (o u : N) (i : TreeN) (x y : H o) :
    B o (ffFlagCell o u i x) y = B o x (ffFlagCell o u i y) := by
  cases i with
  | nil => exact omegaHaarCompletion_reminimize_selfAdjoint o ⟨u,z⟩ x y
  | cons h n =>
    cases h
    exact p3net_delta_symm o ⟨u,s n⟩ ⟨u,n⟩ x y

theorem ff_flag_comm_skew (o u v : N) (i j : TreeN) (x y : H o) :
    B o (ffFlagComm o u v i j x) y = -B o x (ffFlagComm o u v i j y) := by
  unfold ffFlagComm
  simp only [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
    ff_flag_cell_selfAdjoint,neg_add,neg_neg]
  exact add_comm _ _

theorem ff_flag_comm_add (o u v : N) (i j : TreeN) (x y : H o) :
    ffFlagComm o u v i j (J o x y) = J o (ffFlagComm o u v i j x) (ffFlagComm o u v i j y) := by
  apply omegaHaarCompletion_pair_ext o
  intro t
  rw [omegaHaarCompletion_pair_comm o t,ff_flag_comm_skew,omegaHaarCompletion_pair_add_left,
    neg_add,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_comm o t,
    ff_flag_comm_skew,omegaHaarCompletion_pair_comm o t,ff_flag_comm_skew]

theorem ff_flag_form_add_right (o u v : N) (m n : TreeN) (x y w : H o) :
    ffFlagForm o u v m n x (J o y w) =
      ffFlagForm o u v m n x y + ffFlagForm o u v m n x w := by
  unfold ffFlagForm
  simp only [ff_flag_comm_add,omegaHaarCompletion_pair_add_right,ff_sum_add]

theorem ff_flag_form_scale_right (o u v : N) (m n : TreeN) (r : R) (x y : H o) :
    ffFlagForm o u v m n x (omegaHaarCompletion_scale o r y) = r * ffFlagForm o u v m n x y := by
  have hc (i j : TreeN) :
      ffFlagComm o u v i j (omegaHaarCompletion_scale o r y) =
        omegaHaarCompletion_scale o r (ffFlagComm o u v i j y) := by
    apply omegaHaarCompletion_pair_ext o
    intro t
    rw [omegaHaarCompletion_pair_comm o t,ff_flag_comm_skew,omegaHaarCompletion_pair_scale_left,
      omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_comm o t,ff_flag_comm_skew,
      ← mul_neg]
  have hm (f : TreeN → R) (k : TreeN) : ffFlagSum (fun i => r*f i) k = r*ffFlagSum f k := by
    induction k with
    | nil => rfl
    | cons h k ih =>
      cases h
      change ffFlagSum (fun i => r*f i) k + r*f (s k) = r*(ffFlagSum f k+f (s k))
      rw [ih,TreeR.left_distrib']
  unfold ffFlagForm
  simp only [hc,omegaHaarCompletion_pair_scale_right,hm]

theorem ff_flag_form_symmetric (o u v : N) (m n : TreeN) (x y : H o) :
    ffFlagForm o u v m n x y = ffFlagForm o u v m n y x := by
  unfold ffFlagForm
  exact congrArg (fun f => ffFlagSum f m) (funext fun a =>
    congrArg (fun g => ffFlagSum g n) (funext fun b => omegaHaarCompletion_pair_comm o _ _))

theorem ff_flag_form_grow_left (o u v : N) (m n : TreeN) (x : H o) :
    ffFlagForm o u v m n x x ≤ ffFlagForm o u v (s m) n x x := by
  have h (i : TreeN) : 𝟘 ≤ ffFlagSum
      (fun b => B o (ffFlagComm o u v i b x) (ffFlagComm o u v i b x)) n := by
    have hz : ffFlagSum (fun _ => (𝟘 : R)) n = 𝟘 := by
      induction n with
      | nil => rfl
      | cons h k ih =>
        cases h
        rw [ffFlagSum,ih,zero_add]
    rw [← hz]
    exact ff_sum_mono (fun b => omegaHaarCompletion_pair_nonneg o (ffFlagComm o u v i b x)) n
  have hh := TreeR.add_le_add_left (ffFlagForm o u v m n x x) (h (s m))
  rw [add_zero] at hh
  exact hh

theorem ff_flag_form_grow_right (o u v : N) (m n : TreeN) (x : H o) :
    ffFlagForm o u v m n x x ≤ ffFlagForm o u v m (s n) x x := by
  unfold ffFlagForm
  apply ff_sum_mono
  intro a
  have h := TreeR.add_le_add_left (ffFlagSum
    (fun b => B o (ffFlagComm o u v a b x) (ffFlagComm o u v a b x)) n)
    (omegaHaarCompletion_pair_nonneg o (ffFlagComm o u v a (s n) x))
  rw [add_zero] at h
  exact h

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_flag_cell_difference
#print axioms LocalStar.Rootless.ff_flag_energy_telescope
#print axioms LocalStar.Rootless.ff_flag_energy_bound
#print axioms LocalStar.Rootless.ff_flag_form_nonneg
#print axioms LocalStar.Rootless.ff_flag_form_bound

#print axioms LocalStar.Rootless.ff_flag_base_cross
#print axioms LocalStar.Rootless.ff_flag_actual_cross_sample
#print axioms LocalStar.Rootless.ff_flag_actual_cross_positive
#print axioms LocalStar.Rootless.ff_flag_cell_transport
#print axioms LocalStar.Rootless.ff_flag_form_transport

#print axioms LocalStar.Rootless.ff_complement_same_edge_clique

#print axioms LocalStar.Rootless.ff_flag_cell_selfAdjoint
#print axioms LocalStar.Rootless.ff_flag_comm_skew
#print axioms LocalStar.Rootless.ff_flag_comm_add
#print axioms LocalStar.Rootless.ff_flag_form_add_right
#print axioms LocalStar.Rootless.ff_flag_form_scale_right
#print axioms LocalStar.Rootless.ff_flag_form_symmetric
#print axioms LocalStar.Rootless.ff_flag_form_grow_left
#print axioms LocalStar.Rootless.ff_flag_form_grow_right
