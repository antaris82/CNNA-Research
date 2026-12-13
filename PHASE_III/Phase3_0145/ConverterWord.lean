import Phase3_0145.PrimitiveFront

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

local notation "Node" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "W" => R248Word TreeN.zero
local notation "P" => omegaHaarCompletion_reminimize
local notation "R" => omegaHaarCompletion_reflection
local notation "ip" => omegaHaarCompletion_pair
local notation "ad" => omegaHaarCompletion_add
local notation "sc" => omegaHaarCompletion_scale
local notation "subV" => omegaHaarCompletion_difference
local notation "zV" => omegaHaarCompletion_zero
local notation "d2" => TreeN.succ TreeN.one
local notation "d3" => TreeN.succ d2
local notation "d4" => TreeN.succ d3

def p3cvLine (g : Node) (a x : H g) : H g :=
  subV g (sc g (omegaRealTwo * ip g a x) a) x

theorem p3cv_line_pair (g : Node) (a x y : H g) :
    ip g y (p3cvLine g a x) = (omegaRealTwo * ip g a x) * ip g y a + -ip g y x := by
  unfold p3cvLine
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right]

def p3cvShellWord (o : Node) (w : W) (x : H o) : H o :=
  R o (r249Deep o TreeN.zero TreeN.zero w)
    (R o (r249Deep o TreeN.zero TreeN.zero (p3daBinaryChild::w))
      (R o (r249Deep o TreeN.zero TreeN.zero (cnnaBinaryOne::w)) x))

theorem p3cv_shell_word_line (o : Node) (w : W) (x : H o) :
    p3cvShellWord o w x = p3cvLine o (p3daBinaryMode o w) x := by
  unfold p3cvShellWord
  rw [p3de_binary_shell_word]
  unfold r165ProjectorReflection p3cvLine
  rw [cnna_binary_shell_rank_one,omegaHaarCompletion_scale_mul,
    omegaHaarCompletion_pair_comm o x (p3daBinaryMode o w)]

theorem p3cv_conjugate (g : Node) (A B : H g → H g) (y x : H g)
    (hAB : ∀ z, A (B z) = z)
    (hA : ∀ u v, ip g (A u) (A v) = ip g u v) :
    A (p3cvLine g y (B x)) = p3cvLine g (A y) x := by
  apply omegaHaarCompletion_pair_ext g
  intro z
  have hp (v : H g) : ip g z (A v) = ip g (B z) v := by
    calc
      _ = ip g (A (B z)) (A v) := congrArg (fun q => ip g q (A v)) (hAB z).symm
      _ = _ := hA _ _
  rw [hp,p3cv_line_pair,p3cv_line_pair,hp]
  have h1 := hA y (B x)
  rw [hAB] at h1
  have h2 := hA (B z) (B x)
  rw [hAB,hAB] at h2
  rw [h1,h2]

local notation "D" => (fun o n w x => p3pfWord o o d2 n w x)

def p3cvA (o : Node) (w : W) (x : H o) : H o :=
  D o d3 w (D o d2 w (D o d4 w x))

def p3cvB (o : Node) (w : W) (x : H o) : H o :=
  D o d3 w (D o d2 w (D o TreeN.one w x))

def p3cvAi (o : Node) (w : W) (x : H o) : H o :=
  D o d4 w (D o d2 w (D o d3 w x))

def p3cvBi (o : Node) (w : W) (x : H o) : H o :=
  D o TreeN.one w (D o d2 w (D o d3 w x))

theorem p3cv_A_inv (o : Node) (w : W) (x : H o) : p3cvA o w (p3cvAi o w x) = x := by
  unfold p3cvA p3cvAi
  simp only [p3pf_word_invol]

theorem p3cv_B_inv (o : Node) (w : W) (x : H o) : p3cvB o w (p3cvBi o w x) = x := by
  unfold p3cvB p3cvBi
  simp only [p3pf_word_invol]

theorem p3cv_A_pair (o : Node) (w : W) (x y : H o) :
    ip o (p3cvA o w x) (p3cvA o w y) = ip o x y := by
  unfold p3cvA
  simp only [p3pf_word_pair]

theorem p3cv_B_pair (o : Node) (w : W) (x y : H o) :
    ip o (p3cvB o w x) (p3cvB o w y) = ip o x y := by
  unfold p3cvB
  simp only [p3pf_word_pair]

theorem p3cv_middle (o : Node) (w : W) (x : H o) :
    p3cvBi o w (p3cvA o w x) = D o TreeN.one w (D o d4 w x) := by
  unfold p3cvBi p3cvA
  simp only [p3pf_word_invol]

def p3cvT (o : Node) (w : W) (x : H o) : H o :=
  p3cvB o w (p3cvShellWord o w (D o TreeN.one w (D o d4 w
    (p3cvShellWord o w (p3cvAi o w x)))))

theorem p3cv_word_identified (o : Node) (w : W) (x : H o) :
    p3cvT o w x =
      p3cvLine o (p3cvB o w (p3daBinaryMode o w))
        (p3cvLine o (p3cvA o w (p3daBinaryMode o w)) x) := by
  unfold p3cvT
  rw [← p3cv_middle,p3cv_shell_word_line,p3cv_shell_word_line,
    p3cv_conjugate o (p3cvA o w) (p3cvAi o w) _ _ (p3cv_A_inv o w) (p3cv_A_pair o w),
    p3cv_conjugate o (p3cvB o w) (p3cvBi o w) _ _ (p3cv_B_inv o w) (p3cv_B_pair o w)]

theorem p3cv_word_passes (o : Node) (w : W) (x : H o)
    (ha : ip o (p3cvA o w (p3daBinaryMode o w)) x = 𝟘)
    (hb : ip o (p3cvB o w (p3daBinaryMode o w)) x = 𝟘) :
    p3cvT o w x = x := by
  rw [p3cv_word_identified]
  apply omegaHaarCompletion_pair_ext o
  intro z
  simp only [p3cv_line_pair,ha,hb,mul_zero,zero_mul,neg_zero,zero_add,neg_neg]


def p3cvFrontLetters (o : Node) (d : TreeN) : TreeN → W → List OmegaHaarAnchorIndex
  | [], w => [r249Deep o TreeN.zero d w]
  | _::n, w => p3cvFrontLetters o d n (p3daBinaryChild::w) ++
      p3cvFrontLetters o d n (cnnaBinaryOne::w)

def p3cvEval (o : Node) : List OmegaHaarAnchorIndex → H o → H o
  | [], x => x
  | a::w, x => R o a (p3cvEval o w x)

theorem p3cv_eval_append (o : Node) (a b : List OmegaHaarAnchorIndex) (x : H o) :
    p3cvEval o (a++b) x = p3cvEval o a (p3cvEval o b x) := by
  induction a with
  | nil => rfl
  | cons h a ih =>
    change R o h (p3cvEval o (a++b) x) = R o h (p3cvEval o a (p3cvEval o b x))
    rw [ih]

theorem p3cv_eval_front (o : Node) (d n : TreeN) (w : W) (x : H o) :
    p3cvEval o (p3cvFrontLetters o d n w) x = p3pfWord o o d n w x := by
  induction n generalizing w x with
  | nil => rfl
  | cons _ n ih => simp only [p3cvFrontLetters,p3cv_eval_append,ih,p3pfWord]

def p3cvShellLetters (o : Node) (w : W) : List OmegaHaarAnchorIndex :=
  [r249Deep o TreeN.zero TreeN.zero w,
   r249Deep o TreeN.zero TreeN.zero (p3daBinaryChild::w),
   r249Deep o TreeN.zero TreeN.zero (cnnaBinaryOne::w)]

def p3cvLetters (o : Node) (w : W) : List OmegaHaarAnchorIndex :=
  let f := fun n => p3cvFrontLetters o d2 n w
  f d3 ++ f d2 ++ f TreeN.one ++ p3cvShellLetters o w ++ f TreeN.one ++ f d4 ++
    p3cvShellLetters o w ++ f d4 ++ f d2 ++ f d3

theorem p3cv_eval_converter (o : Node) (w : W) (x : H o) :
    p3cvEval o (p3cvLetters o w) x = p3cvT o w x := by
  unfold p3cvLetters p3cvT p3cvB p3cvAi
  simp only [p3cv_eval_append,p3cv_eval_front]
  rfl

theorem p3cv_letter_count (o : Node) (w : W) : Word.depth (p3cvLetters o w) = TreeN.two * (TreeN.one + TreeN.two * (d4*d4)) := by
  rfl


theorem p3cv_A_original_order (o : Node) (w : W) (x : H o) :
    p3cvA o w x = D o d4 w (D o d3 w (D o d2 w x)) := by
  unfold p3cvA
  have h24 : TreeN.PathLE d2 d4 := TreeN.le_add d2 d2
  have h34 : TreeN.PathLE d3 d4 := TreeN.le_add d3 TreeN.one
  have he := p3pf_words_comm o o d2 TreeN.one d3 w x h24
  have hf := p3pf_words_comm o o d2 d2 d3 w (D o d2 w x) h34
  dsimp only at hf ⊢
  rw [he,hf]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3cv_line_pair
#print axioms LocalStar.Rootless.p3cv_shell_word_line
#print axioms LocalStar.Rootless.p3cv_conjugate
#print axioms LocalStar.Rootless.p3cv_A_inv
#print axioms LocalStar.Rootless.p3cv_B_inv
#print axioms LocalStar.Rootless.p3cv_A_pair
#print axioms LocalStar.Rootless.p3cv_B_pair
#print axioms LocalStar.Rootless.p3cv_middle
#print axioms LocalStar.Rootless.p3cv_word_identified
#print axioms LocalStar.Rootless.p3cv_word_passes
#print axioms LocalStar.Rootless.p3cv_eval_append
#print axioms LocalStar.Rootless.p3cv_eval_front
#print axioms LocalStar.Rootless.p3cv_eval_converter
#print axioms LocalStar.Rootless.p3cv_letter_count
#print axioms LocalStar.Rootless.p3cv_A_original_order
