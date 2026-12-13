import Phase3_0104.BinaryAtoms

set_option maxHeartbeats 1500000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

local notation "Node" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "W" => R248Word TreeN.zero
local notation "Zc" => p3daBinaryChild
local notation "Oc" => cnnaBinaryOne
local notation "P" => omegaHaarCompletion_reminimize
local notation "ad" => omegaHaarCompletion_add
local notation "sc" => omegaHaarCompletion_scale
local notation "en" => (fun o => r249Eta o TreeN.zero)
local notation "halfR" => TreeR.ofQ (inv (r249P TreeN.zero))

theorem p3front_half_twice : halfR + halfR = (𝟙 : TreeR QStar) := by
  calc
    _ = omegaRealTwo * halfR := by unfold omegaRealTwo; rw [right_distrib, one_mul]
    _ = 𝟙 := r165Two_half

theorem p3front_other_mode (o : Node) (w : W) :
    r249Eval o TreeN.zero w Oc = sc o (-𝟙) (p3daBinaryMode o w) := by
  have hn : Zc ≠ Oc := by intro h; cases h
  have ha := r249_amp_other TreeN.zero Oc Zc hn
  have he := p3da_binary_block_line o w (r249Amplitude TreeN.zero Oc) (r249_amp_balanced _ _)
  change r249Eval o TreeN.zero w Oc =
    sc o (TreeR.ofQ (r249Amplitude TreeN.zero Oc (Zc).idx)) (p3daBinaryMode o w) at he
  rw [ha] at he
  have hm : TreeR.ofQ (- inv (natCast (TreeN.succ TreeN.zero) : QStar)) = -(𝟙 : TreeR QStar) := by
    change TreeR.ofQ (- inv (𝟙 : QStar)) = _
    rw [inv_one, TreeR.ofQ_neg, TreeR.ofQ_one]
  rw [hm] at he
  exact he

theorem p3front_eta_split (o : Node) (w : W) :
    ad o (en o (Zc :: w)) (en o (Oc :: w)) = en o w := by
  have he := p3front_other_mode o w
  change ad o (r249Eta o TreeN.zero (Zc :: w)) (r249Eta o TreeN.zero (Oc :: w)) = _
  rw [r249_eta_cons, r249_eta_cons, he]
  change ad o (ad o (sc o halfR (en o w)) (p3daBinaryMode o w))
    (ad o (sc o halfR (en o w)) (sc o (-𝟙) (p3daBinaryMode o w))) = _
  let e := p3daBinaryMode o w
  let f := sc o halfR (en o w)
  have hc : ad o e (sc o (-𝟙) e) = omegaHaarCompletion_zero o := by
    calc
      _ = ad o (sc o 𝟙 e) (sc o (-𝟙) e) :=
        congrArg (fun x => ad o x (sc o (-𝟙) e)) (omegaHaarCompletion_scale_one o e).symm
      _ = _ := by
        rw [← omegaHaarCompletion_scale_add_scalar, add_neg_cancel, omegaHaarCompletion_scale_zero]
  change ad o (ad o f e) (ad o f (sc o (-𝟙) e)) = _
  rw [omegaHaarCompletion_add_assoc, ← omegaHaarCompletion_add_assoc o e,
    omegaHaarCompletion_add_comm o e f, omegaHaarCompletion_add_assoc o f,
    hc, omegaHaarCompletion_add_zero]
  unfold f
  rw [← omegaHaarCompletion_scale_add_scalar, p3front_half_twice, omegaHaarCompletion_scale_one]

def p3frontSum (o : Node) (d : TreeN) (x : H o) : TreeN → W → H o
  | [], w => P o (r249Deep o TreeN.zero d w) x
  | _ :: n, w => ad o (p3frontSum o d x n (Zc :: w)) (p3frontSum o d x n (Oc :: w))


def p3frontDecay : TreeN → TreeR QStar
  | [] => 𝟙
  | _ :: n => p3frontDecay n * halfR

theorem p3front_ancestor_shadow (o : Node) (d : TreeN) (hd : TreeN.PathLE TreeN.zero d)
    (w : W) (A : TreeN → QStar)
    (hA : FinSum.sumC (r248Arity TreeN.zero) (fun j => A j.idx) = 𝟘)
    (c : Child (r248Arity TreeN.zero)) (n : TreeN) (s : W) :
    P o (r249Base o TreeN.zero)
        (p3frontSum o d (r249Block o TreeN.zero w A) n (appL (appL s [c]) w)) =
      sc o (p3frontDecay n * (TreeR.ofQ (r249Coeff TreeN.zero A c s) *
        TreeR.ofQ (r248CEnergy TreeN.zero d))) (r249Eta o TreeN.zero (appL (appL s [c]) w)) := by
  induction n generalizing s with
  | nil =>
    rw [p3frontSum, p3frontDecay, one_mul]
    have h := r249_ancestor_action o TreeN.zero d hd s c w A hA
    unfold omegaHaarAngle at h
    rw [r228_block_fixed o (r249Base o TreeN.zero) w A] at h
    exact h
  | cons z n ih =>
    cases z; rw [p3frontSum, omegaHaarCompletion_reminimize_add]
    change ad o
      (P o (r249Base o TreeN.zero) (p3frontSum o d (r249Block o TreeN.zero w A) n
        (appL (appL (Zc::s) [c]) w)))
      (P o (r249Base o TreeN.zero) (p3frontSum o d (r249Block o TreeN.zero w A) n
        (appL (appL (Oc::s) [c]) w))) = _
    rw [ih, ih, r249_coeff_cons, r249_coeff_cons, TreeR.ofQ_mul, ← mul_assoc, ← mul_assoc,
      ← omegaHaarCompletion_scale_add, p3frontDecay]
    rw [mul_assoc (p3frontDecay n * halfR)]
    change sc o ((p3frontDecay n * halfR) * (TreeR.ofQ (r249Coeff TreeN.zero A c s) *
      TreeR.ofQ (r248CEnergy TreeN.zero d))) (ad o
        (r249Eta o TreeN.zero (Zc :: appL (appL s [c]) w))
        (r249Eta o TreeN.zero (Oc :: appL (appL s [c]) w))) = _
    rw [p3front_eta_split]


theorem p3front_eta_single (o : Node) (c : Child (r248Arity TreeN.zero)) :
    r249Eta o TreeN.zero [c] = r249Eval o TreeN.zero [] c := by
  rw [r249_eta_cons]
  change ad o (sc o halfR (omegaHaarCompletion_zero o)) (r249Eval o TreeN.zero [] c) = _
  rw [omegaHaarCompletion_scale_zeroVector, omegaHaarCompletion_zero_add]


theorem p3front_eta_contrast (o : Node) (w : W) (k : TreeR QStar) :
    ad o (sc o k (r249Eta o TreeN.zero (Zc::w)))
      (sc o (-k) (r249Eta o TreeN.zero (Oc::w))) =
      sc o (omegaRealTwo*k) (p3daBinaryMode o w) := by
  rw [r249_eta_cons, r249_eta_cons, p3front_other_mode]
  let e := p3daBinaryMode o w
  let f := sc o halfR (en o w)
  change ad o (sc o k (ad o f e)) (sc o (-k) (ad o f (sc o (-𝟙) e))) = _
  rw [omegaHaarCompletion_scale_add, omegaHaarCompletion_scale_add,
    omegaHaarCompletion_scale_mul o e (-k) (-𝟙), neg_mul_neg, mul_one]
  let a := sc o k f
  let b := sc o (-k) f
  let c := sc o k e
  change ad o (ad o a c) (ad o b c) = _
  rw [omegaHaarCompletion_add_assoc o a c, ← omegaHaarCompletion_add_assoc o c b c,
    omegaHaarCompletion_add_comm o c b, omegaHaarCompletion_add_assoc o b c c,
    ← omegaHaarCompletion_add_assoc o a b]
  have hc : ad o a b = omegaHaarCompletion_zero o := by
    unfold a b
    rw [← omegaHaarCompletion_scale_add_scalar, add_neg_cancel, omegaHaarCompletion_scale_zero]
  rw [hc, omegaHaarCompletion_zero_add]
  unfold c omegaRealTwo
  rw [← omegaHaarCompletion_scale_add_scalar, right_distrib, one_mul]


theorem p3front_node_shadow (o : Node) (d : TreeN) (hd : TreeN.PathLE TreeN.zero d) (n : TreeN) (w : W) :
    P o (r249Base o TreeN.zero) (p3frontSum o d (p3daBinaryMode o w) (TreeN.succ n) w) =
      sc o (omegaRealTwo * (p3frontDecay n * TreeR.ofQ (r248CEnergy TreeN.zero d)))
        (p3daBinaryMode o w) := by
  rw [show TreeN.succ n = UnitChild.only :: n from rfl, p3frontSum, omegaHaarCompletion_reminimize_add]
  let A := r249Amplitude TreeN.zero Zc
  have ha := r249_amp_balanced TreeN.zero Zc
  have h0 := p3front_ancestor_shadow o d hd w A ha Zc n []
  have h1 := p3front_ancestor_shadow o d hd w A ha Oc n []
  change P o (r249Base o TreeN.zero) (p3frontSum o d (p3daBinaryMode o w) n (Zc::w)) =
    sc o (p3frontDecay n * (TreeR.ofQ (r249Coeff TreeN.zero A Zc []) *
      TreeR.ofQ (r248CEnergy TreeN.zero d))) (r249Eta o TreeN.zero (Zc::w)) at h0
  change P o (r249Base o TreeN.zero) (p3frontSum o d (p3daBinaryMode o w) n (Oc::w)) =
    sc o (p3frontDecay n * (TreeR.ofQ (r249Coeff TreeN.zero A Oc []) *
      TreeR.ofQ (r248CEnergy TreeN.zero d))) (r249Eta o TreeN.zero (Oc::w)) at h1
  have hn : Oc ≠ Zc := by intro h; cases h
  have hneg : TreeR.ofQ (r249Coeff TreeN.zero A Oc []) = -(𝟙 : TreeR QStar) := by
    rw [r249_coeff_nil]
    change TreeR.ofQ (r249Amplitude TreeN.zero Zc (Oc).idx) = _
    rw [r249_amp_other _ _ _ hn]
    change TreeR.ofQ (-inv (𝟙 : QStar)) = _
    rw [inv_one, TreeR.ofQ_neg, TreeR.ofQ_one]
  rw [r249_coeff_nil] at h0
  have hpos : TreeR.ofQ (A (Zc).idx) = (𝟙 : TreeR QStar) := by
    unfold A
    rw [r249_amp_selected, TreeR.ofQ_one]
  rw [hpos, one_mul] at h0
  rw [hneg, neg_mul, one_mul, mul_neg] at h1
  rw [h0, h1, p3front_eta_contrast]

def p3frontGlobal (o g : Node) (d : TreeN) (x : H g) : TreeN → W → H g
  | [], w => P g (r249Deep o TreeN.zero d w) x
  | _ :: n, w => ad g (p3frontGlobal o g d x n (Zc :: w)) (p3frontGlobal o g d x n (Oc :: w))

theorem p3front_rebase (o g : Node) (d : TreeN) (x : H o) (n : TreeN) (w : W) :
    omegaHaarCompletion_rebase o g (p3frontSum o d x n w) =
      p3frontGlobal o g d (omegaHaarCompletion_rebase o g x) n w := by
  induction n generalizing w with
  | nil =>
    exact omegaHaarCompletion_reminimize_rebase o g _ _
  | cons z n ih =>
    cases z; rw [p3frontSum, p3frontGlobal, omegaHaarCompletion_rebase_add, ih, ih]

theorem p3front_node_global (o g : Node) (d : TreeN) (hd : TreeN.PathLE TreeN.zero d) (n : TreeN) (w : W) :
    P g (r249Base o TreeN.zero)
        (p3frontGlobal o g d (omegaHaarCompletion_rebase o g (p3daBinaryMode o w)) (TreeN.succ n) w) =
      sc g (omegaRealTwo * (p3frontDecay n * TreeR.ofQ (r248CEnergy TreeN.zero d)))
        (omegaHaarCompletion_rebase o g (p3daBinaryMode o w)) := by
  rw [← p3front_rebase, ← omegaHaarCompletion_reminimize_rebase,
    p3front_node_shadow o d hd, omegaHaarCompletion_rebase_scale]


theorem p3front_predecessor_shadow (o : Node) (d : TreeN) (hd : TreeN.PathLE TreeN.zero d) :
    P o (r249Deep o TreeN.zero d [Zc,Zc]) (p3daBinaryMode o []) =
      sc o halfR (P o (r249Deep o TreeN.zero d [Zc,Zc]) (p3daBinaryMode o [Zc])) := by
  let A := r249Amplitude TreeN.zero Zc
  have ha := r249_amp_balanced TreeN.zero Zc
  have h0 := r249_Q_ancestor o TreeN.zero d hd [Zc] Zc [] A ha
  have h1 := r249_Q_ancestor o TreeN.zero d hd [] Zc [Zc] A ha
  change P o (r249Deep o TreeN.zero d [Zc,Zc]) (p3daBinaryMode o []) =
    sc o (TreeR.ofQ (r249Coeff TreeN.zero A Zc [Zc]))
      (r249Profile o TreeN.zero d hd [Zc,Zc]) at h0
  change P o (r249Deep o TreeN.zero d [Zc,Zc]) (p3daBinaryMode o [Zc]) =
    sc o (TreeR.ofQ (r249Coeff TreeN.zero A Zc []))
      (r249Profile o TreeN.zero d hd [Zc,Zc]) at h1
  rw [h0, h1, r249_coeff_cons, TreeR.ofQ_mul, omegaHaarCompletion_scale_mul]

theorem p3front_predecessor_global (o g : Node) (d : TreeN) (hd : TreeN.PathLE TreeN.zero d) :
    P g (r249Deep o TreeN.zero d [Zc,Zc]) (omegaHaarCompletion_rebase o g (p3daBinaryMode o [])) =
      sc g halfR (P g (r249Deep o TreeN.zero d [Zc,Zc])
        (omegaHaarCompletion_rebase o g (p3daBinaryMode o [Zc]))) := by
  rw [← omegaHaarCompletion_reminimize_rebase, ← omegaHaarCompletion_reminimize_rebase,
    p3front_predecessor_shadow o d hd, omegaHaarCompletion_rebase_scale]

set_option maxRecDepth 3000 in
theorem p3front_quaternary_energy :
    r248CEnergy TreeN.zero (TreeN.succ TreeN.one) =
      (inv (natCast (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))))
        : QStar)) := by
  exact of_decide_eq_true (inst := LocalStar.decEqK _ _) rfl

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3front_half_twice
#print axioms LocalStar.Rootless.p3front_eta_split
#print axioms LocalStar.Rootless.p3front_ancestor_shadow

#print axioms LocalStar.Rootless.p3front_other_mode
#print axioms LocalStar.Rootless.p3front_eta_single
#print axioms LocalStar.Rootless.p3front_node_shadow
#print axioms LocalStar.Rootless.p3front_rebase
#print axioms LocalStar.Rootless.p3front_node_global

#print axioms LocalStar.Rootless.p3front_eta_contrast

#print axioms LocalStar.Rootless.p3front_predecessor_shadow
#print axioms LocalStar.Rootless.p3front_predecessor_global
#print axioms LocalStar.Rootless.p3front_quaternary_energy
