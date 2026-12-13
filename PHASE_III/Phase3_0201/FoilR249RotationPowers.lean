import Phase3_0201.FoilR249SiblingRotations
import Phase3_0154.ExteriorPackets

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless
open PolyId

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "G" => omegaHaarCompletion_add
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "D" => omegaHaarCompletion_difference
local notation "E" => omegaHaarCompletion_energy
local notation "T" => omegaRealTwo
local notation "W" => p3psWord

def ffR249RepeatedCuts (cs : List OmegaHaarAnchorIndex) : TreeN → List OmegaHaarAnchorIndex
    | [] => []
    | _ :: n => ffR249RepeatedCuts cs n ++ cs

def ffR249RotateCoord (l : F) (z : F × F) : F × F :=
    let c := 𝟙 + -(T*l)
    let g := -(T*(l + -(l*l)))
    (c*z.1 + g*z.2, T*z.1 + c*z.2)

def ffR249DarkCoord (l : F) : TreeN → F × F
    | [] => (𝟘,𝟙)
    | _ :: n => ffR249RotateCoord l (ffR249DarkCoord l n)

private theorem ff_r249_word_depth_append (a b : List OmegaHaarAnchorIndex) :
    Word.depth (a ++ b) = Word.depth a + Word.depth b := by
    induction a with
    | nil => rfl
    | cons c a ih =>
        change TreeN.succ (Word.depth (a ++ b)) = TreeN.succ (Word.depth a) + Word.depth b
        rw [ih, TreeN.succ_add]

theorem ff_r249_repeated_length (cs : List OmegaHaarAnchorIndex) (n : TreeN) :
    Word.depth (ffR249RepeatedCuts cs n) = n * Word.depth cs := by
    induction n with
    | nil => rfl
    | cons c n ih =>
        cases c
        change Word.depth (ffR249RepeatedCuts cs n ++ cs) = TreeN.succ n * Word.depth cs
        rw [ff_r249_word_depth_append, ih, TreeN.succ_mul]
        exact TreeN.add_comm _ _

theorem ff_r249_repeated_eval (p : N) (cs : List OmegaHaarAnchorIndex) (n : TreeN) (x : H p) :
    W p (ffR249RepeatedCuts cs (TreeN.succ n)) x = W p cs (W p (ffR249RepeatedCuts cs n) x) := by
    change W p (ffR249RepeatedCuts cs n ++ cs) x = _
    unfold p3psWord
    rw [List.foldl_append]

theorem ff_r249_rotation_coord_eval (p : N) (cs : List OmegaHaarAnchorIndex) (v x : H p)
    (l : F)
    (hv : W p cs v = G p (S p (𝟙 + -(T*l)) v) (S p T x))
    (hx : W p cs x = G p (S p (-(T*(l + -(l*l)))) v) (S p (𝟙 + -(T*l)) x))
    (z : F × F) :
    W p cs (G p (S p z.1 v) (S p z.2 x)) =
        G p (S p (ffR249RotateCoord l z).1 v) (S p (ffR249RotateCoord l z).2 x) := by
    change p3exRunCuts p cs (G p (S p z.1 v) (S p z.2 x)) = _
    rw [ff_run_add,ff_run_scale,ff_run_scale]
    change G p (S p z.1 (W p cs v)) (S p z.2 (W p cs x)) = _
    rw [hv,hx,omegaHaarCompletion_scale_add,omegaHaarCompletion_scale_add]
    apply omegaHaarCompletion_pair_ext p
    intro w
    unfold ffR249RotateCoord
    simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right]
    let t := PE.var o
    let c := PE.var TreeN.one
    let g := PE.var (TreeN.succ TreeN.one)
    let a := PE.var (TreeN.succ (TreeN.succ TreeN.one))
    let b := PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))
    let m := PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))
    let n := PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))))
    have cert : polyCheck (a*(c*m)+a*(t*n)+(b*(g*m)+b*(c*n))) ((c*a+g*b)*m+(t*a+c*b)*n) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [T,𝟙 + -(T*l),-(T*(l + -(l*l))),z.1,z.2,B p w v,B p w x]) cert

theorem ff_r249_dark_powers (p : N) (cs : List OmegaHaarAnchorIndex) (v x : H p)
    (l : F)
    (hv : W p cs v = G p (S p (𝟙 + -(T*l)) v) (S p T x))
    (hx : W p cs x = G p (S p (-(T*(l + -(l*l)))) v) (S p (𝟙 + -(T*l)) x))
    (n : TreeN) :
    W p (ffR249RepeatedCuts cs n) x =
        G p (S p (ffR249DarkCoord l n).1 v) (S p (ffR249DarkCoord l n).2 x) := by
    induction n with
    | nil =>
        change x = G p (S p 𝟘 v) (S p 𝟙 x)
        rw [omegaHaarCompletion_scale_zero,omegaHaarCompletion_scale_one,omegaHaarCompletion_zero_add]
    | cons c n ih =>
        cases c
        change W p (ffR249RepeatedCuts cs (TreeN.succ n)) x = _
        rw [ff_r249_repeated_eval,ih]
        exact ff_r249_rotation_coord_eval p cs v x l hv hx (ffR249DarkCoord l n)

theorem ff_r249_sibling_power_readout (p : N) (q a b : OmegaHaarAnchorIndex)
    (hd : R251EdgeDisjoint a b) (v : H p) (l : F)
    (hv : P p q v = v) (he : P p q (ffSiblingSum p a b v) = S p l v) (n : TreeN) :
    let x := omegaHaarCompletion_residual p q (ffSiblingSum p a b v)
    let y := W p (ffR249RepeatedCuts [a,b,q] n) x
    let z := ffR249DarkCoord l n
    P p q y = S p z.1 v ∧
        omegaHaarCompletion_residual p q y = S p z.2 x ∧
        E p (omegaHaarCompletion_residual p q y) = (z.2*z.2)*E p x := by
    dsimp only
    let x := omegaHaarCompletion_residual p q (ffSiblingSum p a b v)
    let y := W p (ffR249RepeatedCuts [a,b,q] n) x
    let z := ffR249DarkCoord l n
    have hx : P p q x = Z p := (ff_r249_sibling_dark_eigenlift p q a b hd v l he).1
    have hs := ff_r249_sibling_defect_plane p q a b hd v l hv he
    have h : y = G p (S p z.1 v) (S p z.2 x) :=
        ff_r249_dark_powers p [a,b,q] v x l hs.2.2.1 hs.2.2.2 n
    have hr : P p q y = S p z.1 v := by
        rw [h,omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
            omegaHaarCompletion_reminimize_scale,hv,hx,omegaHaarCompletion_scale_zeroVector,
            omegaHaarCompletion_add_zero]
    have hc : omegaHaarCompletion_residual p q y = S p z.2 x := by
        change D p y (P p q y) = _
        rw [hr,h]
        apply omegaHaarCompletion_pair_ext p
        intro w
        rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
            add_right_comm,add_neg_cancel,zero_add]
    exact ⟨hr,hc,by rw [hc,omegaHaarCompletion_energy_scale]⟩

theorem ff_r249_dark_coord_chebyshev (l : F) (n : TreeN) :
    (ffR249DarkCoord l (TreeN.succ (TreeN.succ n))).2 =
        (T*(𝟙 + -(T*l)))*(ffR249DarkCoord l (TreeN.succ n)).2 + -(ffR249DarkCoord l n).2 := by
    let z := ffR249DarkCoord l n
    change (ffR249RotateCoord l (ffR249RotateCoord l z)).2 =
        (T*(𝟙 + -(T*l)))*(ffR249RotateCoord l z).2 + -z.2
    let t := PE.one+PE.one
    let k := PE.var o
    let a := PE.var TreeN.one
    let b := PE.var (TreeN.succ TreeN.one)
    let c := PE.one + -(t*k)
    let g := -(t*(k + -(k*k)))
    have cert : polyCheck (t*(c*a+g*b)+c*(t*a+c*b)) ((t*c)*(t*a+c*b)+-b) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [l,z.1,z.2]) cert

theorem ff_r249_215_word_length (a b q : OmegaHaarAnchorIndex) :
    let three := TreeN.succ TreeN.two
    let four := TreeN.succ three
    let five := TreeN.succ four
    let six := TreeN.succ five
    let ten := five + five
    let n215 := TreeN.two * ten * ten + ten + five
    let n645 := six * ten * ten + four * ten + five
    Word.depth (ffR249RepeatedCuts [a,b,q] n215) = n645 := by
    dsimp only
    exact ff_r249_repeated_length [a,b,q] _

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_r249_repeated_length
#print axioms LocalStar.Rootless.ff_r249_repeated_eval
#print axioms LocalStar.Rootless.ff_r249_rotation_coord_eval
#print axioms LocalStar.Rootless.ff_r249_dark_powers
#print axioms LocalStar.Rootless.ff_r249_sibling_power_readout
#print axioms LocalStar.Rootless.ff_r249_dark_coord_chebyshev
#print axioms LocalStar.Rootless.ff_r249_215_word_length
