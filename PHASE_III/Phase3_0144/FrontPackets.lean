import Phase3_0144.FrontOperators
import Phase3_0141.HoldingInvariance

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

local notation "Node" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "WordB" => R248Word TreeN.zero
local notation "P" => omegaHaarCompletion_reminimize
local notation "ip" => omegaHaarCompletion_pair
local notation "ad" => omegaHaarCompletion_add
local notation "sc" => omegaHaarCompletion_scale
local notation "J" => omegaHaarCompletion_rebase
local notation "Zc" => p3daBinaryChild
local notation "Oc" => cnnaBinaryOne

def p3euSpineWord : TreeN → WordB → WordB
  | [], w => w
  | _::n, w => p3euSpineWord n (Zc::w)

theorem p3eu_spineword_nested (o : Node) (d k : TreeN) (w : WordB) :
    OmegaHaarAnchorLE (r249Deep o TreeN.zero d (p3euSpineWord k w)) (r249Deep o TreeN.zero d w) := by
  induction k generalizing w with
  | nil => exact omegaHaarAnchorLE_refl _
  | cons z n ih =>
    cases z
    exact omegaHaarAnchorLE_trans _ _ _ (ih (Zc::w)) (p3eu_front_child_nested o d w Zc)

theorem p3eu_front_product_reverse (o g : Node) (d n m : TreeN) (w : WordB)
    (h : TreeN.PathLE n m) (x : H g) :
    p3frontGlobal o g d (p3frontGlobal o g d x n w) m w = p3frontGlobal o g d x m w := by
  apply omegaHaarCompletion_pair_ext g
  intro y
  calc
    _ = ip g (p3frontGlobal o g d y m w) (p3frontGlobal o g d x n w) :=
      (p3eu_front_symm o g d m w y _).symm
    _ = ip g (p3frontGlobal o g d (p3frontGlobal o g d y m w) n w) x :=
      (p3eu_front_symm o g d n w _ x).symm
    _ = _ := by rw [p3eu_front_product o g d n m w h, p3eu_front_symm]

theorem p3eu_front_descendant_step (o g : Node) (d n m k : TreeN) (w : WordB) (x : H g) :
    p3frontGlobal o g d (p3frontGlobal o g d x m (p3euSpineWord k (Zc::w))) (UnitChild.only::n) w =
      p3frontGlobal o g d (p3frontGlobal o g d x m (p3euSpineWord k (Zc::w))) n (Zc::w) := by
  let a := r249Deep o TreeN.zero d (Oc::w)
  let b := r249Deep o TreeN.zero d (Zc::w)
  let v := p3frontGlobal o g d x m (p3euSpineWord k (Zc::w))
  have hv : P g b v = v := p3eu_front_inside o g d m _ b (p3eu_spineword_nested o d k (Zc::w)) x
  have hne : Oc ≠ Zc := by intro h; cases h
  have hz : P g a v = omegaHaarCompletion_zero g := by
    calc
      _ = P g a (P g b v) := congrArg (P g a) hv.symm
      _ = _ := omegaHaarCompletion_reminimize_disjoint_zero g a b v (p3eu_front_siblings_disjoint o d w Oc Zc hne)
  have hf : p3frontGlobal o g d v n (Oc::w) = omegaHaarCompletion_zero g := by
    calc
      _ = p3frontGlobal o g d (P g a v) n (Oc::w) :=
        (p3eu_front_absorbs o g d n (Oc::w) a (omegaHaarAnchorLE_refl _) v).symm
      _ = _ := by rw [hz, p3eu_front_zero]
  change ad g (p3frontGlobal o g d v n (Zc::w)) (p3frontGlobal o g d v n (Oc::w)) = _
  rw [hf, omegaHaarCompletion_add_zero]

theorem p3eu_front_pair_later (o g : Node) (d n m k : TreeN) (u w : WordB)
    (hne : u ≠ p3euSpineWord k w) :
    ip g (J o g (p3daBinaryMode o u))
      (p3frontGlobal o g d (p3frontGlobal o g d (J o g (p3daBinaryMode o (p3euSpineWord k w)))
        (TreeN.succ m) (p3euSpineWord k w)) n w) = 𝟘 := by
  induction n generalizing k w with
  | nil =>
    change ip g (J o g (p3daBinaryMode o u))
      (P g (r249Deep o TreeN.zero d w) (p3frontGlobal o g d (J o g (p3daBinaryMode o (p3euSpineWord k w)))
        (TreeN.succ m) (p3euSpineWord k w))) = 𝟘
    rw [p3eu_front_inside o g d (TreeN.succ m) _ _ (p3eu_spineword_nested o d k w)]
    exact p3eu_front_pair_off o g d m u _ hne
  | cons z n ih =>
    cases z
    cases k with
    | nil =>
      change u ≠ w at hne
      change ip g (J o g (p3daBinaryMode o u))
        (p3frontGlobal o g d (p3frontGlobal o g d (J o g (p3daBinaryMode o w)) (TreeN.succ m) w)
          (TreeN.succ n) w) = 𝟘
      rcases TreeN.le_or_lt (TreeN.succ n) (TreeN.succ m) with h | h
      · rw [p3eu_front_product o g d _ _ w h]
        exact p3eu_front_pair_off o g d m u w hne
      · rw [p3eu_front_product_reverse o g d _ _ w (TreeN.le_of_lt h)]
        exact p3eu_front_pair_off o g d n u w hne
    | cons t k =>
      cases t
      change u ≠ p3euSpineWord k (Zc::w) at hne
      change ip g (J o g (p3daBinaryMode o u))
        (p3frontGlobal o g d (p3frontGlobal o g d (J o g (p3daBinaryMode o (p3euSpineWord k (Zc::w))))
          (TreeN.succ m) (p3euSpineWord k (Zc::w))) (UnitChild.only::n) w) = 𝟘
      rw [p3eu_front_descendant_step o g d n (TreeN.succ m) k w]
      exact ih k (Zc::w) hne

theorem p3eu_front_transport (o g : Node) (d n : TreeN) (w : WordB) (x : H g) (t : TreeZ) :
    p3selTransport t g (p3frontGlobal o g d x n w) =
      p3frontGlobal (omegaTranslate TreeN.zero (-t) o) g d (p3selTransport t g x) n w := by
  induction n generalizing w with
  | nil =>
    change p3selTransport t g (P g (r249Deep o TreeN.zero d w) x) =
      P g (r249Deep (omegaTranslate TreeN.zero (-t) o) TreeN.zero d w) (p3selTransport t g x)
    rw [p3sel_transport_covariant]
    change P g ⟨omegaTranslate TreeN.zero (-t) (omegaSelectedWordNode TreeN.zero o w),d⟩ (p3selTransport t g x) = _
    rw [r237_translate_selected]
  | cons z n ih =>
    cases z
    change p3selTransport t g (ad g (p3frontGlobal o g d x n (Zc::w)) (p3frontGlobal o g d x n (Oc::w))) =
      ad g (p3frontGlobal (omegaTranslate TreeN.zero (-t) o) g d (p3selTransport t g x) n (Zc::w))
        (p3frontGlobal (omegaTranslate TreeN.zero (-t) o) g d (p3selTransport t g x) n (Oc::w))
    rw [p3sel_transport_add, ih, ih]

def p3euAtom (o g : Node) (d : TreeN) (w : WordB) (k : Option TreeN) : H g :=
  match k with
  | none => J o g (p3daBinaryMode o w)
  | some n => p3frontGlobal o g d (J o g (p3daBinaryMode o w)) (TreeN.succ n) w

theorem p3eu_atoms_later_orthogonal (o g : Node) (d k : TreeN) (w : WordB) (a b : Option TreeN)
    (hne : w ≠ p3euSpineWord k w) :
    ip g (p3euAtom o g d w a) (p3euAtom o g d (p3euSpineWord k w) b) = 𝟘 := by
  cases a with
  | none =>
    cases b with
    | none =>
      unfold p3euAtom
      rw [r252_rebase_pair, p3da_binary_mode_orth o _ _ hne]
    | some m => exact p3eu_front_pair_off o g d m w _ hne
  | some n =>
    cases b with
    | none =>
      rw [omegaHaarCompletion_pair_comm]
      exact p3eu_front_pair_off o g d n _ w (Ne.symm hne)
    | some m =>
      change ip g (p3frontGlobal o g d (J o g (p3daBinaryMode o w)) (TreeN.succ n) w)
        (p3frontGlobal o g d (J o g (p3daBinaryMode o (p3euSpineWord k w))) (TreeN.succ m) (p3euSpineWord k w)) = 𝟘
      rw [p3eu_front_symm]
      exact p3eu_front_pair_later o g d (TreeN.succ n) m k w w hne

def p3euPacket (o g : Node) (d : TreeN) (w : WordB) : List (Option TreeN × TreeR QStar) → H g
  | [] => omegaHaarCompletion_zero g
  | p::ps => ad g (sc g p.2 (p3euAtom o g d w p.1)) (p3euPacket o g d w ps)

theorem p3eu_atom_packet_orthogonal (o g : Node) (d k : TreeN) (w : WordB) (a : Option TreeN)
    (ps : List (Option TreeN × TreeR QStar)) (hne : w ≠ p3euSpineWord k w) :
    ip g (p3euAtom o g d w a) (p3euPacket o g d (p3euSpineWord k w) ps) = 𝟘 := by
  induction ps with
  | nil => exact omegaHaarCompletion_pair_zero_right g _
  | cons p ps ih =>
    rw [p3euPacket, omegaHaarCompletion_pair_add_right, omegaHaarCompletion_pair_scale_right,
      p3eu_atoms_later_orthogonal o g d k w a p.1 hne, ih, mul_zero, add_zero]

theorem p3eu_packets_later_orthogonal (o g : Node) (d k : TreeN) (w : WordB)
    (cs bs : List (Option TreeN × TreeR QStar)) (hne : w ≠ p3euSpineWord k w) :
    ip g (p3euPacket o g d w cs) (p3euPacket o g d (p3euSpineWord k w) bs) = 𝟘 := by
  induction cs with
  | nil => exact omegaHaarCompletion_pair_zero_left g _
  | cons p ps ih =>
    rw [p3euPacket, omegaHaarCompletion_pair_add_left, omegaHaarCompletion_pair_scale_left,
      p3eu_atom_packet_orthogonal o g d k w p.1 bs hne, ih, mul_zero, add_zero]

def p3euLineReflection (g : Node) (u x : H g) : H g :=
  omegaHaarCompletion_difference g (sc g omegaRealTwo (sc g (ip g u x) u)) x

theorem p3eu_line_orthogonal (g : Node) (u x : H g) (h : ip g u x = 𝟘) :
    p3euLineReflection g u x = omegaHaarCompletion_neg g x := by
  unfold p3euLineReflection omegaHaarCompletion_difference
  rw [h, omegaHaarCompletion_scale_zero, omegaHaarCompletion_scale_zeroVector, omegaHaarCompletion_zero_add]

theorem p3eu_converter_passes_later_packet (o g : Node) (d k : TreeN) (w : WordB)
    (cs bs rs : List (Option TreeN × TreeR QStar)) (hne : w ≠ p3euSpineWord k w) :
    p3euLineReflection g (p3euPacket o g d w bs)
      (p3euLineReflection g (p3euPacket o g d w cs) (p3euPacket o g d (p3euSpineWord k w) rs)) =
      p3euPacket o g d (p3euSpineWord k w) rs := by
  let x := p3euPacket o g d (p3euSpineWord k w) rs
  let a := p3euPacket o g d w cs
  let b := p3euPacket o g d w bs
  have ha : ip g a x = 𝟘 := p3eu_packets_later_orthogonal o g d k w cs rs hne
  have hb : ip g b (omegaHaarCompletion_neg g x) = 𝟘 := by
    rw [omegaHaarCompletion_pair_neg_right, show ip g b x = 𝟘 from p3eu_packets_later_orthogonal o g d k w bs rs hne, neg_zero]
  change p3euLineReflection g b (p3euLineReflection g a x) = x
  rw [p3eu_line_orthogonal g a x ha, p3eu_line_orthogonal g b _ hb]
  apply omegaHaarCompletion_pair_ext g
  intro y
  rw [omegaHaarCompletion_pair_neg_right, omegaHaarCompletion_pair_neg_right, neg_neg]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3eu_spineword_nested
#print axioms LocalStar.Rootless.p3eu_front_product_reverse
#print axioms LocalStar.Rootless.p3eu_front_descendant_step
#print axioms LocalStar.Rootless.p3eu_front_pair_later
#print axioms LocalStar.Rootless.p3eu_front_transport
#print axioms LocalStar.Rootless.p3eu_atoms_later_orthogonal
#print axioms LocalStar.Rootless.p3eu_atom_packet_orthogonal
#print axioms LocalStar.Rootless.p3eu_packets_later_orthogonal
#print axioms LocalStar.Rootless.p3eu_line_orthogonal
#print axioms LocalStar.Rootless.p3eu_converter_passes_later_packet
