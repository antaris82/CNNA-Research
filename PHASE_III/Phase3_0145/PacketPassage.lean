import Phase3_0145.ConverterWord
import Phase3_0119.SelectionTransport

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

local notation "Node" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "W" => R248Word TreeN.zero
local notation "lch" => p3daBinaryChild
local notation "rch" => cnnaBinaryOne
local notation "P" => omegaHaarCompletion_reminimize
local notation "ip" => omegaHaarCompletion_pair
local notation "ad" => omegaHaarCompletion_add
local notation "sc" => omegaHaarCompletion_scale
local notation "zV" => omegaHaarCompletion_zero
local notation "subV" => omegaHaarCompletion_difference
local notation "d2" => TreeN.succ TreeN.one
local notation "cut" => (fun o d w => r249Deep o TreeN.zero d w)
local notation "F" => (fun o g d n w x => p3frontGlobal o g d x n w)
local notation "y" => p3daBinaryMode

private theorem p3pp_le_cases (n m : TreeN) : TreeN.PathLE n m ∨ TreeN.PathLE m n := by
  induction n generalizing m with
  | nil => exact Or.inl (TreeN.zero_le _)
  | cons c n ih =>
    cases m with
    | nil => exact Or.inr (TreeN.zero_le _)
    | cons d m =>
      rcases ih m with h | h
      · exact Or.inl (.succ_le c d h)
      · exact Or.inr (.succ_le d c h)

def p3ppSpine : TreeN → W → W
  | [], w => w
  | _::k, w => p3ppSpine k (lch::w)

theorem p3pp_spine_le (o : Node) (d k : TreeN) (w : W) :
    OmegaHaarAnchorLE (cut o d (p3ppSpine k w)) (cut o d w) := by
  induction k generalizing w with
  | nil => exact ⟨TreeN.le_refl _, .origin⟩
  | cons _ k ih =>
    exact omegaHaarAnchorLE_trans _ _ _ (ih (lch::w)) (p3pf_child_le o d w lch)

theorem p3pp_left_fixed (o g : Node) (d n : TreeN) (w : W) (x : H g)
    (hx : P g (cut o d (lch::w)) x = x) :
    F o g d (TreeN.succ n) w x = F o g d n (lch::w) x := by
  change ad g (F o g d n (lch::w) x) (F o g d n (rch::w) x) = _
  have hz := p3pf_sibling_zero o g d n TreeN.zero w rch lch (Ne.symm p3pf_children_ne) x
  change F o g d n (rch::w) (P g (cut o d (lch::w)) x) = zV g at hz
  rw [hx] at hz
  rw [hz,omegaHaarCompletion_add_zero]

theorem p3pp_front_later (o g : Node) (d n m k : TreeN) (w : W) (x : H g) :
    ∃ t : TreeN, TreeN.PathLE m t ∧
      F o g d n w (F o g d m (p3ppSpine k w) x) = F o g d t (p3ppSpine k w) x := by
  induction k generalizing n w with
  | nil =>
    rcases p3pp_le_cases n m with h | h
    · exact ⟨m,TreeN.le_refl _,p3pf_nested o g d n m w x h⟩
    · exact ⟨n,h,p3pf_nested_reverse o g d m n w x h⟩
  | cons _ k ih =>
    cases n with
    | nil =>
      exact ⟨m,TreeN.le_refl _,p3pf_supported o g d m _ _ (p3pp_spine_le o d _ w) x⟩
    | cons _ n =>
      have hh := p3pf_supported o g d m (p3ppSpine k (lch::w)) _
        (p3pp_spine_le o d k (lch::w)) x
      change ∃ t : TreeN, TreeN.PathLE m t ∧
        F o g d (TreeN.succ n) w (F o g d m (p3ppSpine k (lch::w)) x) =
          F o g d t (p3ppSpine k (lch::w)) x
      rw [p3pp_left_fixed o g d n w _ hh]
      exact ih n (lch::w)

theorem p3pp_front_same (o : Node) (d n : TreeN) (w : W) (x : H o) :
    F o o d n w x = p3frontSum o d x n w := by
  induction n generalizing w with
  | nil => rfl
  | cons _ n ih => simp only [p3frontGlobal,p3frontSum,ih]

theorem p3pp_shadow_orth (o : Node) (d n : TreeN) (w v : W) (h : w ≠ v) :
    ip o (y o w) (F o o d (TreeN.succ n) v (y o v)) = 𝟘 := by
  let x := F o o d (TreeN.succ n) v (y o v)
  let a := r249Base o TreeN.zero
  have hf : y o w = P o a (y o w) := (p3da_binary_mode_fixed o w).symm
  have he := p3front_node_shadow o d (TreeN.zero_le d) n v
  change ip o (y o w) x = 𝟘
  calc
    _ = ip o (P o a (y o w)) x := congrArg (fun z => ip o z x) hf
    _ = ip o (y o w) (P o a x) := omegaHaarCompletion_reminimize_selfAdjoint o _ _ _
    _ = _ := by
      change ip o (y o w) (P o a (F o o d (TreeN.succ n) v (y o v))) = _
      rw [p3pp_front_same,he,omegaHaarCompletion_pair_scale_right,p3da_binary_mode_orth o w v h,mul_zero]


theorem p3pp_seed_fixed (o : Node) (d : TreeN) (w : W) :
    P o (cut o d w) (y o w) = y o w := by
  exact r249_block_below_fixed o TreeN.zero d (TreeN.zero_le d) w [] _
    (r249_amp_balanced _ _)

theorem p3pp_all_shadow_orth (o : Node) (d n : TreeN) (w v : W) (h : w ≠ v) :
    ip o (y o w) (F o o d n v (y o v)) = 𝟘 := by
  cases n with
  | nil =>
    change ip o (y o w) (P o (cut o d v) (y o v)) = _
    rw [p3pp_seed_fixed,p3da_binary_mode_orth o w v h]
  | cons _ n => exact p3pp_shadow_orth o d n w v h

theorem p3pp_front_pair (o : Node) (d n m k : TreeN) (w : W)
    (h : w ≠ p3ppSpine k w) :
    ip o (F o o d n w (y o w)) (F o o d m (p3ppSpine k w) (y o (p3ppSpine k w))) = 𝟘 := by
  obtain ⟨t,_,ht⟩ := p3pp_front_later o o d n m k w (y o (p3ppSpine k w))
  rw [p3pf_symm,ht]
  exact p3pp_all_shadow_orth o d t w _ h

inductive P3ppPacket (o : Node) (d : TreeN) (w : W) : H o → Prop
  | front (n : TreeN) : P3ppPacket o d w (F o o d n w (y o w))
  | add {x v} : P3ppPacket o d w x → P3ppPacket o d w v → P3ppPacket o d w (ad o x v)
  | scale {x} (s : TreeR QStar) : P3ppPacket o d w x → P3ppPacket o d w (sc o s x)

theorem p3pp_seed_packet (o : Node) (d : TreeN) (w : W) : P3ppPacket o d w (y o w) := by
  have h := P3ppPacket.front (o := o) (d := d) (w := w) TreeN.zero
  change P3ppPacket o d w (P o (cut o d w) (y o w)) at h
  rw [p3pp_seed_fixed] at h
  exact h

theorem p3pp_packet_diff (o : Node) (d : TreeN) (w : W) (x v : H o)
    (hx : P3ppPacket o d w x) (hv : P3ppPacket o d w v) :
    P3ppPacket o d w (subV o x v) := by
  have hh : omegaHaarCompletion_neg o v = sc o (-𝟙) v := by
    apply omegaHaarCompletion_pair_ext o
    intro z
    rw [omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_scale_right,neg_mul,one_mul]
  unfold omegaHaarCompletion_difference
  rw [hh]
  exact .add hx (.scale _ hv)

theorem p3pp_packet_front (o : Node) (d n : TreeN) (w : W) (x : H o)
    (hx : P3ppPacket o d w x) : P3ppPacket o d w (F o o d n w x) := by
  induction hx with
  | front m =>
    obtain ⟨t,_,ht⟩ := p3pp_front_later o o d n m TreeN.zero w (y o w)
    change F o o d n w (F o o d m w (y o w)) = F o o d t w (y o w) at ht
    rw [ht]
    exact .front t
  | add _ _ h1 h2 =>
    rw [p3pf_add]
    exact .add h1 h2
  | scale s _ h1 =>
    rw [p3pf_scale]
    exact .scale s h1

theorem p3pp_packet_word (o : Node) (d n : TreeN) (w : W) (x : H o)
    (hx : P3ppPacket o d w x) :
    P3ppPacket o d w (p3pfWord o o d (TreeN.succ n) w x) := by
  rw [p3pf_word_step]
  exact p3pp_packet_diff o d w _ _ hx (.scale _ (p3pp_packet_front o d (TreeN.succ n) w x hx))

theorem p3pp_packet_pair (o : Node) (d k : TreeN) (w : W) (x v : H o)
    (h : w ≠ p3ppSpine k w) (hx : P3ppPacket o d w x)
    (hv : P3ppPacket o d (p3ppSpine k w) v) : ip o x v = 𝟘 := by
  induction hx with
  | front n =>
    induction hv with
    | front m => exact p3pp_front_pair o d n m k w h
    | add _ _ h1 h2 => rw [omegaHaarCompletion_pair_add_right,h1,h2,zero_add]
    | scale s _ h1 => rw [omegaHaarCompletion_pair_scale_right,h1,mul_zero]
  | add _ _ h1 h2 => rw [omegaHaarCompletion_pair_add_left,h1,h2,zero_add]
  | scale s _ h1 => rw [omegaHaarCompletion_pair_scale_left,h1,mul_zero]

theorem p3pp_axis_A (o : Node) (w : W) :
    P3ppPacket o d2 w (p3cvA o w (y o w)) := by
  unfold p3cvA
  apply p3pp_packet_word
  apply p3pp_packet_word
  apply p3pp_packet_word
  exact p3pp_seed_packet o _ w

theorem p3pp_axis_B (o : Node) (w : W) :
    P3ppPacket o d2 w (p3cvB o w (y o w)) := by
  unfold p3cvB
  apply p3pp_packet_word
  apply p3pp_packet_word
  apply p3pp_packet_word
  exact p3pp_seed_packet o _ w

theorem p3pp_emission_packet (o : Node) (w : W) :
    P3ppPacket o d2 w (p3cvT o w (y o w)) := by
  rw [p3cv_word_identified]
  unfold p3cvLine
  apply p3pp_packet_diff
  · exact .scale _ (p3pp_axis_B o w)
  · apply p3pp_packet_diff
    · exact .scale _ (p3pp_axis_A o w)
    · exact p3pp_seed_packet o _ w

theorem p3pp_actual_converter_passes (o : Node) (w : W) (k : TreeN)
    (hn : w ≠ p3ppSpine k w) :
    p3cvT o w (p3cvT o (p3ppSpine k w) (y o (p3ppSpine k w))) =
      p3cvT o (p3ppSpine k w) (y o (p3ppSpine k w)) := by
  apply p3cv_word_passes
  · exact p3pp_packet_pair o _ k w _ _ hn (p3pp_axis_A o w) (p3pp_emission_packet o _)
  · exact p3pp_packet_pair o _ k w _ _ hn (p3pp_axis_B o w) (p3pp_emission_packet o _)

theorem p3pp_actual_emitted_orthogonal (o : Node) (w : W) (k : TreeN)
    (hn : w ≠ p3ppSpine k w) :
    ip o (p3cvT o w (y o w)) (p3cvT o (p3ppSpine k w) (y o (p3ppSpine k w))) = 𝟘 :=
  p3pp_packet_pair o _ k w _ _ hn (p3pp_emission_packet o w) (p3pp_emission_packet o _)

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3pp_spine_le
#print axioms LocalStar.Rootless.p3pp_left_fixed
#print axioms LocalStar.Rootless.p3pp_front_later
#print axioms LocalStar.Rootless.p3pp_front_same
#print axioms LocalStar.Rootless.p3pp_shadow_orth
#print axioms LocalStar.Rootless.p3pp_seed_fixed
#print axioms LocalStar.Rootless.p3pp_all_shadow_orth
#print axioms LocalStar.Rootless.p3pp_front_pair
#print axioms LocalStar.Rootless.p3pp_seed_packet
#print axioms LocalStar.Rootless.p3pp_packet_diff
#print axioms LocalStar.Rootless.p3pp_packet_front
#print axioms LocalStar.Rootless.p3pp_packet_word
#print axioms LocalStar.Rootless.p3pp_packet_pair
#print axioms LocalStar.Rootless.p3pp_axis_A
#print axioms LocalStar.Rootless.p3pp_axis_B
#print axioms LocalStar.Rootless.p3pp_emission_packet
#print axioms LocalStar.Rootless.p3pp_actual_converter_passes
#print axioms LocalStar.Rootless.p3pp_actual_emitted_orthogonal
