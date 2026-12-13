import RESEARCH_R248_GENERAL_ARITY.R248_AncestorInput

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground PolyId

abbrev r248Arity (b : TreeN) := TreeN.succ (TreeN.succ b)

def r248Constant (b d : TreeN) : QStar :=
  (natCast (TreeN.succ b) * inv (natCast (r248Arity b))) * inv (natCast (TreeN.succ d))

def r248Scale (b d n : TreeN) : QStar :=
  (r248Constant b d * inv (natCast (r248Arity b))) * omegaNoteDecay (TreeN.succ b) n

def r248Table (b d : TreeN) (h : TreeN.PathLE b d) (n : TreeN) : OmegaFiniteSectorAmplitude d :=
  fun c => -(natCast (r248Arity b) * r248Scale b d n) +
    FinSum.sumC (r248Arity b) (fun j => FinSum.delta (omegaHaarStageChildIncl b d h j)
      (natCast (r248Arity d) * r248Scale b d n) c)

theorem r248_table_balanced (b d : TreeN) (h : TreeN.PathLE b d) (n : TreeN) :
    FinSum.sumC (r248Arity d) (r248Table b d h n) = 𝟘 := by
  unfold r248Table
  rw [FinSum.sumC_add,LocalStar.sumC_const,FinSum.sumC_swap]
  simp only [FinSum.sumC_delta,LocalStar.sumC_const,mul_neg]
  have he : (natCast (r248Arity d) : QStar) * (natCast (r248Arity b) * r248Scale b d n) =
      natCast (r248Arity b) * (natCast (r248Arity d) * r248Scale b d n) := by
    rw [← mul_assoc, mul_comm (natCast (r248Arity d) : QStar) (natCast (r248Arity b)),mul_assoc]
  rw [he,neg_add_cancel]

def r248Amplitude (b d : TreeN) (h : TreeN.PathLE b d) (n : TreeN) : TreeN → QStar :=
  omegaFiniteSectorAmplitudeExtend d (r248Table b d h n)

theorem r248_amplitude_balanced (b d : TreeN) (h : TreeN.PathLE b d) (n : TreeN) :
    FinSum.sumC (r248Arity d) (fun c => r248Amplitude b d h n c.idx) = 𝟘 := by
  have he : (fun c : Child (r248Arity d) => r248Amplitude b d h n c.idx) = r248Table b d h n :=
    omegaFiniteSectorAmplitudeTable_extend d (r248Table b d h n)
  rw [he]
  exact r248_table_balanced b d h n

def r248WordIncl (b d : TreeN) (h : TreeN.PathLE b d) : R248Word b → R248Word d :=
  ArityEmbedding.mapWord (omegaHaarStageChildIncl b d h)

theorem r248_word_injective (b d : TreeN) (h : TreeN.PathLE b d) (u v : R248Word b)
    (he : r248WordIncl b d h u = r248WordIncl b d h v) : u = v := by
  exact ArityEmbedding.mapWord_injective (f := omegaHaarStageChildIncl b d h)
    (fun c e hc => by
      have he' := congrArg Child.idx hc
      exact Child.ext he') he

theorem r248_word_depth (b d : TreeN) (h : TreeN.PathLE b d) (w : R248Word b) :
    Word.depth (r248WordIncl b d h w) = Word.depth w := ArityEmbedding.depth_mapWord _ _

def r248LayerWords (b d : TreeN) (h : TreeN.PathLE b d) (n : TreeN) : List (R248Word d) :=
  mapL (r248WordIncl b d h) (omegaSectorWords (r248Arity b) n)

theorem r248_layer_nodup (b d : TreeN) (h : TreeN.PathLE b d) (n : TreeN) : NodupL (r248LayerWords b d h n) :=
  sectorNodupMap _ _ (r248_word_injective b d h) (omegaSectorWords_nodup _ _)

def r248Layer (b d : TreeN) (h : TreeN.PathLE b d) (n : TreeN) : FinPot (r248Arity d) :=
  omegaHaarBlockPotSum (natCast_pos (TreeN.zero_lt_succ _))
    (fun _ => r248Amplitude b d h n) (r248LayerWords b d h n)

def r248ConstPot (b d : TreeN) : FinPot (r248Arity d) :=
  omegaCylinderCodePot (natCast_pos (TreeN.zero_lt_succ _))
    (omegaHaarConstantCode (r248Arity d) (r248Constant b d))

def r248Trunc (b d : TreeN) (h : TreeN.PathLE b d) : TreeN → FinPot (r248Arity d)
  | [] => r248ConstPot b d
  | _ :: n => (r248Trunc b d h n).add (r248Layer b d h n)

theorem r248_layer_values (b d : TreeN) (h : TreeN.PathLE b d) (n : TreeN) (w : R248Word d) :
    (r248Layer b d h n).fn w = sumL (r248LayerWords b d h n)
      (fun u => omegaHaarBlockValue u (r248Amplitude b d h n) w) :=
  omegaHaarBlockPotSum_values (natCast_pos (TreeN.zero_lt_succ _)) _ _
    (fun _ _ => r248_amplitude_balanced b d h n) w

theorem r248_layer_balanced (b d : TreeN) (h : TreeN.PathLE b d) (n : TreeN) : OmegaHaarFiniteBalanced (r248Layer b d h n) := by
  let hq : (𝟘 : QStar) < natCast (r248Arity d) := natCast_pos (TreeN.zero_lt_succ _)
  let A := fun _ : R248Word d => r248Amplitude b d h n
  have hb (L : List (R248Word d)) : OmegaHaarFiniteBalanced (omegaHaarBlockPotSum hq A L) := by
    induction L with
    | nil => exact omegaHaarFiniteBalanced_zero _
    | cons u L ih =>
      change OmegaHaarFiniteBalanced ((omegaCylinderCodePot hq (omegaHaarBlockCode u (A u))).add
        (omegaHaarBlockPotSum hq A L))
      exact omegaHaarFiniteBalanced_add _ _ (omegaHaarWordPot_balanced _) ih
  exact hb _

theorem r248_trunc_balanced (b d : TreeN) (h : TreeN.PathLE b d) (n : TreeN) :
    OmegaHaarFiniteBalanced (r248Trunc b d h n) := by
  induction n with
  | nil => exact omegaHaarWordPot_balanced _
  | cons u n ih =>
    cases u
    exact omegaHaarFiniteBalanced_add _ _ ih (r248_layer_balanced b d h n)

def R248FormTail (b d : TreeN) (h : TreeN.PathLE b d) : Prop :=
  ∀ i j : TreeN, TreeN.PathLE i j →
    (omegaHaarStageForm d).sq ((r248Trunc b d h j).sub (r248Trunc b d h i)) ≤ eps (K := QStar) i

theorem r248_cauchy (b d : TreeN) (h : TreeN.PathLE b d) (ht : R248FormTail b d h)
    (k i j : TreeN) (hi : TreeN.PathLE (k+k) i) (hj : TreeN.PathLE (k+k) j) :
    (omegaHaarStageForm d).sq ((r248Trunc b d h i).sub (r248Trunc b d h j)) ≤ eps (K := QStar) k * eps k := by
  rw [← eps_add (K := QStar) k k]
  cases TreeN.le_or_lt i j with
  | inl hij =>
    rw [(omegaHaarStageForm d).sq_sub_comm]
    exact TOField.le_trans (ht i j hij) (eps_le_eps hi)
  | inr hji => exact TOField.le_trans (ht j i (TreeN.le_of_lt hji)) (eps_le_eps hj)

def r248MC (b d : TreeN) (h : TreeN.PathLE b d) (ht : R248FormTail b d h) : MC (omegaHaarStageForm d) where
  seq := r248Trunc b d h
  mod := fun k => k+k
  cauchy := r248_cauchy b d h ht

def r248Stage (root : OmegaNode TreeN.zero) (b d : TreeN) (h : TreeN.PathLE b d) (ht : R248FormTail b d h) : OmegaHaarBalancedStage d :=
  (omegaHaarNamedStage_ofBalancedMC ⟨root,d⟩ (r248MC b d h ht) (r248_trunc_balanced b d h)).stage

end LocalStar.Rootless
