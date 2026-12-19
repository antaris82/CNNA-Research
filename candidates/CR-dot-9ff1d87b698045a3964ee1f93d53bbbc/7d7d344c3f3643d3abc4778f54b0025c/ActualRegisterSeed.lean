import ActualRegisterWord
import BinarySuccessorObstruction

open CSR CRing TField TOField TreeR ListOps LocalStar.PolyId
namespace LocalStar.Rootless.ActualRegisterSeed
open ActualRegisterProjection WordRegisterTail RegisterCutUpdate RegisterPrefixMask
  SectorProjectedBoundary ActualAnchorRegister ActualRegisterWord SuccessorRationalReduction

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "C" => r164EdgeCoord
local notation "F" => TreeR QStar
local notation "z" => TreeN.zero
local notation "s" => TreeN.succ
local notation "P" => omegaHaarCompletion_reminimize

def frozenBank (A : Type) : Bank A Unit where
  ids := [()]
  r := fun _ => frozen
  gain := fun _ _ => 𝟘
  pull := fun _ _ _ => 𝟘
  tri := by
    refine ⟨trivial,⟨fun _ _ => 𝟘,?_⟩⟩
    intro c w
    change 𝟘 = 𝟘*frozen w+𝟘
    rw [zero_mul,add_zero]
  step := by
    intro c k w
    change k ()*𝟘+𝟘 = 𝟘*frozen w+𝟘
    rw [mul_zero,zero_mul]
  stable := fun _ _ _ => zero_lt_one

theorem frozen_bank_read {A : Type} (r : QStar) (w : Word A) :
    (frozenBank A).read (fun _ => r) w = r*frozen w :=
  add_zero _

def rootDrop {b : TreeN} (A : TreeN → QStar) : R248Word b → QStar
  | [] => 𝟘
  | c::w => A (omegaSectorFirst (ArityEmbedding.wordOmega (c::w))) *
      omegaSectorLevelDrop (s b) (Word.depth w) 𝟙

theorem root_drop_step (b : TreeN) (A : TreeN → QStar) (c : Child (r248Arity b)) (w : R248Word b) :
    rootDrop A (c::w) = inv (r249P b)*rootDrop A w+rootDrop A [c]*frozen w := by
  cases w with
  | nil =>
    change rootDrop A [c] = inv (r249P b)*𝟘+rootDrop A [c]*𝟙
    rw [mul_zero,zero_add,mul_one]
  | cons d w =>
    change rootDrop A (c::d::w) = inv (r249P b)*rootDrop A (d::w)+rootDrop A [c]*𝟘
    rw [mul_zero,add_zero]
    have h := omegaSectorFirst_wordOmega_suffix [c] w d
    change A (omegaSectorFirst (ArityEmbedding.wordOmega (c::d::w))) *
      omegaSectorLevelDrop (s b) (s (Word.depth w)) 𝟙 =
      inv (r249P b)*(A (omegaSectorFirst (ArityEmbedding.wordOmega (d::w))) *
      omegaSectorLevelDrop (s b) (Word.depth w) 𝟙)
    change omegaSectorFirst (ArityEmbedding.wordOmega (c::d::w)) =
      omegaSectorFirst (ArityEmbedding.wordOmega (d::w)) at h
    rw [h,omegaSectorLevelDrop_succ,mul_left_comm]
    rfl

def geometricRoot (b : TreeN) (A : TreeN → QStar) : NamedProfile (Child (r248Arity b)) :=
  let γ : Child (r248Arity b) → QStar := fun _ => inv (r249P b)
  ⟨Unit ⊕ Unit,extendFront (frozenBank _) (rootDrop A) γ (fun c _ => rootDrop A [c])
    (fun c w => by rw [frozen_bank_read]; exact root_drop_step b A c w)
    (fun _ => reciprocal_width_lt_one (r249Base (OmegaNode.spine TreeZ.zeroZ) b)),
    Sum.elim (fun _ => 𝟙) (fun _ => 𝟘)⟩

theorem geometric_root_read (b : TreeN) (A : TreeN → QStar) (w : R248Word b) :
    (geometricRoot b A).read w = rootDrop A w := by
  unfold geometricRoot NamedProfile.read
  erw [extendFront_eval,read_zero,one_mul,add_zero]
  · intro c v; rw [frozen_bank_read]; exact root_drop_step b A c v
  · intro _; exact reciprocal_width_lt_one (r249Base (OmegaNode.spine TreeZ.zeroZ) b)

theorem eta_single (p : N) (b : TreeN) (c : Child (r248Arity b)) :
    r249Eta p b [c] = r249Eval p b [] c := by
  rw [r249_eta_cons]
  change omegaHaarCompletion_add p (omegaHaarCompletion_scale p (ofQ (inv (r249P b))) (omegaHaarCompletion_zero p)) _ = _
  rw [omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_zero_add]

private def seedAmplitude (b : TreeN) (c : Child (r248Arity b)) : TreeN → QStar :=
  omegaFiniteSectorAmplitudeExtend b (fun j => r249Amplitude b c j.idx)

private theorem seed_pinned (p : N) (b : TreeN) (c : Child (r248Arity b)) (v : N) :
    (omegaHaarNamedEnergyCompletion_pinned p (r249Eta p b [c])).potential v =
      ofQ (omegaShiftedHaarMode (s b) p (seedAmplitude b c) v) := by
  rw [eta_single]
  unfold r249Eval r249Block r228Block
  erw [r228_finite_pinned_at]
  unfold r228BlockPot
  rw [r228_blockLift b p [] (r249Amplitude b c) (r249_amp_balanced b c)]
  change ofQ (omegaShiftedHaarMode (s b) p (seedAmplitude b c) v) +
      -ofQ (omegaShiftedHaarMode (s b) p (seedAmplitude b c) p) = _
  rw [omegaShiftedHaarMode_root,ofQ_zero,neg_zero,add_zero]

theorem seed_binds_at_base (p : N) (b : TreeN) (c : Child (r248Arity b)) :
    Binds p (r249Base p b) (r249Eta p b [c]) (geometricRoot b (seedAmplitude b c)) := by
  intro w j
  erw [geometric_root_read,r164EdgeCoord_drop]
  let A := seedAmplitude b c
  change (omegaHaarNamedEnergyCompletion_pinned p (r249Eta p b [c])).potential (node (r249Base p b) w) +
    -(omegaHaarNamedEnergyCompletion_pinned p (r249Eta p b [c])).potential (node (r249Base p b) (j::w)) =
    ofQ (rootDrop A (j::w))
  rw [seed_pinned,seed_pinned,← ofQ_neg,← ofQ_add]
  apply congrArg ofQ
  change omegaEdgeDrop z (omegaShiftedHaarMode (s b) p A) (omegaSelectedPrimitiveEdge z p w j) = _
  exact omegaShiftedHaarMode_selected_drop (s b) p A TreeZ.zeroZ (s z) (TreeN.succ_ne_zero z) w j

theorem seed_has_profile (p : N) (b : TreeN) (c : Child (r248Arity b)) (d : OmegaHaarAnchorIndex)
    (hd : OmegaHaarAnchorLE (r249Base p b) d) : HasProfile p d (r249Eta p b [c]) := by
  apply transfer_supported hd (geometricRoot b (seedAmplitude b c)) (seed_binds_at_base p b c)
  · exact geometric_root_read b (seedAmplitude b c) []
  · exact r249_eta_fixed p b [c]

theorem raw_detail_has_profile (p : N) (b : TreeN) (c : Child (r248Arity b)) (d : OmegaHaarAnchorIndex)
    (hbase : OmegaHaarAnchorLE (r249Base p b) d)
    (hdeep : OmegaHaarAnchorLE (r249Deep p b (s b) [c]) d) :
    HasProfile p d (rawDetail p b c) := by
  have hs := seed_has_profile p b c d hbase
  exact has_profile_difference
    (has_profile_projection hbase (has_profile_projection hdeep hs))
    (has_profile_projection hdeep (has_profile_projection hbase hs))

theorem all_word_edge_rational (p : N) (b : TreeN) (c : Child (r248Arity b))
    (xs : List OmegaHaarAnchorIndex) (u : N) (k : TreeN) :
    ∃ q : QStar, C p (p3psWord p xs (rawDetail p b c)) (u,k) = ofQ q := by
  let t : OmegaHaarAnchorIndex := ⟨u,k⟩
  let a := r249Base p b
  let g := r249Deep p b (s b) [c]
  obtain ⟨d,ht,hd⟩ := common_anchor t (a::g::xs)
  have he := raw_detail_has_profile p b c d
    (hd a (Or.inl rfl)) (hd g (Or.inr (Or.inl rfl)))
  let j : Child (width t) := ⟨k,TreeN.lt_trans (TreeN.lt_succ_self k) (TreeN.lt_succ_self (s k))⟩
  exact rational_on_covered_edge ht (has_profile_word xs (fun u hu => hd u (Or.inr (Or.inr hu))) he)
    [] j

theorem all_word_fresh_read_rational (p : N) (b : TreeN) (c : Child (r248Arity b))
    (xs : List OmegaHaarAnchorIndex) :
    ∃ q : QStar, C p (p3psWord p xs (rawDetail p b c)) (SuccessorSupport.selectedEdge p b c) = ofQ q :=
  all_word_edge_rational p b c xs (omegaStep z p c.idx) (r248Arity (s b))

theorem no_matching_word_of_nonsquare (p : N) (b : TreeN) (c : Child (r248Arity b))
    (xs : List OmegaHaarAnchorIndex)
    (hs : ∀ q : QStar, (q*q)*defect (s b) ≠
      (ffExtraScale (s b) (s (s b))*ffExtraScale (s b) (s (s b)))*defect b) :
    p3psWord p xs (ffFoilAdjacentChart p b c 𝟘 𝟙) ≠
      ffFoilAdjacentTransport p b (s b) c (SuccessorSupport.liftChild b c) (ffFoilAdjacentChart p b c 𝟘 𝟙) :=
  no_matching_word_of_square_test p b c xs (all_word_fresh_read_rational p b c xs) hs

theorem no_binary_matching_word (p : N) (c : Child (r248Arity z)) (xs : List OmegaHaarAnchorIndex) :
    p3psWord p xs (ffFoilAdjacentChart p z c 𝟘 𝟙) ≠
      ffFoilAdjacentTransport p z (s z) c (SuccessorSupport.liftChild z c) (ffFoilAdjacentChart p z c 𝟘 𝟙) :=
  BinarySuccessorObstruction.no_binary_matching_word_of_rational_read p c xs
    (all_word_fresh_read_rational p z c xs)

end LocalStar.Rootless.ActualRegisterSeed
