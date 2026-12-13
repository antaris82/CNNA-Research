import Phase3_0177.GenesisOutletReturnFree

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
local notation "Z" => omegaHaarCompletion_zero
local notation "L" => ffLateralLimit
local notation "X" => ffLateralOut
local notation "Y" => ffLateralIn
local notation "a₀" => (fun p => r249Base p o)
local notation "d₀" => (fun p => r249Deep p o (s (s (s TreeN.one))) [p3daBinaryChild,p3daBinaryChild])

private theorem ffBlock_succ_ne (n : TreeN) : n ≠ s n :=
  fun he => TreeN.lt_irrefl (s n) (he ▸ TreeN.lt_succ_self n)

def ffBlockExteriorSite (p : N) : FFLateralSite :=
  let k := s (omegaIncoming o p)
  let c : Child (r248Arity o) := ⟨o,TreeN.zero_lt_succ _⟩
  let d : Child (r248Arity o) := ⟨TreeN.one,TreeN.lt_succ_self _⟩
  match omegaParent o p with
  | .spine z => ⟨z,k,(show s (omegaIncoming o p) ≠ o from by intro he; cases he),[],o,c,d,(show (o : TreeN) ≠ TreeN.one from by intro he; cases he)⟩
  | .side z t ht w => ⟨z,t,ht,k::w,o,c,d,(show (o : TreeN) ≠ TreeN.one from by intro he; cases he)⟩

theorem ff_block_exterior_root (p : N) : (ffBlockExteriorSite p).node =
    omegaStep o (omegaParent o p) (s (omegaIncoming o p)) := by
  have hk : s (omegaIncoming o p) ≠ o := by intro he; cases he
  unfold ffBlockExteriorSite
  cases he : omegaParent o p with
  | spine z => simp only [FFLateralSite.node,omegaStep,dite_eq_right hk]
  | side z t ht w => rfl

private theorem ffBlock_foreign_cone (p : N) (c : Child (r248Arity (ffBlockExteriorSite p).arity)) :
    OmegaInCone o (omegaStep o (omegaParent o p) (s (omegaIncoming o p)))
      (ffBufferRead (ffBlockExteriorSite p).node (ffBlockExteriorSite p).arity c).root := by
  refine ⟨[c.idx],?_⟩
  change omegaStep o (omegaStep o (omegaParent o p) (s (omegaIncoming o p))) c.idx =
    omegaStep o (ffBlockExteriorSite p).node c.idx
  rw [ff_block_exterior_root]

theorem ff_block_exterior_disjoint (p : N) (c : Child (r248Arity (ffBlockExteriorSite p).arity)) :
    R251EdgeDisjoint (a₀ p) (ffBufferRead (ffBlockExteriorSite p).node (ffBlockExteriorSite p).arity c) ∧
    R251EdgeDisjoint (d₀ p) (ffBufferRead (ffBlockExteriorSite p).node (ffBlockExteriorSite p).arity c) := by
  constructor
  · apply cnna111_disjoint_descendant_anchors _ _ (omegaParent o p) (omegaIncoming o p) (s (omegaIncoming o p)) (ffBlock_succ_ne _)
    · exact ⟨[],omegaStep_parent o p⟩
    · exact ffBlock_foreign_cone p c
  · apply cnna111_disjoint_descendant_anchors _ _ (omegaParent o p) (omegaIncoming o p) (s (omegaIncoming o p)) (ffBlock_succ_ne _)
    · refine ⟨[p3daBinaryChild.idx,p3daBinaryChild.idx],?_⟩
      change omegaStep o (omegaStep o (omegaStep o (omegaParent o p) (omegaIncoming o p)) p3daBinaryChild.idx) p3daBinaryChild.idx =
        omegaStep o (omegaStep o p p3daBinaryChild.idx) p3daBinaryChild.idx
      rw [omegaStep_parent]
    · exact ffBlock_foreign_cone p c

private theorem ffBlock_dark_of_disjoint (p : N) (a b : OmegaHaarAnchorIndex) (x : H p)
    (hd : R251EdgeDisjoint a b) (hx : P p b x = x) : P p a x = Z p :=
  (congrArg (P p a) hx).symm.trans (omegaHaarCompletion_reminimize_disjoint_zero p a b x hd)

private theorem ffBlock_bank_dark (p : N) (j : TreeN) :
    let g := ffBlockExteriorSite p
    P p (a₀ p) (X p g j) = Z p ∧ P p (d₀ p) (X p g j) = Z p ∧
    P p (a₀ p) (Y p g j) = Z p ∧ P p (d₀ p) (Y p g j) = Z p := by
  let g := ffBlockExteriorSite p
  have hx : P p (ffBufferRead g.node g.arity g.out) (X p g j) = X p g j := ff_buffer_read_same p g.node g.arity g.out j
  have hy : P p (ffBufferRead g.node g.arity g.inlet) (Y p g j) = Y p g j := ff_buffer_read_same p g.node g.arity g.inlet j
  exact ⟨ffBlock_dark_of_disjoint p _ _ _ (ff_block_exterior_disjoint p g.out).1 hx,
    ffBlock_dark_of_disjoint p _ _ _ (ff_block_exterior_disjoint p g.out).2 hx,
    ffBlock_dark_of_disjoint p _ _ _ (ff_block_exterior_disjoint p g.inlet).1 hy,
    ffBlock_dark_of_disjoint p _ _ _ (ff_block_exterior_disjoint p g.inlet).2 hy⟩

def ffBlockSlide (p : N) (g : FFLateralSite) (x : H p) : H p :=
  L p g false (L p g false (L p g false (L p g false x)))

def ffBlockAge : TreeN → TreeN
  | .zero => .zero
  | .succ n => s (s (s (s (ffBlockAge n))))

def ffBlockInlet (p : N) (g : FFLateralSite) : H p :=
  ffOutletPacket p (Y p g (s (s (s o)))) (Y p g (s (s o))) (Y p g (s o)) (Y p g o)

def ffBlockOutput (p : N) (g : FFLateralSite) (n : TreeN) : H p :=
  ffOutletPacket p (X p g (ffBlockAge n)) (X p g (s (ffBlockAge n)))
    (X p g (s (s (ffBlockAge n)))) (X p g (s (s (s (ffBlockAge n)))))

theorem ff_block_slide_add (p : N) (g : FFLateralSite) (x y : H p) :
    ffBlockSlide p g (A p x y) = A p (ffBlockSlide p g x) (ffBlockSlide p g y) := by
  unfold ffBlockSlide
  simp only [ff_lateral_limit_add]

theorem ff_block_slide_scale (p : N) (g : FFLateralSite) (t : TreeR QStar) (x : H p) :
    ffBlockSlide p g (S p t x) = S p t (ffBlockSlide p g x) := by
  unfold ffBlockSlide
  simp only [ff_lateral_limit_scale]

theorem ff_block_slide_pair (p : N) (g : FFLateralSite) (x y : H p) :
    B p (ffBlockSlide p g x) (ffBlockSlide p g y) = B p x y := by
  unfold ffBlockSlide
  rw [ff_lateral_limit_pair,ff_lateral_limit_pair,ff_lateral_limit_pair,ff_lateral_limit_pair]

private theorem ffBlock_slide_packet (p : N) (g : FFLateralSite) (u v w z : H p) :
    ffBlockSlide p g (ffOutletPacket p u v w z) =
      ffOutletPacket p (ffBlockSlide p g u) (ffBlockSlide p g v) (ffBlockSlide p g w) (ffBlockSlide p g z) := by
  unfold ffOutletPacket
  simp only [ff_block_slide_add,ff_block_slide_scale]

private theorem ffBlock_slide_out (p : N) (g : FFLateralSite) (j : TreeN) :
    ffBlockSlide p g (X p g j) = X p g (s (s (s (s j)))) := by
  unfold ffBlockSlide
  rw [(ff_lateral_limit_arrows p g j).2.1,(ff_lateral_limit_arrows p g (s j)).2.1,
    (ff_lateral_limit_arrows p g (s (s j))).2.1,(ff_lateral_limit_arrows p g (s (s (s j)))).2.1]

theorem ff_block_slide_mouth (p : N) (g : FFLateralSite) :
    ffBlockSlide p g (ffBlockInlet p g) = ffBlockOutput p g o := by
  unfold ffBlockInlet ffBlockOutput
  rw [ffBlock_slide_packet]
  unfold ffBlockSlide
  simp only [(ff_lateral_limit_arrows p g (s (s o))).2.2.1,
    (ff_lateral_limit_arrows p g (s o)).2.2.1,(ff_lateral_limit_arrows p g o).2.2.1,
    (ff_lateral_limit_arrows p g o).1,(ff_lateral_limit_arrows p g o).2.1,
    (ff_lateral_limit_arrows p g (s o)).2.1,(ff_lateral_limit_arrows p g (s (s o))).2.1]; rfl

theorem ff_block_slide_output (p : N) (g : FFLateralSite) (n : TreeN) :
    ffBlockSlide p g (ffBlockOutput p g n) = ffBlockOutput p g (s n) := by
  unfold ffBlockOutput
  simp only [ffBlock_slide_packet,ffBlock_slide_out]; rfl

theorem ff_block_inlet_norm (p : N) (g : FFLateralSite) :
    B p (ffBlockInlet p g) (ffBlockInlet p g) = B p (ffOutsideHidden p) (ffOutsideHidden p) := by
  unfold ffBlockInlet
  rw [ff_outlet_hidden_norm]
  have hg := ff_buffer_arm_gram p g.node g.arity g.inlet
  exact ff_outlet_packet_norm p _ _ _ _ (hg.1 _) (hg.1 _) (hg.1 _) (hg.1 _)
    (hg.2 _ _ (by intro he; cases he)) (hg.2 _ _ (by intro he; cases he))
    (hg.2 _ _ (by intro he; cases he)) (hg.2 _ _ (by intro he; cases he))
    (hg.2 _ _ (by intro he; cases he)) (hg.2 _ _ (by intro he; cases he))

private theorem ffBlock_packet_dark (p : N) (a : OmegaHaarAnchorIndex) (u v w z : H p)
    (hu : P p a u = Z p) (hv : P p a v = Z p) (hw : P p a w = Z p) (hz : P p a z = Z p) :
    P p a (ffOutletPacket p u v w z) = Z p := by
  unfold ffOutletPacket
  simp only [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,hu,hv,hw,hz,
    omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_add_zero]

private theorem ffBlock_packet_pair_zero (p : N) (u v w z x : H p)
    (hu : B p u x = 𝟘) (hv : B p v x = 𝟘) (hw : B p w x = 𝟘) (hz : B p z x = 𝟘) :
    B p (ffOutletPacket p u v w z) x = 𝟘 := by
  unfold ffOutletPacket
  simp only [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,hu,hv,hw,hz,mul_zero,add_zero]

private theorem ffBlock_hidden_orth (p : N) (x : H p) (ha : P p (a₀ p) x = Z p)
    (hd : P p (d₀ p) x = Z p) : B p (ffOutsideHidden p) x = 𝟘 := by
  have he : B p (ffOutsideEta p) x = 𝟘 := by
    calc
      B p (ffOutsideEta p) x = B p (P p (a₀ p) (ffOutsideEta p)) x :=
        congrArg (fun y => B p y x) (r249_eta_fixed p o [p3daBinaryChild,p3daBinaryChild]).symm
      _ = 𝟘 := by rw [omegaHaarCompletion_reminimize_selfAdjoint,ha,omegaHaarCompletion_pair_zero_right]
  unfold ffOutsideHidden omegaHaarAngleTransverse
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_reminimize_selfAdjoint,hd,
    omegaHaarCompletion_pair_zero_right,omegaHaarCompletion_pair_scale_left,he,mul_zero,neg_zero,add_zero]

private theorem ffBlock_response_fixed (p : N) (x : H p) (ha : P p (a₀ p) x = Z p)
    (hd : P p (d₀ p) x = Z p) : ffOutsideU p x = x := by
  apply omegaHaarCompletion_pair_ext p
  intro v
  change B p v (omegaHaarCompletion_responseStep p (a₀ p) (d₀ p) x) = B p v x
  rw [omegaHaarCompletion_responseStep_pair_expand,hd,ha,omegaHaarCompletion_reminimize_zero]
  simp only [omegaHaarCompletion_pair_zero_right,mul_zero,neg_zero,zero_add]

private theorem ffBlock_exterior_slide_fixed (p : N) (x : H p) (hx : P p (a₀ p) x = x) :
    ffBlockSlide p (ffBlockExteriorSite p) x = x := by
  have he : L p (ffBlockExteriorSite p) false x = x := by
    apply ff_lateral_limit_off_bank
    intro j
    constructor
    · rw [← hx,← omegaHaarCompletion_reminimize_selfAdjoint,(ffBlock_bank_dark p j).1,omegaHaarCompletion_pair_zero_left]
    · rw [← hx,← omegaHaarCompletion_reminimize_selfAdjoint,(ffBlock_bank_dark p j).2.2.1,omegaHaarCompletion_pair_zero_left]
  unfold ffBlockSlide
  rw [he,he,he,he]

private theorem ffBlock_exterior_in_dark (p : N) :
    P p (a₀ p) (ffBlockInlet p (ffBlockExteriorSite p)) = Z p ∧
    P p (d₀ p) (ffBlockInlet p (ffBlockExteriorSite p)) = Z p := by
  unfold ffBlockInlet
  exact ⟨ffBlock_packet_dark p _ _ _ _ _ (ffBlock_bank_dark p _).2.2.1 (ffBlock_bank_dark p _).2.2.1
    (ffBlock_bank_dark p _).2.2.1 (ffBlock_bank_dark p _).2.2.1,
    ffBlock_packet_dark p _ _ _ _ _ (ffBlock_bank_dark p _).2.2.2 (ffBlock_bank_dark p _).2.2.2
    (ffBlock_bank_dark p _).2.2.2 (ffBlock_bank_dark p _).2.2.2⟩

private theorem ffBlock_exterior_out_dark (p : N) (n : TreeN) :
    P p (a₀ p) (ffBlockOutput p (ffBlockExteriorSite p) n) = Z p ∧
    P p (d₀ p) (ffBlockOutput p (ffBlockExteriorSite p) n) = Z p := by
  unfold ffBlockOutput
  exact ⟨ffBlock_packet_dark p _ _ _ _ _ (ffBlock_bank_dark p _).1 (ffBlock_bank_dark p _).1
    (ffBlock_bank_dark p _).1 (ffBlock_bank_dark p _).1,
    ffBlock_packet_dark p _ _ _ _ _ (ffBlock_bank_dark p _).2.1 (ffBlock_bank_dark p _).2.1
    (ffBlock_bank_dark p _).2.1 (ffBlock_bank_dark p _).2.1⟩

private theorem ffBlock_in_out_orth (p : N) (g : FFLateralSite) (n : TreeN) :
    B p (ffBlockInlet p g) (ffBlockOutput p g n) = 𝟘 := by
  have he (j k : TreeN) : B p (Y p g j) (X p g k) = 𝟘 :=
    ff_buffer_arms_orthogonal p g.node g.arity g.inlet g.out
      (fun hh => g.separate (congrArg Child.idx hh).symm) j k
  have hf (j : TreeN) : B p (Y p g j) (ffBlockOutput p g n) = 𝟘 := by
    unfold ffBlockOutput ffOutletPacket
    simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,he,mul_zero,add_zero]
  unfold ffBlockInlet
  exact ffBlock_packet_pair_zero p _ _ _ _ _ (hf _) (hf _) (hf _) (hf _)

def ffBlockExteriorGeometry (p : N) (k : TreeR QStar)
    (hk : k * B p (ffOutsideHidden p) (ffOutsideHidden p) = 𝟙) : FFOutletGeometry p where
  k := k
  inlet := ffBlockInlet p (ffBlockExteriorSite p)
  out := ffBlockOutput p (ffBlockExteriorSite p)
  slide := ffBlockSlide p (ffBlockExteriorSite p)
  reciprocal := hk
  inletOrth := (omegaHaarCompletion_pair_comm p _ _).trans
    (ffBlock_hidden_orth p _ (ffBlock_exterior_in_dark p).1 (ffBlock_exterior_in_dark p).2)
  inletDark := (ffBlock_exterior_in_dark p).1
  outDark := fun n => (ffBlock_exterior_out_dark p n).1
  outOrth := fun n => by
    rw [omegaHaarCompletion_pair_difference_left,
      ffBlock_hidden_orth p _ (ffBlock_exterior_out_dark p n).1 (ffBlock_exterior_out_dark p n).2,
      ffBlock_in_out_orth,neg_zero,add_zero]
  outUncoupled := fun n => ffBlock_response_fixed p _ (ffBlock_exterior_out_dark p n).1 (ffBlock_exterior_out_dark p n).2
  slideAdd := ff_block_slide_add p _
  slideScale := ff_block_slide_scale p _
  slideRegion := ffBlock_exterior_slide_fixed p
  slideMouth := ff_block_slide_mouth p _
  slideOut := ff_block_slide_output p _

theorem ff_block_exterior_isometric (p : N) (k : TreeR QStar)
    (hk : k * B p (ffOutsideHidden p) (ffOutsideHidden p) = 𝟙) (x y : H p) :
    B p (ffOutletCoupled p (ffBlockExteriorGeometry p k hk) x)
      (ffOutletCoupled p (ffBlockExteriorGeometry p k hk) y) = B p x y :=
  ff_outlet_coupled_pair p (ffBlockExteriorGeometry p k hk) (ff_block_inlet_norm p _) (ff_block_slide_pair p _) x y

theorem ff_block_hidden_reciprocal (p : N) :
    ofQ (inv ffOutletNormQ) * B p (ffOutsideHidden p) (ffOutsideHidden p) = 𝟙 := by
  have hn : ffOutletNormQ ≠ 𝟘 := of_decide_eq_false (inst := decEqK _ _) (by decide +kernel)
  rw [ff_outlet_hidden_norm,← ofQ_mul,inv_mul_cancel' hn,ofQ_one]

def ffBlockExplicitGeometry (p : N) : FFOutletGeometry p :=
  ffBlockExteriorGeometry p (ofQ (inv ffOutletNormQ)) (ff_block_hidden_reciprocal p)

theorem ff_block_explicit_pair (p : N) (x y : H p) :
    B p (ffOutletCoupled p (ffBlockExplicitGeometry p) x)
      (ffOutletCoupled p (ffBlockExplicitGeometry p) y) = B p x y :=
  ff_block_exterior_isometric p _ (ff_block_hidden_reciprocal p) x y

theorem ff_block_explicit_energy_split (p : N) (n : TreeN) :
    omegaHaarCompletion_energy p (ffOutsideEta p) =
      (ffOutsideDelay n 𝟙 * ffOutsideDelay n 𝟙) * omegaHaarCompletion_energy p (ffOutsideEta p) +
      omegaHaarCompletion_energy p (omegaHaarCompletion_residual p (a₀ p)
        (cnnaMemory_iter p (ffOutletCoupled p (ffBlockExplicitGeometry p)) n (ffOutsideEta p))) :=
  ff_outlet_eta_energy_split p (ffBlockExplicitGeometry p) (ff_block_inlet_norm p _) (ff_block_slide_pair p _) n

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_block_exterior_root
#print axioms LocalStar.Rootless.ff_block_exterior_disjoint
#print axioms LocalStar.Rootless.ff_block_slide_add
#print axioms LocalStar.Rootless.ff_block_slide_scale
#print axioms LocalStar.Rootless.ff_block_slide_pair
#print axioms LocalStar.Rootless.ff_block_slide_mouth
#print axioms LocalStar.Rootless.ff_block_slide_output
#print axioms LocalStar.Rootless.ff_block_inlet_norm
#print axioms LocalStar.Rootless.ffBlockExteriorGeometry
#print axioms LocalStar.Rootless.ff_block_exterior_isometric
#print axioms LocalStar.Rootless.ff_block_hidden_reciprocal
#print axioms LocalStar.Rootless.ffBlockExplicitGeometry
#print axioms LocalStar.Rootless.ff_block_explicit_pair
#print axioms LocalStar.Rootless.ff_block_explicit_energy_split
