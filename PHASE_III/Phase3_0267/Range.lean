import Phase3_0267.Writer

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.RegisterTransfer
open Energy

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "i1" => s o
local notation "i2" => s i1
local notation "i3" => s i2
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "R" => TreeR QStar
local notation "P" => omegaHaarCompletion_reminimize
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "V" => ffDRPRegisterMode
local notation "Y" => ffDRPRegisterInMode
local notation "KP" => ffDRPRegisterPacket
local notation "C" => ffDRPRegisterCut
local notation "F" => ffDRPRecordAdvance
local notation "U" => ffDRPProtectedRound
local notation "Q" => ffDRPPacket
local notation "half" => ofQ (eps (K := QStar) TreeN.one)

def inTriple (p : N) (g : FFLateralSite) (b : Bool) (a t u : R) : H p :=
    A p (A p (S p a (Q p g o b)) (S p t (Y p g b o))) (S p u (Y p g b i1))

def outTriple (p : N) (g : FFLateralSite) (b : Bool) (a t u : R) : H p :=
    A p (A p (S p a (KP p g b i2)) (S p t (V p g b i1))) (S p u (V p g b o))

theorem in_triple_dark (p : N) (g : FFLateralSite) (h : g.arity = o)
    (b : Bool) (a t u : R) :
    P p (C g b) (inTriple p g b a t u) = Z p := by
    unfold inTriple
    simp only [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
        source_dark p g h,inlet_cross,omegaHaarCompletion_scale_zeroVector,
        omegaHaarCompletion_zero_add]

theorem inlet_gram (p : N) (g : FFLateralSite) (b : Bool) :
    ffCycleGram p (Y p g b) :=
    ff_buffer_arm_gram p (ffDRPRegisterLane g b).node (ffDRPRegisterLane g b).arity (ffDRPRegisterLane g b).inlet

theorem mode_gram (p : N) (g : FFLateralSite) (b : Bool) :
    ffCycleGram p (V p g b) :=
    ff_buffer_arm_gram p (ffDRPRegisterLane g b).node (ffDRPRegisterLane g b).arity (ffDRPRegisterLane g b).out

theorem half_two : (half : R) * (𝟙+𝟙) = 𝟙 := by
    change ofQ (eps (K := QStar) TreeN.one) * (ofQ (𝟙 : QStar) + ofQ (𝟙 : QStar)) = ofQ (𝟙 : QStar)
    rw [← ofQ_add,← ofQ_mul]
    exact congrArg ofQ (of_decide_eq_true (inst := decEqK _ _) rfl)

theorem in_triple_reads (p : N) (g : FFLateralSite) (h : g.arity = o)
    (b : Bool) (a t u : R) :
    let x := inTriple p g b a t u
    half * B p (Q p g o b) x = a ∧
        B p (Y p g b o) x = t ∧ B p (Y p g b i1) x = u := by
    have hz (k : TreeN) : B p (Q p g o b) (Y p g b k) = 𝟘 := by
        rw [omegaHaarCompletion_pair_comm,inlet_source_orth p g h]
    dsimp only [inTriple]
    simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        ff_drp_packet_gram,ite_true,hz,inlet_source_orth p g h,(inlet_gram p g b).1,
        (inlet_gram p g b).2 _ _ (by decide : o ≠ i1),
        (inlet_gram p g b).2 _ _ (by decide : i1 ≠ o),mul_zero,mul_one,add_zero,zero_add]
    constructor
    · rw [mul_left_comm,half_two,mul_one]
    · exact ⟨True.intro,True.intro⟩

theorem all_triples (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (b : Bool) (a t u : R) :
    P p (C g b) (U p g f (inTriple p g b a t u)) = outTriple p g b a t u := by
    rw [protected_cut_dark p g h _ _ _ (in_triple_dark p g h b a t u)]
    obtain ⟨e₀,e₁,e₂⟩ := in_triple_reads p g h b a t u
    rw [e₀,e₁,e₂]
    rfl

theorem image_iff (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (b : Bool) (v : H p) :
    (∃ x : H p, P p (C g b) x = Z p ∧ P p (C g b) (U p g f x) = v) ↔
      ∃ a t u : R, v = outTriple p g b a t u := by
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨half * B p (Q p g o b) x,B p (Y p g b o) x,B p (Y p g b i1) x,
        protected_cut_dark p g h f b x hx⟩
    · rintro ⟨a,t,u,rfl⟩
      exact ⟨inTriple p g b a t u,in_triple_dark p g h b a t u,all_triples p g h f b a t u⟩

theorem out_triple_reads (p : N) (g : FFLateralSite) (b : Bool) (a t u : R) :
    let v := outTriple p g b a t u
    half * B p (KP p g b i2) v = a ∧
      B p (V p g b i1) v = t ∧ B p (V p g b o) v = u := by
    dsimp only [outTriple,ffDRPRegisterPacket]
    simp only [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_right,(mode_gram p g b).1,
        (mode_gram p g b).2 _ _ (by decide : i2 ≠ i3),
        (mode_gram p g b).2 _ _ (by decide : i3 ≠ i2),
        (mode_gram p g b).2 _ _ (by decide : i2 ≠ i1),
        (mode_gram p g b).2 _ _ (by decide : i3 ≠ i1),
        (mode_gram p g b).2 _ _ (by decide : i2 ≠ o),
        (mode_gram p g b).2 _ _ (by decide : i3 ≠ o),
        (mode_gram p g b).2 _ _ (by decide : i1 ≠ i2),
        (mode_gram p g b).2 _ _ (by decide : i1 ≠ i3),
        (mode_gram p g b).2 _ _ (by decide : o ≠ i2),
        (mode_gram p g b).2 _ _ (by decide : o ≠ i3),
        (mode_gram p g b).2 _ _ (by decide : i1 ≠ o),
        (mode_gram p g b).2 _ _ (by decide : o ≠ i1),
        add_zero,zero_add,mul_zero,mul_one]
    constructor
    · rw [mul_left_comm,half_two,mul_one]
    · exact ⟨True.intro,True.intro⟩

theorem out_triple_injective (p : N) (g : FFLateralSite) (b : Bool) (a t u a' t' u' : R)
    (he : outTriple p g b a t u = outTriple p g b a' t' u') :
    a = a' ∧ t = t' ∧ u = u' := by
    obtain ⟨e₀,e₁,e₂⟩ := out_triple_reads p g b a t u
    rw [he] at e₀ e₁ e₂
    obtain ⟨h₀,h₁,h₂⟩ := out_triple_reads p g b a' t' u'
    exact ⟨e₀.symm.trans h₀,e₁.symm.trans h₁,e₂.symm.trans h₂⟩

end LocalStar.Rootless.RegisterTransfer
