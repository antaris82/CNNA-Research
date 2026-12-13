import Phase3_0184.GenesisDRPProtectedBridge
import Phase3_0186.GenesisDRPPrimitiveRecurrence
import Phase3_0133.SideBaseDisjoint

open CSR CRing TreeR
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "Z" => omegaHaarCompletion_zero
local notation "U" => p3selTransport
local notation "K" => p3psNormalize

theorem ff_drp_side_transport_dark (p : N) (z : TreeZ) (c : TreeN)
    (hc : c ≠ TreeN.zero) (w : Word TreeN) (b : TreeN) (k : TreeZ)
    (hk : k ≠ TreeZ.zeroZ) (x : H p) :
    let q : OmegaHaarAnchorIndex := ⟨.side z c hc w,b⟩
    P p q (U k p (P p q x)) = Z p := by
    intro q
    rw [p3sel_transport_covariant]
    have hn : z ≠ z + -k := by
        intro he
        have ha : z + (𝟘 : TreeZ) = z + -k := (add_zero z).trans he
        have hh := congrArg (fun t : TreeZ => -t) (add_left_cancel ha)
        rw [neg_zero,neg_neg] at hh
        exact hk hh.symm
    exact p3ejHost_side_base_zero p z (z + -k) c c hc hc w w b b hn _

theorem ff_drp_side_word_tests (p : N) (z : TreeZ) (c : TreeN)
    (hc : c ≠ TreeN.zero) (w : Word TreeN) (b : TreeN)
    (word : List P3psStep) (hk : (K word).1 ≠ TreeZ.zeroZ) :
    ∃ tests : List (H p),
      TreeN.PathLE (LocalStar.countL tests) (TreeN.two * p3psElementaryCount word) ∧
        ∀ x, p3psSilent p tests x →
          let q : OmegaHaarAnchorIndex := ⟨.side z c hc w,b⟩
          P p q x = x → P p q (p3psMixedWord p word x) = Z p := by
    let q : OmegaHaarAnchorIndex := ⟨.side z c hc w,b⟩
    obtain ⟨t, ht, h⟩ := p3ps_mixed_target_silence p q word
    refine ⟨t, ht, ?_⟩
    change ∀ x, p3psSilent p t x → P p q x = x → P p q (p3psMixedWord p word x) = Z p
    intro x hx hq
    apply h x hx
    change P p q (U (K word).1 p x) = Z p
    rw [← hq]
    exact ff_drp_side_transport_dark p z c hc w b (K word).1 hk x

theorem ff_drp_register_word_tests (p : N) (g : FFLateralSite) (lane : Bool)
    (word : List P3psStep) (hk : (K word).1 ≠ TreeZ.zeroZ) :
    ∃ tests : List (H p),
      TreeN.PathLE (LocalStar.countL tests) (TreeN.two * p3psElementaryCount word) ∧
        ∀ x, p3psSilent p tests x → P p (ffDRPRegisterCut g lane) x = x →
          P p (ffDRPRegisterCut g lane) (p3psMixedWord p word x) = Z p := by
    let site := ffDRPRegisterLane g lane
    exact ff_drp_side_word_tests p site.z site.height site.side
      (site.out.idx :: site.address) site.arity word hk

theorem ff_drp_balanced_mixed_square_tests (p : N) (word : List P3psStep)
    (hk : (K word).1 = TreeZ.zeroZ) :
    ∃ tests : List (H p),
      TreeN.PathLE (LocalStar.countL tests) (ffDRPSquareBudget (K word).2) ∧
        ∀ x, p3psSilent p tests x →
          p3psMixedWord p word (p3psMixedWord p word x) = x := by
    obtain ⟨t, ht, h⟩ := ff_drp_primitive_square_tests p (K word).2
    refine ⟨t, ht, ?_⟩
    intro x hx
    simp only [p3ps_normal_eval,hk,p3ps_zero_transport]
    exact h x hx

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_drp_side_transport_dark
#print axioms LocalStar.Rootless.ff_drp_side_word_tests
#print axioms LocalStar.Rootless.ff_drp_register_word_tests
#print axioms LocalStar.Rootless.ff_drp_balanced_mixed_square_tests
