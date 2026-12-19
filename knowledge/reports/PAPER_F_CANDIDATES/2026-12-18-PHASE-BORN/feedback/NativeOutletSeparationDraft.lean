import NativeFiniteEchoDraft
import Phase3_0212.CL104Outlet

open CSR CRing TField TOField TreeR LocalStar.Rootless CNNA.FiniteEcho
namespace CNNA.OutletSeparation

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "I" => OmegaHaarAnchorIndex
local notation "F" => TreeR QStar
variable (p : OmegaNode o)
local notation "V" => OmegaHaarNamedEnergyCompletion p
local notation "B" => omegaHaarCompletion_pair p
local notation "D" => omegaHaarCompletion_difference p
local notation "S" => omegaHaarCompletion_scale p
local notation "Sp" => CL21Span p
local notation "W" => p3psWord p

def available (cuts : List I) (x y : V) : Prop :=
    ∃ w : List I, (∀ a ∈ w, a ∈ cuts) ∧ W w x = y

theorem finite_test (T : V → V) (iso : ∀ f x, B (T f) (T x) = B f x)
    (L : List V) (x f : V) (h : B f x ≠ 𝟘)
    (hz : ∀ j : TreeN, B f (UnaryPath.iterate T (s j) x) = 𝟘) :
    ¬window p T (Sp L) (s (Word.depth L)) x := by
    intro hs
    have hu : (𝟙 : F) ≠ 𝟘 := fun he => TreeR.lt_irrefl _ (he ▸ (TreeR.zero_lt_one (K := QStar)))
    apply h
    apply rank_step p T iso _ L rfl f x 𝟙 hu
    · have hscale (n : TreeN) (y : V) (hy : window p T (Sp L) n y) :
          window p T (fun z => Sp L (S 𝟙 z)) n y := by
          induction n generalizing y with
          | nil => exact True.intro
          | cons a n ih =>
              exact ⟨by change Sp L (S 𝟙 y); rw [omegaHaarCompletion_scale_one]; exact hy.1,
                  ih _ hy.2⟩
      exact hscale _ _ hs
    · have htail (n j : TreeN) :
          window p T (fun z => B f z = 𝟘) n (UnaryPath.iterate T (s j) x) := by
          induction n generalizing j with
          | nil => exact True.intro
          | cons a n ih => exact ⟨hz j,ih (s j)⟩
      exact htail _ o

theorem adaptive_test (T : V → V) (iso : ∀ f x, B (T f) (T x) = B f x)
    (cuts : List I) (x f : V) (h : B f x ≠ 𝟘)
    (hz : ∀ j : TreeN, B f (UnaryPath.iterate T (s j) x) = 𝟘) :
    ¬window p T (available p cuts x) (s (capacity cuts)) x := by
    obtain ⟨L,he,hx,hi⟩ := orbit_span p cuts x
    rw [← he]
    intro hs
    apply finite_test p T iso L x f h hz
    have lift (n : TreeN) (y : V) (hy : window p T (available p cuts x) n y) :
        window p T (Sp L) n y := by
        induction n generalizing y with
        | nil => exact True.intro
        | cons a n ih =>
            obtain ⟨w,hw,eq⟩ := hy.1
            exact ⟨eq ▸ hi w hw x hx, ih _ hy.2⟩
    exact lift _ _ hs

section Outlet

variable (g : FFLateralSite) (k : Child (r248Arity g.arity))
    (ho : k.idx ≠ g.out.idx) (hi : k.idx ≠ g.inlet.idx)
local notation "U" => cl104U p g k
local notation "T" => ewBridgeOutletStep p g k
local notation "Y" => cl104Orbit p g k
local notation "a" => cl104A

def separator (b : TreeN) := D U (S (a b) (T b U))

include ho hi in
theorem initial (b : TreeN) :
    B (separator p g k b) U = cl104Beta b * cl104Beta b := by
    have hx : B U (T b U) = a b := by
        have h := cl104_autocorr_fwd p g k ho hi b (s o)
        rw [cl104_pow_succ,cl104_pow_zero,mul_one] at h
        exact h
    rw [separator,omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_scale_left,
        omegaHaarCompletion_pair_comm p (T b U),hx,cl104_gUU]
    have h := cl104_beta_sq b
    rw [← h,add_assoc,add_neg_cancel,add_zero]

include ho hi in
theorem silent (b j : TreeN) :
    B (separator p g k b) (Y b (s j) U) = 𝟘 := by
    have ht : B (T b U) (Y b (s j) U) = B U (Y b j U) :=
        cl104_step_pair p g k ho b U (Y b j U)
    rw [separator,omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_scale_left,
        ht,cl104_autocorr_fwd p g k ho hi,cl104_autocorr_fwd p g k ho hi,
        cl104_pow_succ,add_neg_cancel]

include ho hi in
theorem no_adaptive_outlet (b : TreeN) (cuts : List I) :
    ¬window p (T b) (available p cuts U) (s (capacity cuts)) U := by
    apply adaptive_test p _ (cl104_step_pair p g k ho b) cuts U (separator p g k b) _ (silent p g k ho hi b)
    rw [initial p g k ho hi]
    exact TreeR.mul_ne_zero' (cl104_beta_ne_zero b) (cl104_beta_ne_zero b)

include ho hi in
theorem no_finite_bank_span (b : TreeN) (L : List V) :
    ¬window p (T b) (Sp L) (s (Word.depth L)) U := by
    apply finite_test p _ (cl104_step_pair p g k ho b) L U (separator p g k b) _ (silent p g k ho hi b)
    rw [initial p g k ho hi]
    exact TreeR.mul_ne_zero' (cl104_beta_ne_zero b) (cl104_beta_ne_zero b)

end Outlet

section Decoding

variable (q : OmegaNode o)
local notation "H" => OmegaHaarNamedEnergyCompletion q

structure FixedRead (read : H → V) : Prop where
    zero : read (omegaHaarCompletion_zero q) = omegaHaarCompletion_zero p
    add : ∀ x y, read (omegaHaarCompletion_add q x y) = omegaHaarCompletion_add p (read x) (read y)
    neg : ∀ x, read (omegaHaarCompletion_neg q x) = omegaHaarCompletion_neg p (read x)
    scale : ∀ t x, read (omegaHaarCompletion_scale q t x) = S t (read x)

theorem read_span (read : H → V) (hr : FixedRead p q read)
    (L : List H) {x : H} (hx : CL21Span q L x) :
    Sp (L.map read) (read x) := by
    induction hx with
    | zero => rw [hr.zero]; exact .zero
    | generator hm => exact .generator (List.mem_map_of_mem hm)
    | add _ _ h₁ h₂ => rw [hr.add]; exact .add h₁ h₂
    | neg _ ih => rw [hr.neg]; exact .neg ih
    | scale _ _ ih => rw [hr.scale]; exact .scale _ ih

def decodes (read : H → V) (cuts : List I) (x : H) (z : V) : Prop :=
    ∃ y : H, available q cuts x y ∧ read y = z

theorem no_decoded_history (g : FFLateralSite) (k : Child (r248Arity g.arity))
    (ho : k.idx ≠ g.out.idx) (hi : k.idx ≠ g.inlet.idx) (b : TreeN)
    (read : H → V) (hr : FixedRead p q read) (cuts : List I) (x : H) :
    ¬window p (ewBridgeOutletStep p g k b) (decodes p q read cuts x)
        (s (capacity cuts)) (cl104U p g k) := by
    obtain ⟨L,he,hx,inv⟩ := orbit_span q cuts x
    have size (M : List H) : Word.depth (M.map read) = Word.depth M := by
        induction M with
        | nil => rfl
        | cons a m ih => exact congrArg TreeN.succ ih
    have push (n : TreeN) (z : V)
        (hz : window p (ewBridgeOutletStep p g k b) (decodes p q read cuts x) n z) :
        window p (ewBridgeOutletStep p g k b) (Sp (L.map read)) n z := by
        induction n generalizing z with
        | nil => exact True.intro
        | cons a n ih =>
            obtain ⟨y,⟨w,hw,eq⟩,hy⟩ := hz.1
            have hh : CL21Span q L y := eq ▸ inv w hw x hx
            exact ⟨hy ▸ read_span p q read hr L hh, ih _ hz.2⟩
    intro hs
    apply no_finite_bank_span p g k ho hi b (L.map read)
    rw [size,he]
    exact push _ _ hs

end Decoding
end CNNA.OutletSeparation
