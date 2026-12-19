import NativeO6AgeReadDraft
import Phase3_0212.CL104Outlet

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
namespace CNNA.PaperFO6Time

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "X" => ffLateralOut
local notation "Y" => ffLateralIn
local notation "L" => ffLateralLimit
local notation "P" => omegaHaarCompletion_reminimize
local notation "E" => omegaHaarCompletion_energy
local notation "Z" => omegaHaarCompletion_zero
local notation "J" => ffO6AgePair
local notation "W" => ffO6WeightedWindow
local notation "R" => cl104Tail
local notation "D" => FFO6AgeSupport
local notation "K" => ffComplexCut

theorem shift_support (p : N) (g : FFLateralSite) (m l : TreeN) (hl : TreeN.PathLT m l)
    (x : V p) (h : D p g m x) : D p g l (L p g false x) := by
    induction h with
    | inlet j =>
        cases j with
        | nil =>
            rw [show ([] : TreeN) = o from rfl,(ff_lateral_limit_arrows p g o).1]
            exact .outlet o (TreeN.lt_of_le_of_lt (TreeN.zero_le m) hl)
        | cons h j =>
            cases h
            rw [show (UnitChild.only :: j : TreeN) = s j from rfl,(ff_lateral_limit_arrows p g j).2.2.1]
            exact .inlet j
    | outlet j hj =>
        rw [(ff_lateral_limit_arrows p g j).2.1]
        exact .outlet (s j) (TreeN.lt_of_le_of_lt (TreeN.succ_le_of_lt hj) hl)
    | add _ _ ihu ihv =>
        rw [ff_lateral_limit_add]
        exact .add ihu ihv
    | scale t _ ih =>
        rw [ff_lateral_limit_scale]
        exact .scale t ih

theorem age_symmetric (p : N) (g : FFLateralSite) (r : F) (m : TreeN) (x y : V p) :
    J p g r m x y = J p g r m y x := by
    have hh (n : TreeN) (w : TreeN → F) (u v : V p) :
        B p u (ffO6SymmetricEnergy p g w n v) =
            B p (W p g w false n u) (W p g w false n v) +
            B p (W p g w true n u) (W p g w true n v) := by
        have ha := ff_o6_weighted_window_adjoint p g w n
        rw [ffO6SymmetricEnergy,omegaHaarCompletion_pair_add_right,
            ← ha u (W p g w false n v),omegaHaarCompletion_pair_comm p u (W p g w false n _),
            ha (W p g w true n v) u,omegaHaarCompletion_pair_comm p (W p g w true n v)]
    have sym (n : TreeN) (w : TreeN → F) :
        B p x (ffO6SymmetricEnergy p g w n y) = B p y (ffO6SymmetricEnergy p g w n x) := by
        rw [hh,hh,omegaHaarCompletion_pair_comm p (W p g w false n x),
            omegaHaarCompletion_pair_comm p (W p g w true n x)]
    unfold ffO6AgePair
    dsimp only
    rw [sym,sym]

def excess (p : N) (g : FFLateralSite) (r : F) (m : TreeN) (z : V p) : F :=
    J p g r m z z + -(r * E p z)

theorem insert_zero_age (p : N) (g : FFLateralSite) (r : F) (hr : 𝟘 ≤ r)
    (m : TreeN) (hm : TreeN.PathLT o m) (t : F) (z : V p) :
    excess p g r m (A p (S p t (X p g o)) z) = excess p g r m z := by
    let w := A p (S p t (X p g o)) z
    have hh (u : V p) :
        J p g r m u w + -(r*B p u w) = J p g r m u z + -(r*B p u z) := by
        unfold w
        rw [ff_o6_age_add,ff_o6_age_scale,ff_o6_age_pair_out p g r hr m o hm (TreeN.zero_le m),
            ff_o6_vac_arm_zero,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
            left_distrib r,neg_add,add_add_add_comm,← mul_assoc, mul_comm t r,mul_assoc,
            add_neg_cancel,zero_add]
    change J p g r m w w + -(r*E p w) = _
    rw [← omegaHaarCompletion_pair_self,hh,age_symmetric p g r m w z,
        omegaHaarCompletion_pair_comm p w z,hh,omegaHaarCompletion_pair_self]
    rfl

theorem push_age (p : N) (g : FFLateralSite) (r : F) (hr : 𝟘 ≤ r)
    (m : TreeN) (hm : TreeN.PathLT o m) (z : V p) (hz : D p g m z)
    (hc : P p (K g) z = z) :
    excess p g r m (L p g false z) =
        excess p g r m z + (r+r)*E p (L p g false z) := by
    unfold excess
    rw [ff_o6_age_step p g r hr m hm z hz,hc,ff_lateral_limit_outgoing p g z hc,
        ff_lateral_limit_energy,left_distrib,right_distrib,add_assoc,add_comm (r*E p z+r*E p z),← add_assoc]

section Tail
variable (p : N) (g : FFLateralSite) (k : Child (r248Arity g.arity))
    (hko : k.idx ≠ g.out.idx) (hki : k.idx ≠ g.inlet.idx)

def entry (b n : TreeN) : V p :=
    A p (S p (cl104Beta b * cl104Pow (cl104A b) n) (X p g o)) (R p g k b n)

include hko hki in
theorem tail_advance (b n : TreeN) :
    R p g k b (s n) = L p g false (entry p g k b n) := by
    rw [entry,ff_lateral_limit_add,ff_lateral_limit_scale,(ff_lateral_limit_arrows p g o).2.1,
        ← cl104_out_step p g k b _ (cl104_tail_out p g k hko hki b n)]
    rfl

include hko hki in
theorem tail_captured (b n : TreeN) :
    P p (K g) (R p g k b n) = R p g k b n := by
    induction n with
    | nil => exact omegaHaarCompletion_reminimize_zero p _
    | cons h n ih =>
        cases h
        rw [show (UnitChild.only :: n : TreeN) = s n from rfl,tail_advance p g k hko hki]
        apply ff_lateral_limit_outgoing
        have hx : P p (K g) (X p g o) = X p g o := ff_buffer_read_same p g.node g.arity g.out o
        rw [entry,omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,hx,ih]

include hko hki in
theorem tail_support (b n m : TreeN) (hn : TreeN.PathLT n m) : D p g m (R p g k b n) := by
    induction n generalizing m with
    | nil =>
        change D p g m (Z p)
        rw [← omegaHaarCompletion_scale_zero p (Y p g o)]
        exact .scale 𝟘 (.inlet o)
    | cons h n ih =>
        cases h
        change TreeN.PathLT (s n) m at hn
        change D p g m (R p g k b (s n))
        rw [tail_advance p g k hko hki]
        apply shift_support p g (s n) m hn
        exact .add (.scale _ (.outlet o (TreeN.zero_lt_succ _))) (ih _ (TreeN.lt_succ_self n))

include hko hki in
theorem outlet_age_step (b n m : TreeN) (hn : TreeN.PathLT n m) (r : F) (hr : 𝟘 ≤ r) :
    excess p g r m (R p g k b (s n)) =
        excess p g r m (R p g k b n) + (r+r)*E p (R p g k b (s n)) := by
    have hm := TreeN.lt_of_le_of_lt (TreeN.zero_le n) hn
    have he : D p g m (entry p g k b n) :=
        .add (.scale _ (.outlet o hm)) (tail_support p g k hko hki b n m hn)
    have hc : P p (K g) (entry p g k b n) = entry p g k b n := by
        have hx : P p (K g) (X p g o) = X p g o := ff_buffer_read_same p g.node g.arity g.out o
        rw [entry,omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,hx,
            tail_captured p g k hko hki]
    rw [tail_advance p g k hko hki,push_age p g r hr m hm _ he hc]
    exact congrArg (fun z => z + (r+r)*E p (L p g false (entry p g k b n)))
        (insert_zero_age p g r hr m hm _ _)

include hko hki in
theorem outlet_age_clock (b n m : TreeN) (hn : TreeN.PathLT n m) (r : F) (hr : 𝟘 ≤ r) :
    excess p g r m (R p g k b (s n)) =
        excess p g r m (R p g k b n) +
        (r+r)*(𝟙 + -(cl104Pow (cl104A b) (s n)*cl104Pow (cl104A b) (s n))) := by
    rw [outlet_age_step p g k hko hki b n m hn r hr,← omegaHaarCompletion_pair_self,
        cl104_tail_energy p g k hko hki]


theorem lost_step (b n : TreeN) :
    let t := cl104Pow (cl104A b) n
    let u := cl104Pow (cl104A b) (s n)
    𝟙 + -(u*u) = (𝟙 + -(t*t)) + (cl104Beta b*t)*(cl104Beta b*t) := by
    dsimp only
    rw [cl104_pow_succ,mul_mul_mul_comm (cl104Beta b) _ (cl104Beta b),
        mul_mul_mul_comm (cl104A b) _ (cl104A b)]
    have h : cl104Beta b * cl104Beta b = 𝟙 + -(cl104A b*cl104A b) :=
        cl104_alg_solve _ _ ((add_comm _ _).trans (cl104_beta_sq b))
    rw [h,right_distrib,one_mul,neg_mul,add_assoc,← add_assoc (-(_*_)),neg_add_cancel,zero_add]

include hko hki in
theorem outlet_age_second_difference (b n m : TreeN) (hn : TreeN.PathLT (s n) m)
    (r : F) (hr : 𝟘 ≤ r) :
    let v := fun j => excess p g r m (R p g k b j)
    let w := cl104Beta b*cl104Pow (cl104A b) (s n)
    v (s (s n)) + -v (s n) = (v (s n) + -v n) + (r+r)*(w*w) := by
    have hh := TreeN.lt_trans (TreeN.lt_succ_self n) hn
    have h1 := outlet_age_clock p g k hko hki b n m hh r hr
    have h2 := outlet_age_clock p g k hko hki b (s n) m hn r hr
    dsimp only
    rw [h2,add_comm (excess p g r m (R p g k b (s n))),add_assoc,add_neg_cancel,
        add_zero,h1,add_comm (excess p g r m (R p g k b n)),add_assoc _ (excess p g r m (R p g k b n)),
        add_neg_cancel,add_zero,lost_step b (s n),left_distrib]

end Tail
end CNNA.PaperFO6Time
