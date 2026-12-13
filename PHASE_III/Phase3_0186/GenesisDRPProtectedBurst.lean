import Phase3_0184.GenesisDRPProtectedBridge
open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless

local notation "drpN3" => (TreeN.succ TreeN.two)
open Energy

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "i1" => s o
local notation "i2" => s i1
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "R" => TreeR QStar
local notation "A" => omegaHaarCompletion_add
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "Z" => omegaHaarCompletion_zero
local notation "S" => omegaHaarCompletion_scale
local notation "X" => ffLateralOut
local notation "C" => ffDRPState
local notation "G" => ffDRPBank
local notation "U" => ffDRPProtectedRound
local notation "T" => ffDRPStored
local notation "next" => ffDRPNext
local notation "emit" => ffDRPEmit

private def drpBurstHalf : R := ofQ (eps (K := QStar) TreeN.one)

private theorem drp_burst_half (x : R) : drpBurstHalf*x + drpBurstHalf*x = x := by
    have hh : drpBurstHalf + drpBurstHalf = 𝟙 := by
        unfold drpBurstHalf
        rw [← ofQ_add]
        have he : eps (K := QStar) TreeN.one + eps (K := QStar) TreeN.one = 𝟙 :=
            (eps_succ_add (K := QStar) o).trans (eps_zero (K := QStar))
        rw [he]
        rfl
    rw [← right_distrib,hh,one_mul]

def ffDRPBurstPlus (x y : R) : R := drpBurstHalf*(x+y)

def ffDRPBurstMinus (x y : R) : R := drpBurstHalf*(x + -y)

theorem ff_drp_burst_stereo_split (x y : R) :
    ffDRPBurstPlus x y + ffDRPBurstMinus x y = x ∧
    ffDRPBurstPlus x y + -ffDRPBurstMinus x y = y := by
    constructor
    · unfold ffDRPBurstPlus ffDRPBurstMinus
      rw [← left_distrib,add_add_add_comm,add_neg_cancel,add_zero,left_distrib,drp_burst_half]
    · unfold ffDRPBurstPlus ffDRPBurstMinus
      rw [← mul_neg,← left_distrib,neg_add,neg_neg,add_add_add_comm,add_neg_cancel,
          zero_add,left_distrib,drp_burst_half]

private theorem drp_burst_core_empty (p : N) (g : FFLateralSite) (f : TreeN) (bs : List R) :
    C p g f 𝟘 𝟘 [] bs = G p g o bs := by
    simp only [ffDRPState,ffDRPTrain,omegaHaarCompletion_scale_zero,omegaHaarCompletion_zero_add]

private theorem drp_burst_zero_write (p : N) (g : FFLateralSite) (f : TreeN) (a t u v : R)
    (h : g.arity = o) (hf : TreeN.PathLE g.arity f) (xs : List R) :
    let t₁ := next g f a t
    U p g f (C p g f a t (u::v::xs) []) =
      C p g f v (next g f u t₁) xs [emit g f u t₁, emit g f a t] := by
    dsimp only
    have hh : C p g f a t (u::v::xs) [] = C p g f a t (u::v::xs) [𝟘+𝟘,𝟘 + -𝟘] := by
        simp only [zero_add,neg_zero,ffDRPState,ffDRPBank,omegaHaarCompletion_scale_zero,
            omegaHaarCompletion_zero_add]
    rw [hh,ff_drp_protected_driven_block p g h f hf]
    unfold ffDRPStored
    simp only [omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero]

theorem ff_drp_burst_terminal_zero (g : FFLateralSite) (f : TreeN) (a b : R) :
    let c := ffRecordSelfAmplitude g f
    next g f (-(b*c*c)) (next g f (-(a*c*c)) (next g f b (next g f a 𝟘))) = 𝟘 := by
    dsimp only
    let c := ffRecordSelfAmplitude g f
    let m := -omegaRealTwo
    change -(b*c*c)*m+((-(a*c*c))*m+((b*m+(a*m+𝟘*c)*c)*c))*c = 𝟘
    rw [zero_mul,add_zero,right_distrib,right_distrib,right_distrib,neg_mul,neg_mul]
    have hc (z : R) : z*c*c*m = z*m*c*c := by
        rw [mul_assoc (z*c) c m,mul_comm c m,← mul_assoc,mul_assoc z c m,mul_comm c m,← mul_assoc]
    have hb (z : R) : z*c*c*m*c = z*m*c*c*c := congrArg (fun x : R => x*c) (hc z)
    rw [hc b,neg_mul,hb a]
    generalize b*m*c*c = x
    generalize a*m*c*c*c = y
    show -x + (-y + (x+y)) = 𝟘
    rw [← add_assoc (-y) x y,add_comm (-y) x,add_assoc x (-y) y,neg_add_cancel,add_zero,neg_add_cancel]

def ffDRPBurstAge : TreeN → TreeN
    | [] => i2
    | _ :: n => s (s (ffDRPBurstAge n))

theorem ff_drp_burst_capture (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (hf : TreeN.PathLE g.arity f) (a b u v : R)
    (hz : next g f v (next g f u (next g f b (next g f a 𝟘))) = 𝟘) (n : TreeN) :
    let t₁ := next g f a 𝟘
    let t₂ := next g f b t₁
    let t₃ := next g f u t₂
    let e₀ := emit g f a 𝟘
    let e₁ := emit g f b t₁
    let e₂ := emit g f u t₂
    let e₃ := emit g f v t₃
    ffDRPProtectedRounds p g f (C p g f a 𝟘 [b,u,v,𝟘] []) (drpN3+n) =
      A p (T p g (ffDRPBurstPlus e₃ e₂) (ffDRPBurstMinus e₃ e₂) (ffDRPBurstAge n))
          (T p g (ffDRPBurstPlus e₁ e₀) (ffDRPBurstMinus e₁ e₀) (s (s (ffDRPBurstAge n)))) := by
    dsimp only
    let t₁ := next g f a 𝟘
    let t₂ := next g f b t₁
    let t₃ := next g f u t₂
    let e₀ := emit g f a 𝟘
    let e₁ := emit g f b t₁
    let e₂ := emit g f u t₂
    let e₃ := emit g f v t₃
    have h₀ : U p g f (C p g f a 𝟘 [b,u,v,𝟘] []) =
        C p g f u t₂ [v,𝟘] [e₁,e₀] := drp_burst_zero_write p g f a 𝟘 b u h hf [v,𝟘]
    have h₁ : U p g f (C p g f u t₂ [v,𝟘] [e₁,e₀]) =
        A p (G p g o [e₃,e₂]) (T p g (ffDRPBurstPlus e₁ e₀) (ffDRPBurstMinus e₁ e₀) i2) := by
        obtain ⟨hl,hr⟩ := ff_drp_burst_stereo_split e₁ e₀
        have hh := ff_drp_protected_driven_block p g h f hf u t₂ v 𝟘
            (ffDRPBurstPlus e₁ e₀) (ffDRPBurstMinus e₁ e₀) []
        dsimp only at hh
        rw [hl,hr,show next g f v (next g f u t₂) = 𝟘 from hz,drp_burst_core_empty] at hh
        exact hh
    have h₂ : U p g f (A p (G p g o [e₃,e₂]) (T p g (ffDRPBurstPlus e₁ e₀) (ffDRPBurstMinus e₁ e₀) i2)) =
        A p (T p g (ffDRPBurstPlus e₃ e₂) (ffDRPBurstMinus e₃ e₂) i2)
          (T p g (ffDRPBurstPlus e₁ e₀) (ffDRPBurstMinus e₁ e₀) (s (s i2))) := by
        obtain ⟨hl,hr⟩ := ff_drp_burst_stereo_split e₃ e₂
        have hh := ff_drp_protected_write_with_old_record p g h f
            (ffDRPBurstPlus e₃ e₂) (ffDRPBurstMinus e₃ e₂) (ffDRPBurstPlus e₁ e₀) (ffDRPBurstMinus e₁ e₀) o
        rw [hl,hr] at hh
        exact hh
    induction n with
    | nil =>
        change U p g f (U p g f (U p g f (C p g f a 𝟘 [b,u,v,𝟘] []))) = _
        rw [h₀,h₁,h₂]
        rfl
    | cons drpUnit n ih =>
        cases drpUnit
        change ffDRPProtectedRounds p g f (C p g f a 𝟘 [b,u,v,𝟘] []) (drpN3 + s n) = _
        rw [TreeN.add_succ,ff_drp_protected_rounds_succ,ih,ff_drp_protected_round_add]
        cases n with
        | nil =>
            rw [ffDRPBurstAge,ff_drp_protected_retains p g h,ff_drp_protected_retains p g h]
            rfl
        | cons drpUnit k =>
            cases drpUnit
            rw [ffDRPBurstAge,ff_drp_protected_retains p g h,ff_drp_protected_retains p g h]
            rfl

private theorem drp_burst_packet_sep (p : N) (g : FFLateralSite) (b : Bool) (j : TreeN) :
    B p (ffDRPRegisterPacket p g b j) (ffDRPRegisterPacket p g b (s (s j))) = 𝟘 := by
    let l := ffDRPRegisterLane g b
    have hh (i k : TreeN) (ht : TreeN.PathLT i k) :
        B p (ffDRPRegisterMode p g b i) (ffDRPRegisterMode p g b k) = 𝟘 := by
        exact (ff_buffer_arm_gram p l.node l.arity l.out).2 i k (fun h => TreeN.lt_irrefl _ (h ▸ ht))
    have h₀ := TreeN.lt_succ_self j
    have h₁ := TreeN.lt_succ_self (s j)
    have h₂ := TreeN.lt_succ_self (s (s j))
    simp only [ffDRPRegisterPacket,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
        hh j _ (TreeN.lt_trans h₀ h₁),hh j _ (TreeN.lt_trans h₀ (TreeN.lt_trans h₁ h₂)),
        hh (s j) _ h₁,hh (s j) _ (TreeN.lt_trans h₁ h₂),add_zero]

theorem ff_drp_burst_two_packet_fixed_energy (p : N) (g : FFLateralSite) (b : Bool)
    (j : TreeN) (u v r t : R) :
    let x := A p (T p g u v j) (T p g r t (s (s j)))
    let z := P p (ffDRPRegisterCut g b) x
    let a := if b then v else u
    let d := if b then t else r
    omegaHaarCompletion_energy p z = a*a*(𝟙+𝟙) + d*d*(𝟙+𝟙) := by
    dsimp only
    have hproj (a d : R) (k : TreeN) :
        P p (ffDRPRegisterCut g b) (T p g a d k) =
          S p (if b then d else a) (ffDRPRegisterPacket p g b k) := by
        cases b
        · exact (ff_drp_fixed_register_reads p g a d k).1
        · exact (ff_drp_fixed_register_reads p g a d k).2
    have hEn (a d : R) (k : TreeN) :
        omegaHaarCompletion_energy p (P p (ffDRPRegisterCut g b) (T p g a d k)) =
        (if b then d else a)*(if b then d else a)*(𝟙+𝟙) := by
        cases b
        · exact (ff_drp_protected_fixed_energy p g a d k).1
        · exact (ff_drp_protected_fixed_energy p g a d k).2
    let x := P p (ffDRPRegisterCut g b) (T p g u v j)
    let y := P p (ffDRPRegisterCut g b) (T p g r t (s (s j)))
    have hxy : B p x y = 𝟘 := by
        unfold x y
        rw [hproj,hproj,omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
            drp_burst_packet_sep,mul_zero,mul_zero]
    rw [omegaHaarCompletion_reminimize_add,← omegaHaarCompletion_pair_self]
    change B p (A p x y) (A p x y) = _
    rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_comm p y x,hxy,add_zero,zero_add,
        omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self,hEn,hEn]

theorem ff_drp_burst_capture_fixed_energy (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (hf : TreeN.PathLE g.arity f) (a b : R) (lane : Bool) (n : TreeN) :
    let c := ffRecordSelfAmplitude g f
    let u := -(a*c*c)
    let v := -(b*c*c)
    let t₁ := next g f a 𝟘
    let t₂ := next g f b t₁
    let t₃ := next g f u t₂
    let e₀ := emit g f a 𝟘
    let e₁ := emit g f b t₁
    let e₂ := emit g f u t₂
    let e₃ := emit g f v t₃
    let x := ffDRPProtectedRounds p g f (C p g f a 𝟘 [b,u,v,𝟘] []) (drpN3+n)
    let ca := if lane then ffDRPBurstMinus e₃ e₂ else ffDRPBurstPlus e₃ e₂
    let cb := if lane then ffDRPBurstMinus e₁ e₀ else ffDRPBurstPlus e₁ e₀
    omegaHaarCompletion_energy p (P p (ffDRPRegisterCut g lane) x) =
        ca*ca*(𝟙+𝟙) + cb*cb*(𝟙+𝟙) := by
    dsimp only
    rw [ff_drp_burst_capture p g h f hf _ _ _ _ (ff_drp_burst_terminal_zero g f a b)]
    exact ff_drp_burst_two_packet_fixed_energy p g lane (ffDRPBurstAge n) _ _ _ _

theorem ff_drp_burst_alignment_dark (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (hf : TreeN.PathLE g.arity f) (a b u v : R)
    (hz : next g f v (next g f u (next g f b (next g f a 𝟘))) = 𝟘) (n : TreeN) :
    let t₁ := next g f a 𝟘
    let t₂ := next g f b t₁
    let t₃ := next g f u t₂
    let e₀ := emit g f a 𝟘
    let e₁ := emit g f b t₁
    let e₂ := emit g f u t₂
    let e₃ := emit g f v t₃
    let y := ffDRPProtectedRounds p g f (C p g f a 𝟘 [b,u,v,𝟘] []) (drpN3+n)
    (e₁ = e₀ → e₃ = e₂ → omegaHaarCompletion_energy p (P p (ffDRPRegisterCut g true) y) = 𝟘) ∧
    (e₁ = -e₀ → e₃ = -e₂ → omegaHaarCompletion_energy p (P p (ffDRPRegisterCut g false) y) = 𝟘) := by
    dsimp only
    rw [ff_drp_burst_capture p g h f hf a b u v hz]
    constructor
    · intro h₁ h₃
      rw [ff_drp_burst_two_packet_fixed_energy, h₁,h₃]
      simp only [ite_true,ffDRPBurstMinus,add_neg_cancel,mul_zero,zero_mul,zero_add]
    · intro h₁ h₃
      rw [ff_drp_burst_two_packet_fixed_energy,h₁,h₃]
      simp only [ite_eq_right (by decide : ¬ false = true),ffDRPBurstPlus,neg_add_cancel,mul_zero,zero_mul,zero_add]

#print axioms LocalStar.Rootless.ff_drp_burst_stereo_split
#print axioms LocalStar.Rootless.ff_drp_burst_terminal_zero
#print axioms LocalStar.Rootless.ff_drp_burst_capture
#print axioms LocalStar.Rootless.ff_drp_burst_two_packet_fixed_energy
#print axioms LocalStar.Rootless.ff_drp_burst_capture_fixed_energy
#print axioms LocalStar.Rootless.ff_drp_burst_alignment_dark
end LocalStar.Rootless
