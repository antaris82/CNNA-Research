import Phase3_0264.ContactBoundary

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent (mode)
open CNNA.ClosedReturn (slot)
open CNNA.ContactTreeN (turn turn_zero turn_one turn_unit)
open CNNA.SixArm (Site)
open CNNA.LoadedContact

namespace CNNA.WeakTrain

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "A" => omegaHaarCompletion_add
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "E" => omegaHaarCompletion_energy
local notation "M" => r173RotationMul
local infix:50 " ≤ₚ " => TreeN.PathLE
local infix:50 " <ₚ " => TreeN.PathLT
variable (p : N) (c : Site) (b : TreeN)
local notation "L" => mode p c.g.first c.l
local notation "W" => ffLateralIn p c.g.second
local notation "I" => slot p c.toPorts
local notation "O" => orbit p c b
local notation "R" => loaded p c
local notation "Nq" => (natCast : TreeN → QStar)
set_option maxHeartbeats 400000
set_option maxRecDepth 4096

def train (d : TreeN) (f : TreeN → F) : TreeN → V p
    | [] => Z p
    | _ :: n => A p (train d f n) (S p (f n) (W (d+n)))

def start (r : F) (d : TreeN) (f : TreeN → F) (n : TreeN) :=
    A p (R r 𝟙) (train p c d f n)

variable (d : TreeN) (f : TreeN → F)
local notation "V₀" => train p c d f

theorem outside (n j : TreeN) (hj : j <ₚ d ∨ d+n ≤ₚ j) :
    B p (W j) (V₀ n) = 𝟘 := by
    induction n with
    | nil => exact omegaHaarCompletion_pair_zero_right p _
    | cons h n ih =>
        cases h
        change j <ₚ d ∨ d+s n ≤ₚ j at hj
        rw [TreeN.add_succ] at hj
        have hne : j ≠ d+n := by
            rcases hj with h|h
            · exact TreeN.ne_of_lt (TreeN.lt_of_lt_of_le h (TreeN.le_add d n))
            · exact Ne.symm (TreeN.ne_of_lt (TreeN.lt_of_succ_le h))
        rw [train,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
            cl104_gWWne p c.g.second _ _ hne,mul_zero,add_zero]
        exact ih (hj.imp_right (fun h => TreeN.le_of_lt (TreeN.lt_of_succ_le h)))

theorem inside (n j : TreeN) (hj : j <ₚ n) : B p (W (d+j)) (V₀ n) = f j := by
    induction n with
    | nil => exact (TreeN.not_lt_zero _ hj).elim
    | cons h n ih =>
        cases h
        rw [train,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right]
        rcases TreeN.eq_or_lt_of_le (TreeN.le_of_lt_succ hj) with e|e
        · rw [e,outside p c d f n _ (Or.inr (TreeN.le_refl _)),cl104_gWW,mul_one,zero_add]
        · rw [cl104_gWWne p c.g.second _ _ (TreeN.ne_of_lt (TreeN.add_lt_add_left d e)),
              mul_zero,add_zero,ih e]

theorem spare (n i : TreeN) : B p (L i) (V₀ n) = 𝟘 := by
    induction n with
    | nil => exact omegaHaarCompletion_pair_zero_right p _
    | cons h n ih =>
        rw [train,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
            omegaHaarCompletion_pair_comm p (L i) (W (d+n)),inlet_orth,mul_zero,add_zero,ih]

theorem zero_slot (n : TreeN) : I (V₀ n) = 𝟘 := by
    induction n with
    | nil => exact omegaHaarCompletion_pair_zero_right p _
    | cons h n ih =>
        unfold slot at ih ⊢
        rw [train,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
            cl104_gVW,mul_zero,add_zero,ih]

theorem price (n : TreeN) : E p (V₀ (s n)) = f n*f n + E p (V₀ n) := by
    have hv := outside p c d f n (d+n) (Or.inr (TreeN.le_refl _))
    have ht := (omegaHaarCompletion_pair_comm p (V₀ n) (W (d+n))).trans hv
    change E p (A p (V₀ n) (S p (f n) (W (d+n)))) = _
    rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_add_left,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_left,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_scale_right,hv,ht,cl104_gWW,mul_one,mul_zero,add_zero,
        zero_add,omegaHaarCompletion_pair_self,add_comm]

theorem budget (k : TreeN) (hf : ∀ j, f j*f j ≤ ofQ (eps (K := QStar) k * eps k)) (n : TreeN) :
    E p (V₀ n) ≤ ofQ (Nq n * (eps k*eps k)) := by
    induction n with
    | nil =>
        change E p (Z p) ≤ ofQ ((𝟘 : QStar)*(eps k*eps k))
        rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_zero_right,zero_mul,ofQ_zero]
        exact TreeR.le_refl _
    | cons h n ih =>
        cases h
        change E p (V₀ (s n)) ≤ ofQ ((𝟙+Nq n)*(eps k*eps k))
        rw [price,right_distrib,one_mul,ofQ_add]
        exact TreeR.add_le_add (hf n) ih

theorem total (r : F) (n : TreeN) :
    E p (start p c r d f n) = (r*r+𝟙)+E p (V₀ n) := by
    have he := exact_budget p c o r 𝟙 𝟘 o o
    rw [pulse_zero,fixed_ready,one_mul,zero_mul,add_zero] at he
    have hh : B p (R r 𝟙) (V₀ n) = 𝟘 := by
        rw [loaded,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
            omegaHaarCompletion_pair_scale_left,spare,spare,mul_zero,mul_zero,zero_add]
    unfold start
    rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_add_left,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_comm p (V₀ n) (R r 𝟙),hh,zero_add,add_zero,
        omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self,he]

variable (r : F) (n : TreeN)
local notation "x₀" => start p c r d f n

theorem init :
    meter p c x₀ = (r,𝟘) ∧ pilot p c x₀ = 𝟙 ∧ feed p c x₀ o = 𝟘 := by
    have h := initialized p c r 𝟙 𝟘 o
    rw [pulse_zero] at h
    have hz := zero_slot p c d f n
    change _ ∧ _ ∧ I x₀ = _
    unfold start meter pilot slot
    unfold slot at hz
    simp only [omegaHaarCompletion_pair_add_right,spare,hz,add_zero]
    exact h

theorem incoming (j : TreeN) :
    feed p c x₀ (s j) = B p (W j) (V₀ n) := by
    change B p (W j) (A p (R r 𝟙) (V₀ n)) = _
    simp only [loaded,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        inlet_orth,mul_zero,zero_add]

theorem waiting (m : TreeN) (hm : m ≤ₚ s d) : meter p c (O x₀ m) = (r,𝟘) := by
    induction m with
    | nil => exact (init p c d f r n).1
    | cons a m ih =>
        cases a
        refine (hold p c b x₀ m ?_).trans (ih (TreeN.le_trans (TreeN.le_succ m) hm))
        cases m with
        | nil => exact (init p c d f r n).2.2
        | cons i j =>
            cases i
            change feed p c x₀ (s j) = 𝟘
            rw [incoming]
            exact outside p c d f n j (Or.inl (TreeN.lt_of_succ_le
                (TreeN.le_of_lt_succ (TreeN.lt_of_succ_le hm))))

theorem track (path : TreeN → F) (h₀ : path o = 𝟘)
    (hs : ∀ j, M (turn (f j)) (turn (path j)) = turn (path (s j))) (m : TreeN) (hm : m ≤ₚ n) :
    meter p c (O x₀ (s (d+m))) = M (turn (path m)) (r,𝟘) := by
    induction m with
    | nil =>
        change meter p c (O x₀ (s (d+o))) = M (turn (path o)) (r,𝟘)
        rw [h₀,turn_zero,r173Rotation_mul_comm,r173Rotation_mul_one,TreeN.add_zero,
            waiting p c b d f r n _ (TreeN.le_refl _)]
    | cons i m ih =>
        cases i
        have hlt : m <ₚ n := TreeN.lt_of_succ_le hm
        change meter p c (O x₀ (s (d+s m))) = M (turn (path (s m))) (r,𝟘)
        rw [TreeN.add_succ,history,(init p c d f r n).2.1,one_mul,incoming,
            inside p c d f n m hlt,ih (TreeN.le_of_lt hlt),← r173Rotation_mul_assoc,hs]

theorem steady (j : TreeN) :
    meter p c (O x₀ (s (d+n)+j)) = meter p c (O x₀ (s (d+n))) := by
    induction j with
    | nil =>
        change meter p c (O x₀ (s (d+n)+o)) = _
        rw [TreeN.add_zero]
    | cons i j ih =>
        cases i
        change meter p c (O x₀ (s (d+n)+s j)) = _
        rw [TreeN.add_succ]
        refine (hold p c b x₀ _ ?_).trans ih
        rw [TreeN.succ_add,incoming]
        exact outside p c d f n _ (Or.inr (TreeN.le_add _ _))

end CNNA.WeakTrain
