import Phase3_0271.FrontArrival

/-!
A finite two-arm train encoded in one initial CL-291 state.
Each left- or right-going amplitude is read only in its outgoing component.
The sequence is prepared. No creation law or detection rule is included.
-/

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId Energy
open CNNA.PaperFO6Concurrent CNNA.SixArm CNNA.TreeCellCoordinates CNNA.OmegaCellTreeN
open CNNA.PaperFNativeSampling
namespace CNNA.PaperEFront

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "U" => r173RotationOne
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "N" => OmegaNode TreeN.zero
local notation "B" => omegaHaarCompletion_pair
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "rad" => TreeZ.absN
local notation "Zₙ" => TreeZ.ofN
local infix:50 " ≤ₚ " => TreeN.PathLE
local infix:50 " <ₚ " => TreeN.PathLT
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable (p : N) (c : Site)

/-- Sample at zero lies at the origin. Later samples approach from opposite sides. -/
def feed (q : TreeN → C) (i : TreeZ) : C :=
    match i.pos, i.neg with
    | [], [] => q o
    | _::n, _ => (𝟘,(q (s n)).2)
    | [], _::n => ((q (s n)).1,𝟘)

def train (J : TreeN) (q : TreeN → C) : H p := packet p c J (feed q)

theorem feed_right (q : TreeN → C) (n : TreeN) : feed q (Zₙ (s n)) = (𝟘,(q (s n)).2) := rfl
theorem feed_left (q : TreeN → C) (n : TreeN) : feed q (-Zₙ (s n)) = ((q (s n)).1,𝟘) := rfl

theorem train_at {J : TreeN} (q : TreeN → C) (i : TreeZ) (hi : rad i ≤ₚ J) :
    cell p c (train p c J q) i = feed q i :=
    inject_seen _ _ _ _ (nodup J) _ (mem_window.mpr hi)

theorem train_out {J : TreeN} (q : TreeN → C) (i : TreeZ) (hi : J <ₚ rad i) :
    cell p c (train p c J q) i = czero :=
    inject_away _ _ _ _ i (fun h => TreeN.not_lt_of_le (mem_window.mp h) hi)

/-- Bilinear cost accumulated one sample at a time through the inclusive index J. -/
def cost (q r : TreeN → C) : TreeN → F
  | [] => (q o).1*(r o).1+(q o).2*(r o).2
  | _::n => ((q (s n)).1*(r (s n)).1+(q (s n)).2*(r (s n)).2)+cost q r n

private theorem pair_last (f g : Profile) (i : TreeZ) (L : List TreeZ) :
    pairing f g (L++[i]) = pairing f g L + ((f i).1*(g i).1+(f i).2*(g i).2) := by
    induction L with
    | nil =>
      change _ + 𝟘 = 𝟘 + _
      rw [add_zero,zero_add]
    | cons hd t ih =>
      rw [List.cons_append,pairing,pairing,ih,← add_assoc _ (pairing f g t)]

private theorem pair_match (f g k : Profile) (L : List TreeZ) (hl : ∀ i, i ∈ L → g i = k i) :
    pairing f g L = pairing f k L := by
    induction L with
    | nil => rfl
    | cons a t ih =>
      rw [pairing,pairing,hl a (List.mem_cons.mpr (.inl rfl)),
          ih (fun i hi => hl i (List.mem_cons.mpr (.inr hi)))]

theorem feed_pair (J : TreeN) (q r : TreeN → C) :
    pairing (feed q) (feed r) (window J) = cost q r J := by
    induction J with
    | nil =>
      change ((q o).1*(r o).1+(q o).2*(r o).2)+𝟘 = _
      rw [add_zero]
      rfl
    | cons hd n ih =>
      rw [window,pairing,pair_last,ih,cost,feed_right,feed_right,feed_left,feed_left]
      simp only [zero_mul,add_zero,zero_add]
      rw [← add_assoc,add_comm _ ((q (s n)).1 * (r (s n)).1),← add_assoc]

/-- Every sample is paid for once. In particular set r = q for the energy. -/
theorem train_pair (J : TreeN) (q r : TreeN → C) :
    B p (train p c J q) (train p c J r) = cost q r J := by
    refine (inject_test p c (feed q) (window J) (train p c J r)).trans ?_
    rw [pair_match _ _ (feed r) _ (fun i hi => train_at p c _ _ (mem_window.mp hi)),feed_pair]

variable {p c} {T R : H p → H p} (hh : Native p c U U T R)
include hh

theorem delay (x : H p) (j : TreeZ) (a d n : TreeN) :
    ((cell p c (travel T x (a+n)) (j+Zₙ a)).1,
     (cell p c (travel T x (d+n)) (j+ -Zₙ d)).2) = cell p c (travel T x n) j := by
    rw [transport hh,transport hh,transport hh,TreeZ.ofN_add,TreeZ.ofN_add,neg_add]
    simp only
    rw [← add_assoc (j+Zₙ a),← add_assoc (j+ -Zₙ d),add_assoc j (Zₙ a),
        add_assoc j (-Zₙ d),add_neg_cancel,neg_add_cancel,add_zero]

theorem source {J n : TreeN} (q : TreeN → C) (hn : n ≤ₚ J) :
    cell p c (travel T (train p c J q) n) 𝟘 = q n := by
    rw [transport hh,zero_add,zero_add,
      train_at p c q _ (by rw [TreeZ.absN_neg,TreeZ.absN_ofN]; exact hn),
      train_at p c q _ (by rw [TreeZ.absN_ofN]; exact hn)]
    cases n with
    | nil => rfl
    | cons hd n => cases hd; rfl

theorem source_out {J n : TreeN} (q : TreeN → C) (hn : J <ₚ n) :
    cell p c (travel T (train p c J q) n) 𝟘 = czero := by
    rw [transport hh,zero_add,zero_add,
      train_out p c q _ (by rw [TreeZ.absN_neg,TreeZ.absN_ofN]; exact hn),
      train_out p c q _ (by rw [TreeZ.absN_ofN]; exact hn)]

theorem deliver {J n : TreeN} (q : TreeN → C) (a d : TreeN) (hn : n ≤ₚ J) :
    ((cell p c (travel T (train p c J q) (a+n)) (Zₙ a)).1,
     (cell p c (travel T (train p c J q) (d+n)) (-Zₙ d)).2) = q n := by
    have e := delay hh (train p c J q) 𝟘 a d n
    rw [zero_add,zero_add,source hh q hn] at e
    exact e

theorem delivered_out {J n : TreeN} (q : TreeN → C) (a d : TreeN) (hn : J <ₚ n) :
    ((cell p c (travel T (train p c J q) (a+n)) (Zₙ a)).1,
     (cell p c (travel T (train p c J q) (d+n)) (-Zₙ d)).2) = czero := by
    have e := delay hh (train p c J q) 𝟘 a d n
    rw [zero_add,zero_add,source_out hh q hn] at e
    exact e

/-- Only the outgoing port is dark before its first possible arrival.
The other port can already carry part of the incoming train. -/
theorem early (J : TreeN) (q : TreeN → C) {a n : TreeN} (hn : n <ₚ a) :
    (cell p c (travel T (train p c J q) n) (Zₙ a)).1 = 𝟘 ∧
    (cell p c (travel T (train p c J q) n) (-Zₙ a)).2 = 𝟘 := by
    obtain ⟨k,hk⟩ := (TreeN.le_iff_exists_add _ _).1 (TreeN.succ_le_of_lt hn)
    rw [TreeN.succ_add,← TreeN.add_succ,TreeN.add_comm] at hk
    have h₁ : Zₙ a+ -Zₙ n = Zₙ (s k) := by
      rw [hk,TreeZ.ofN_add,add_assoc,add_neg_cancel,add_zero]
    have h₂ : -Zₙ a+ Zₙ n = -Zₙ (s k) := by
      rw [hk,TreeZ.ofN_add,neg_add,add_assoc,neg_add_cancel,add_zero]
    rw [transport hh,transport hh,h₁,h₂]
    simp only
    rcases TreeN.le_or_lt (s k) J with he | he
    · rw [train_at p c q _ (by rw [TreeZ.absN_ofN]; exact he),
          train_at p c q _ (by rw [TreeZ.absN_neg,TreeZ.absN_ofN]; exact he)]
      exact ⟨rfl,rfl⟩
    · rw [train_out p c q _ (by rw [TreeZ.absN_ofN]; exact he),
          train_out p c q _ (by rw [TreeZ.absN_neg,TreeZ.absN_ofN]; exact he)]
      exact ⟨rfl,rfl⟩

end CNNA.PaperEFront
