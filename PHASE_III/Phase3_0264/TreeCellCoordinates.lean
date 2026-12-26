import Phase3_0264.SixArm
import Phase3_0261.CL288JointStep

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
namespace CNNA.TreeCellCoordinates

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local infix:50 " ≤ₚ " => TreeN.PathLE
local infix:50 " <ₚ " => TreeN.PathLT
local notation "Zₙ" => TreeZ.ofN
local notation "rad" => TreeZ.absN

def address (j : TreeZ) : TreeN :=
    match j.neg with
    | [] => p3gTwice j.pos
    | _::n => s (p3gTwice n)

theorem address_nonneg (n : TreeN) : address (Zₙ n) = p3gTwice n := by
    cases n <;> rfl

theorem address_negative (n : TreeN) : address (-Zₙ (s n)) = s (p3gTwice n) := rfl

private theorem signed_cases (j : TreeZ) :
        (∃ n : TreeN, j=Zₙ n) ∨ (∃ n : TreeN, j= -Zₙ (s n)) := by
    cases TreeZ.sign j with
    | zero h => exact Or.inl ⟨o,h⟩
    | pos n h => exact Or.inl ⟨s n,h⟩
    | neg n h => exact Or.inr ⟨n,h⟩

theorem address_inj {i j : TreeZ} (h : address i=address j) : i=j := by
    rcases signed_cases i with ⟨a,ha⟩ | ⟨a,ha⟩ <;>
      rcases signed_cases j with ⟨b,hb⟩ | ⟨b,hb⟩
    · rw [ha,hb,address_nonneg,address_nonneg] at h
      have e := congrArg p3gPairAddress h
      rw [p3g_address_even,p3g_address_even] at e
      have h' : a=b := congrArg Prod.fst e
      rw [ha,hb,h']
    · rw [ha,hb,address_nonneg,address_negative] at h
      have e := congrArg p3gPairAddress h
      rw [p3g_address_even,p3g_address_odd] at e
      exact False.elim (Bool.noConfusion (congrArg Prod.snd e))
    · rw [ha,hb,address_negative,address_nonneg] at h
      have e := congrArg p3gPairAddress h
      rw [p3g_address_odd,p3g_address_even] at e
      exact False.elim (Bool.noConfusion (congrArg Prod.snd e))
    · rw [ha,hb,address_negative,address_negative] at h
      have e := congrArg p3gPairAddress h
      rw [p3g_address_odd,p3g_address_odd] at e
      have h' : a=b := congrArg Prod.fst e
      rw [ha,hb,h']

def decode (a : TreeN) : TreeZ :=
    let q := p3gPairAddress a
    if q.2 then -Zₙ (s q.1) else Zₙ q.1

theorem decode_address (j : TreeZ) : decode (address j)=j := by
    rcases signed_cases j with ⟨n,h⟩ | ⟨n,h⟩
    · rw [h,address_nonneg,decode,p3g_address_even]
      rfl
    · rw [h,address_negative,decode,p3g_address_odd]
      rfl

private theorem parity_complete (a : TreeN) :
        (∃ n, a=p3gTwice n) ∨ ∃ n, a=s (p3gTwice n) := by
    induction a with
    | nil => exact Or.inl ⟨o,rfl⟩
    | cons c a ih =>
      cases c
      rcases ih with ⟨n,h⟩ | ⟨n,h⟩
      · exact Or.inr ⟨n,by rw [h]; rfl⟩
      · exact Or.inl ⟨s n,by rw [h]; rfl⟩

theorem address_surjective (a : TreeN) : ∃ j : TreeZ, address j=a := by
    rcases parity_complete a with ⟨n,h⟩ | ⟨n,h⟩
    · exact ⟨Zₙ n,(address_nonneg n).trans h.symm⟩
    · exact ⟨-Zₙ (s n),(address_negative n).trans h.symm⟩

theorem address_decode (a : TreeN) : address (decode a)=a := by
    obtain ⟨j,h⟩ := address_surjective a
    rw [← h,decode_address]

def nextAddress (a : TreeN) : TreeN := address (decode a+𝟙)
def prevAddress (a : TreeN) : TreeN := address (decode a+ -𝟙)

theorem nextAddress_address (j : TreeZ) : nextAddress (address j)=address (j+𝟙) := by
    rw [nextAddress,decode_address]

theorem prevAddress_address (j : TreeZ) : prevAddress (address j)=address (j+ -𝟙) := by
    rw [prevAddress,decode_address]

theorem signed_radius (j : TreeZ) : j=Zₙ (rad j) ∨ j= -Zₙ (rad j) := by
    rcases signed_cases j with ⟨n,hn⟩ | ⟨n,hn⟩
    · left
      rw [hn,TreeZ.absN_ofN]
    · right
      rw [hn,TreeZ.absN_neg,TreeZ.absN_ofN]

private theorem radius_zero {j : TreeZ} (h : rad j=o) : j=𝟘 := by
    rcases signed_radius j with e | e
    · rw [h,TreeZ.ofN_zero] at e
      exact e
    · rw [h,TreeZ.ofN_zero,neg_zero] at e
      exact e

theorem radius_next (j : TreeZ) : rad (j+𝟙) ≤ₚ s (rad j) := by
    rcases signed_cases j with ⟨n,hn⟩ | ⟨n,hn⟩
    · rw [hn,← TreeZ.ofN_one,← TreeZ.ofN_add,TreeZ.absN_ofN,TreeZ.absN_ofN,TreeN.add_one]
      exact TreeN.le_refl _
    · have hstep : -Zₙ (s n)+𝟙 = -Zₙ n := by
        rw [← TreeN.add_one,TreeZ.ofN_add,TreeZ.ofN_one,neg_add,add_assoc,neg_add_cancel,add_zero]
      rw [hn,hstep,TreeZ.absN_neg,TreeZ.absN_ofN,TreeZ.absN_neg,TreeZ.absN_ofN]
      exact TreeN.le_of_lt (TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_succ_self _))

theorem radius_prev (j : TreeZ) : rad (j+ -𝟙) ≤ₚ s (rad j) := by
    have e : j + -𝟙 = -(-j+𝟙) := by rw [neg_add,neg_neg]
    rw [e,TreeZ.absN_neg]
    have h := radius_next (-j)
    rw [TreeZ.absN_neg] at h
    exact h

theorem next_prev (j : TreeZ) : (j+𝟙)+ -𝟙 = j := by rw [add_assoc,add_neg_cancel,add_zero]
theorem prev_next (j : TreeZ) : (j+ -𝟙)+𝟙 = j := by rw [add_assoc,neg_add_cancel,add_zero]

theorem next_prev_address (a : TreeN) : prevAddress (nextAddress a)=a := by
    rw [nextAddress,prevAddress,decode_address,next_prev,address_decode]

theorem prev_next_address (a : TreeN) : nextAddress (prevAddress a)=a := by
    rw [nextAddress,prevAddress,decode_address,prev_next,address_decode]

theorem radius_from_next (j : TreeZ) : rad j ≤ₚ s (rad (j+𝟙)) := by
    have h := radius_prev (j+𝟙)
    rw [next_prev] at h
    exact h

theorem radius_from_prev (j : TreeZ) : rad j ≤ₚ s (rad (j+ -𝟙)) := by
    have h := radius_next (j+ -𝟙)
    rw [prev_next] at h
    exact h

theorem succ_le_succ {a b : TreeN} (h : a ≤ₚ b) : s a ≤ₚ s b :=
    TreeN.PathLE.succ_le _ _ h

theorem radius_step_bound {w n : TreeN} {j : TreeZ} (h : rad j+s n ≤ₚ w) :
        rad j <ₚ w := by
    apply TreeN.lt_of_succ_le
    rw [TreeN.add_succ] at h
    exact TreeN.le_trans (succ_le_succ (TreeN.le_add (rad j) n)) h

theorem cone_prev {w n : TreeN} {j : TreeZ} (h : rad j+s n ≤ₚ w) :
        rad (j+ -𝟙)+n ≤ₚ w := by
    have e := TreeN.add_le_add_right n (radius_prev j)
    rw [TreeN.succ_add,← TreeN.add_succ] at e
    exact TreeN.le_trans e h

theorem cone_next {w n : TreeN} {j : TreeZ} (h : rad j+s n ≤ₚ w) :
        rad (j+𝟙)+n ≤ₚ w := by
    have e := TreeN.add_le_add_right n (radius_next j)
    rw [TreeN.succ_add,← TreeN.add_succ] at e
    exact TreeN.le_trans e h

theorem cone_center {w n : TreeN} {j : TreeZ} (h : rad j+s n ≤ₚ w) :
        rad j+n ≤ₚ w := by
    rw [TreeN.add_succ] at h
    exact TreeN.le_trans (TreeN.le_of_lt (TreeN.lt_succ_self _)) h

def prefixN : TreeN → List TreeN
    | [] => []
    | _::n => n::prefixN n

theorem mem_prefix {i n : TreeN} : i ∈ prefixN n ↔ i <ₚ n := by
    induction n with
    | nil =>
      exact ⟨fun h => False.elim (List.not_mem_nil h),fun h => False.elim (TreeN.not_lt_zero i h)⟩
    | cons c n ih =>
      cases c
      change i ∈ n::prefixN n ↔ i <ₚ s n
      rw [List.mem_cons,ih]
      constructor
      · intro h
        rcases h with e | e
        · rw [e]; exact TreeN.lt_succ_self _
        · exact TreeN.lt_trans e (TreeN.lt_succ_self _)
      · intro h
        exact TreeN.eq_or_lt_of_le (TreeN.le_of_lt_succ h)

theorem nodup_prefix (n : TreeN) : (prefixN n).Nodup := by
    induction n with
    | nil => exact List.Pairwise.nil
    | cons c n ih =>
      rw [prefixN,List.nodup_cons]
      exact ⟨fun h => TreeN.lt_irrefl _ (mem_prefix.mp h),ih⟩

def window : TreeN → List TreeZ
    | [] => [𝟘]
    | _::n => Zₙ (s n)::(window n ++ [-Zₙ (s n)])

theorem mem_window {j : TreeZ} {w : TreeN} : j ∈ window w ↔ rad j ≤ₚ w := by
    induction w with
    | nil =>
      change j ∈ [𝟘] ↔ rad j ≤ₚ o
      rw [List.mem_singleton]
      constructor
      · intro h
        rw [h]
        exact TreeN.le_refl _
      · intro h
        exact radius_zero (TreeN.le_antisymm h (TreeN.zero_le _))
    | cons c w ih =>
      cases c
      change j ∈ Zₙ (s w)::(window w ++ [-Zₙ (s w)]) ↔ rad j ≤ₚ s w
      rw [List.mem_cons,List.mem_append,List.mem_singleton,ih]
      constructor
      · rintro (e|e|e)
        · rw [e,TreeZ.absN_ofN]; exact TreeN.le_refl _
        · exact TreeN.le_trans e (TreeN.le_of_lt (TreeN.lt_succ_self _))
        · rw [e,TreeZ.absN_neg,TreeZ.absN_ofN]; exact TreeN.le_refl _
      · intro h
        rcases TreeN.eq_or_lt_of_le h with e | e
        · have hh := signed_radius j
          rw [e] at hh
          exact hh.imp id Or.inr
        · exact Or.inr (Or.inl (TreeN.le_of_lt_succ e))

theorem member {j : TreeZ} {w : TreeN} (h : rad j ≤ₚ w) : j ∈ window w :=
    mem_window.mpr h

theorem nodup (w : TreeN) : (window w).Nodup := by
    induction w with
    | nil => exact List.nodup_cons.mpr ⟨List.not_mem_nil,List.Pairwise.nil⟩
    | cons c w ih =>
      cases c
      change (Zₙ (s w)::(window w ++ [-Zₙ (s w)])).Nodup
      rw [List.nodup_cons,List.nodup_append]
      refine ⟨?_,ih,?_,?_⟩
      · intro e
        rw [List.mem_append,List.mem_singleton] at e
        rcases e with e | e
        · have h := mem_window.mp e
          rw [TreeZ.absN_ofN] at h
          exact TreeN.not_lt_of_le h (TreeN.lt_succ_self _)
        · have h := congrArg TreeZ.pos e
          change s w=o at h
          exact nomatch h
      · exact List.nodup_cons.mpr ⟨List.not_mem_nil,List.Pairwise.nil⟩
      · intro a ha b hb e
        rw [List.mem_singleton] at hb
        rw [hb] at e
        have h := mem_window.mp ha
        rw [e,TreeZ.absN_neg,TreeZ.absN_ofN] at h
        exact TreeN.not_lt_of_le h (TreeN.lt_succ_self _)

def radiusPath (a : TreeN) : TreeN := rad (decode a)
def windowPaths (w : TreeN) : List TreeN := (window w).map address

theorem radiusPath_address (j : TreeZ) : radiusPath (address j)=rad j := by
    rw [radiusPath,decode_address]

theorem windowPaths_member {a w : TreeN} : a ∈ windowPaths w ↔ radiusPath a ≤ₚ w := by
    unfold windowPaths
    rw [List.mem_map]
    constructor
    · rintro ⟨j,hj,he⟩
      rw [← he,radiusPath_address]
      exact mem_window.mp hj
    · intro h
      exact ⟨decode a,mem_window.mpr h,address_decode a⟩

theorem windowPaths_nodup (w : TreeN) : (windowPaths w).Nodup := by
    unfold windowPaths List.Nodup
    rw [List.pairwise_map]
    exact List.Pairwise.imp (fun h e => h (address_inj e)) (nodup w)

end CNNA.TreeCellCoordinates
