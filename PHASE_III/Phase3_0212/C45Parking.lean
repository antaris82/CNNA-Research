import Phase3_0212.C45Sweep
-- CL-45 (claim cbff6d08cd9541f3ade81ae76e726d0d): accepted candidate C45Parking.lean, body verbatim (intra-candidate import renamed to the integrated module name).

open ListOps CSR CRing TField TreeR
namespace LocalStar.Rootless

local notation "W" => R248Word TreeN.zero
local notation "N" => OmegaNode TreeN.zero
local notation "ℓ" => LocalStar.countL
local notation "c₀" => p3daBinaryChild
local notation "c₁" => cnnaBinaryOne

def c45Gap : TreeN → TreeN → TreeN
  | [],d => d
  | _::_,[] => []
  | _::s,_::d => c45Gap s d

theorem c45_gap_exact {s d : TreeN} (h : TreeN.PathLE s d) : s + c45Gap s d = d := by
  induction h with
  | zero_le d => rfl
  | succ_le c e h ih =>
    cases c
    cases e
    exact congrArg TreeN.succ ih

def c45Zeros : TreeN → W
  | [] => []
  | _::n => c₀::c45Zeros n

theorem c45_zeros_count (n : TreeN) : ℓ (c45Zeros n) = n := by
  induction n with
  | nil => rfl
  | cons c n ih => cases c; exact congrArg TreeN.succ ih

def c45Pad (D : TreeN) (v : W) : W := c45Zeros (c45Gap (ℓ v) D)
def c45Branch (D : TreeN) (v : W) (b : Bool) : W := ffBelow (appL (c45Pad D v) v) b
def c45Ext (D : TreeN) (v : W) (b : Bool) : W := c₀ :: ffBelow (c45Pad D v) b
def c45Park (D : TreeN) (v : W) (b : Bool) : W := appL (c45Ext D v b) v

theorem c45_park_cons (D : TreeN) (v : W) (b : Bool) :
    c45Park D v b = c₀ :: c45Branch D v b := by cases b <;> rfl

theorem c45_branch_depth (D : TreeN) (v : W) (b : Bool) (h : TreeN.PathLE (ℓ v) D) :
    ℓ (c45Branch D v b) = TreeN.succ D := by
  change TreeN.succ (ℓ (appL (c45Pad D v) v)) = _
  rw [LocalStar.countL_appL,c45Pad,c45_zeros_count,TreeN.add_comm,c45_gap_exact h]

theorem c45_park_depth (D : TreeN) (v : W) (b : Bool) (h : TreeN.PathLE (ℓ v) D) :
    ℓ (c45Park D v b) = D + TreeN.two := by
  rw [c45_park_cons]
  change TreeN.succ (ℓ (c45Branch D v b)) = _
  rw [c45_branch_depth D v b h]
  change TreeN.succ (TreeN.succ D) = D + (TreeN.one + TreeN.one)
  rw [← TreeN.add_assoc,TreeN.add_one,TreeN.add_one]

theorem c45_branch_suffix (D : TreeN) (v : W) (b : Bool) : c45Suffix v (c45Branch D v b) :=
  ⟨ffBelow (c45Pad D v) b,by cases b <;> rfl⟩

theorem c45_park_suffix (D : TreeN) (v : W) (b : Bool) : c45Suffix v (c45Park D v b) :=
  ⟨c45Ext D v b,rfl⟩

theorem c45_branch_incomp (o : N) (D : TreeN) {x y : W} {a b : Bool} (h : ffIncomparable x y) :
    ffIncomparable (c45Branch D x a) (c45Branch D y b) :=
  c45_incomp_extend o h (c45_branch_suffix D x a) (c45_branch_suffix D y b)

theorem c45_marker_ne : c₀ ≠ c₁ := by
  intro h
  exact nomatch congrArg Child.idx h

theorem c45_branch_cross (D : TreeN) (x y : W) (a b : Bool)
    (hx : TreeN.PathLE (ℓ x) D) (hy : TreeN.PathLE (ℓ y) D) (hab : a ≠ b) :
    ffIncomparable (c45Branch D x a) (c45Branch D y b) := by
  apply c45_incomp_eqdepth ((c45_branch_depth D x a hx).trans (c45_branch_depth D y b hy).symm)
  intro h
  cases a <;> cases b
  · exact hab rfl
  · exact c45_marker_ne (List.cons.inj h).1
  · exact c45_marker_ne (List.cons.inj h).1.symm
  · exact hab rfl

theorem c45_ext_bound (D : TreeN) (v : W) (b : Bool) (h : TreeN.PathLE (ℓ v) D) :
    TreeN.PathLE (ℓ (c45Ext D v b)) (D + TreeN.two) := by
  have he := c45_park_depth D v b h
  rw [c45Park,LocalStar.countL_appL] at he
  rw [← he]
  exact TreeN.le_add _ _

theorem c45_park_quiet (o : N) (D : TreeN) {x y station : W} {a b : Bool}
    (hx : TreeN.PathLE (ℓ x) D) (hy : TreeN.PathLE (ℓ y) D)
    (disj : ffIncomparable (c45Branch D y b) (c45Branch D x a))
    (hs : c45Suffix station (c45Park D x a))
    (ht : TreeN.PathLT (ℓ station) (ℓ (c45Park D x a))) :
    c45Quiet (c45Park D y b) station := by
  rcases TreeN.le_or_lt (ℓ station) D with h | h
  · exact Or.inr (by rw [c45_park_depth D y b hy]; exact TreeN.add_le_add_right _ h)
  · have hb := c45_branch_depth D x a hx
    rw [c45_park_cons] at ht
    change TreeN.PathLT (ℓ station) (TreeN.succ (ℓ (c45Branch D x a))) at ht
    have hu := TreeN.le_of_lt_succ ht
    have hl : TreeN.PathLE (ℓ (c45Branch D x a)) (ℓ station) := by
      rw [hb]
      exact TreeN.succ_le_of_lt h
    have he := TreeN.le_antisymm hu hl
    have ha : c45Suffix (c45Branch D x a) (c45Park D x a) :=
      ⟨[c₀],c45_park_cons D x a⟩
    have hd : c45Suffix (c45Branch D y b) (c45Park D y b) :=
      ⟨[c₀],c45_park_cons D y b⟩
    rcases c45_suffix_laminar o hs ha with hs' | hs'
    · have eq := c45_suffix_eq_of_depth hs' he
      rw [eq]
      exact Or.inl (c45_incomp_extend o disj hd (c45_suffix_refl _))
    · have eq := c45_suffix_eq_of_depth hs' he.symm
      rw [← eq]
      exact Or.inl (c45_incomp_extend o disj hd (c45_suffix_refl _))


structure C45Split where
  left : W
  right : W
  anchor : W

def c45Split : W → W → C45Split
  | c::xs,d::ys =>
    if c::xs = d::ys then ⟨[],[],c::xs⟩ else
      let r := c45Split xs ys
      ⟨c::r.left,d::r.right,r.anchor⟩
  | xs,ys => ⟨xs,ys,[]⟩

theorem c45_split_exact (x y : W) :
    let s := c45Split x y
    appL s.left s.anchor = x ∧ appL s.right s.anchor = y := by
  induction x generalizing y with
  | nil => exact ⟨rfl,appL_nil y⟩
  | cons c x ih =>
    cases y with
    | nil => exact ⟨appL_nil _,rfl⟩
    | cons d y =>
      rw [c45Split]
      by_cases h : c::x = d::y
      · rw [ite_eq_left h]
        exact ⟨rfl,h⟩
      · rw [ite_eq_right h]
        exact ⟨congrArg (List.cons c) (ih y).1,congrArg (List.cons d) (ih y).2⟩

theorem c45_split_turn (x y : W) (h : ℓ x = ℓ y) :
    let s := c45Split x y
    (s.left = [] ∧ s.right = []) ∨
      ∃ (a b : Child (r248Arity TreeN.zero)) (p q : W),
        s.left = appL p [a] ∧ s.right = appL q [b] ∧ a ≠ b := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => exact Or.inl ⟨rfl,rfl⟩
    | cons d y => cases h
  | cons c x ih =>
    cases y with
    | nil => cases h
    | cons d y =>
      rw [c45Split]
      by_cases h' : c::x = d::y
      · rw [ite_eq_left h']
        exact Or.inl ⟨rfl,rfl⟩
      · rw [ite_eq_right h']
        have hh : ℓ x = ℓ y := TreeN.succ_injective h
        rcases ih y hh with ⟨hl,hr⟩ | ⟨a,b,p,q,ha,hb,hn⟩
        · have e := c45_split_exact x y
          have e₁ : (c45Split x y).anchor = x := by have hh := e.1; rw [hl] at hh; exact hh
          have e₂ : (c45Split x y).anchor = y := by have hh := e.2; rw [hr] at hh; exact hh
          have hcd : c ≠ d := fun hcd => h' (hcd ▸ congrArg (List.cons c) (e₁.symm.trans e₂))
          refine Or.inr ⟨c,d,[],[],?_,?_,hcd⟩
          · exact congrArg (List.cons c) hl
          · exact congrArg (List.cons d) hr
        · exact Or.inr ⟨a,b,c::p,d::q,congrArg (List.cons c) ha,congrArg (List.cons d) hb,hn⟩

def c45MiddleSplit (D : TreeN) (x y : W) : C45Split :=
  c45Split (c45Park D x false) (c45Park D y true)


theorem c45_middle_turn (D : TreeN) (x y : W)
    (hx : TreeN.PathLE (ℓ x) D) (hy : TreeN.PathLE (ℓ y) D) :
    let s := c45MiddleSplit D x y
    ∃ (a b : Child (r248Arity TreeN.zero)) (p q : W),
      s.left = appL p [a] ∧ s.right = appL q [b] ∧ a ≠ b := by
  let s := c45MiddleSplit D x y
  have hh := (c45_park_depth D x false hx).trans (c45_park_depth D y true hy).symm
  have he := c45_split_exact (c45Park D x false) (c45Park D y true)
  change appL s.left s.anchor = c45Park D x false ∧ appL s.right s.anchor = c45Park D y true at he
  rcases c45_split_turn (c45Park D x false) (c45Park D y true) hh with ⟨hl,hr⟩ | h
  · change s.left = [] at hl
    change s.right = [] at hr
    rw [hl,hr] at he
    have ep : c45Park D x false = c45Park D y true := he.1.symm.trans he.2
    have hne := c45_branch_cross D x y false true hx hy (by decide)
    have hc := List.cons.inj ((c45_park_cons D x false).symm.trans (ep.trans (c45_park_cons D y true)))
    have hn : c45Branch D x false = c45Branch D y true := hc.2
    exact (hne.1 ⟨[],hn⟩).elim
  · exact h

def c45Middle (D : TreeN) (x y : W) : List FFHop :=
  let s := c45MiddleSplit D x y
  c45Up s.left s.anchor ++ c45Down s.right s.anchor

theorem c45_middle_trail (D : TreeN) (x y : W) :
    C45Trail (c45Park D x false) (c45Park D y true) (c45Middle D x y) := by
  let s := c45MiddleSplit D x y
  have he := c45_split_exact (c45Park D x false) (c45Park D y true)
  change appL s.left s.anchor = c45Park D x false ∧ appL s.right s.anchor = c45Park D y true at he
  have hh := c45_trail_append (c45_up_trail s.left s.anchor) (c45_down_trail s.right s.anchor)
  rw [he.1,he.2] at hh
  exact hh

theorem c45_middle_station (D : TreeN) (x y : W) {m : FFHop} (h : m ∈ c45Middle D x y) :
    (c45Suffix m.station (c45Park D x false) ∧ TreeN.PathLT (ℓ m.station) (ℓ (c45Park D x false))) ∨
    (c45Suffix m.station (c45Park D y true) ∧ TreeN.PathLT (ℓ m.station) (ℓ (c45Park D y true))) := by
  let s := c45MiddleSplit D x y
  have he := c45_split_exact (c45Park D x false) (c45Park D y true)
  change appL s.left s.anchor = c45Park D x false ∧ appL s.right s.anchor = c45Park D y true at he
  change m ∈ c45Up s.left s.anchor ++ c45Down s.right s.anchor at h
  rcases List.mem_append.mp h with h | h
  · have hs := (c45_up_station h).2
    rw [he.1] at hs
    exact Or.inl hs
  · have hs := (c45_down_station h).2
    rw [he.2] at hs
    exact Or.inr hs

theorem c45_middle_bound (D : TreeN) (x y : W)
    (hx : TreeN.PathLE (ℓ x) D) (hy : TreeN.PathLE (ℓ y) D) :
    TreeN.PathLE (ℓ (c45Middle D x y)) ((D + TreeN.two) + (D + TreeN.two)) := by
  let s := c45MiddleSplit D x y
  have he := c45_split_exact (c45Park D x false) (c45Park D y true)
  change appL s.left s.anchor = c45Park D x false ∧ appL s.right s.anchor = c45Park D y true at he
  have hl : TreeN.PathLE (ℓ s.left) (D + TreeN.two) := by
    rw [← c45_park_depth D x false hx,← he.1,LocalStar.countL_appL]
    exact TreeN.le_add _ _
  have hr : TreeN.PathLE (ℓ s.right) (D + TreeN.two) := by
    rw [← c45_park_depth D y true hy,← he.2,LocalStar.countL_appL]
    exact TreeN.le_add _ _
  change TreeN.PathLE (ℓ (c45Up s.left s.anchor ++ c45Down s.right s.anchor)) _
  rw [p3ps_count_append,c45_up_count,c45_down_count]
  exact TreeN.le_trans (TreeN.add_le_add_right _ hl) (TreeN.add_le_add_left _ hr)


theorem c45_reflections_per_hop :
    ℓ CNNAExterior.descent =
      let t := TreeN.succ TreeN.two
      t+t+t+t+t := rfl

section
variable {ι : Type} [DecidableEq ι]

def c45MoveList (D : TreeN) (src dst : ι → W) (ls : List ι) : List (ι × FFHop) :=
  (c45Sweep (fun i => c45Down (c45Ext D (src i) false) (src i)) ls ++
   c45Sweep (fun i => c45Middle D (src i) (dst i)) ls) ++
   c45Sweep (fun i => c45Up (c45Ext D (dst i) true) (dst i)) ls

theorem c45_move_safe (o : N) (D : TreeN) (src dst : ι → W) (ls : List ι)
    (nd : ls.Nodup) (complete : ∀ i, i ∈ ls)
    (bs : ∀ i, TreeN.PathLE (ℓ (src i)) D) (bt : ∀ i, TreeN.PathLE (ℓ (dst i)) D)
    (sa : ∀ i j, j ≠ i → ffIncomparable (src j) (src i))
    (ta : ∀ i j, j ≠ i → ffIncomparable (dst j) (dst i)) :
    FFRouteSafe src (c45MoveList D src dst ls) ∧ ffRouteFinal src (c45MoveList D src dst ls) = dst := by
  let src' := fun i => c45Park D (src i) false
  let dst' := fun i => c45Park D (dst i) true
  obtain ⟨hs,es⟩ := c45_sweep_complete src src'
    (fun i => c45Down (c45Ext D (src i) false) (src i)) ls nd complete (fun i => c45_down_trail _ _)
    (by
      intro i j ne m hm
      have h := (c45_down_station hm).1
      exact ⟨Or.inl (c45_incomp_extend o (sa i j ne) (c45_suffix_refl _) h),
        Or.inl (c45_incomp_extend o (sa i j ne) (c45_park_suffix _ _ _) h)⟩)
  obtain ⟨hm,em⟩ := c45_sweep_complete src' dst'
    (fun i => c45Middle D (src i) (dst i)) ls nd complete (fun i => c45_middle_trail _ _ _)
    (by
      intro i j ne m h
      rcases c45_middle_station D (src i) (dst i) h with ⟨hs,ht⟩ | ⟨hs,ht⟩
      · exact ⟨c45_park_quiet o D (bs i) (bs j) (c45_branch_incomp o D (sa i j ne)) hs ht,
          c45_park_quiet o D (bs i) (bt j) (c45_branch_cross D _ _ true false (bt j) (bs i) (by decide)) hs ht⟩
      · exact ⟨c45_park_quiet o D (bt i) (bs j) (c45_branch_cross D _ _ false true (bs j) (bt i) (by decide)) hs ht,
          c45_park_quiet o D (bt i) (bt j) (c45_branch_incomp o D (ta i j ne)) hs ht⟩)
  obtain ⟨ht,et⟩ := c45_sweep_complete dst' dst
    (fun i => c45Up (c45Ext D (dst i) true) (dst i)) ls nd complete (fun i => c45_up_trail _ _)
    (by
      intro i j ne m hm
      have h := (c45_up_station hm).1
      exact ⟨Or.inl (c45_incomp_extend o (ta i j ne) (c45_park_suffix _ _ _) h),
        Or.inl (c45_incomp_extend o (ta i j ne) (c45_suffix_refl _) h)⟩)
  unfold c45MoveList
  have hs' := c45_safe_append hs (es.symm ▸ hm)
  have he := (c45_final_append src _ _).trans (by rw [es,em])
  exact ⟨c45_safe_append hs' (he.symm ▸ ht), (c45_final_append src _ _).trans (by rw [he,et])⟩

def c45Cost (D : TreeN) : TreeN :=
  let k := D + TreeN.two
  k + (k+k) + k


theorem c45_ext_count (D : TreeN) (v : W) (b : Bool) (h : TreeN.PathLE (ℓ v) D) :
    ℓ (c45Ext D v b) + ℓ v = D + TreeN.two := by
  have he := c45_park_depth D v b h
  rw [c45Park,LocalStar.countL_appL] at he
  exact he

omit [DecidableEq ι] in
theorem c45_move_count_by_phase (D : TreeN) (src dst : ι → W) (ls : List ι)
    (bs : ∀ i, TreeN.PathLE (ℓ (src i)) D) (bt : ∀ i, TreeN.PathLE (ℓ (dst i)) D)
    (s t : TreeN)
    (hs' : ∀ i, TreeN.PathLE (ℓ (c45Ext D (src i) false)) s)
    (ht' : ∀ i, TreeN.PathLE (ℓ (c45Ext D (dst i) true)) t) :
    TreeN.PathLE (ℓ (c45MoveList D src dst ls))
      (ℓ ls * (s + ((D + TreeN.two) + (D + TreeN.two)) + t)) := by
  let k := D + TreeN.two
  have hs := c45_sweep_bound (fun i => c45Down (c45Ext D (src i) false) (src i)) ls s
    (fun i => (c45_down_count _ _).symm ▸ hs' i)
  have hm := c45_sweep_bound (fun i => c45Middle D (src i) (dst i)) ls (k+k)
    (fun i => c45_middle_bound D (src i) (dst i) (bs i) (bt i))
  have ht := c45_sweep_bound (fun i => c45Up (c45Ext D (dst i) true) (dst i)) ls t
    (fun i => (c45_up_count _ _).symm ▸ ht' i)
  unfold c45MoveList
  rw [p3ps_count_append,p3ps_count_append,TreeN.left_distrib,TreeN.left_distrib]
  exact TreeN.le_trans (TreeN.add_le_add_right _ (TreeN.le_trans
    (TreeN.add_le_add_right _ hs) (TreeN.add_le_add_left _ hm))) (TreeN.add_le_add_left _ ht)

omit [DecidableEq ι] in
theorem c45_move_count (D : TreeN) (src dst : ι → W) (ls : List ι)
    (bs : ∀ i, TreeN.PathLE (ℓ (src i)) D) (bt : ∀ i, TreeN.PathLE (ℓ (dst i)) D) :
    TreeN.PathLE (ℓ (c45MoveList D src dst ls)) (ℓ ls * c45Cost D) :=
  c45_move_count_by_phase D src dst ls bs bt _ _
    (fun i => c45_ext_bound D (src i) false (bs i))
    (fun i => c45_ext_bound D (dst i) true (bt i))

def c45PacketCuts (o : N) (D : TreeN) (src dst : ι → W) (ls : List ι) : List OmegaHaarAnchorIndex :=
  ffCompileExact o src (c45MoveList D src dst ls) ls

theorem c45_packet_count (o : N) (D : TreeN) (src dst : ι → W) (ls : List ι)
    (bs : ∀ i, TreeN.PathLE (ℓ (src i)) D) (bt : ∀ i, TreeN.PathLE (ℓ (dst i)) D) :
    TreeN.PathLE (ℓ (c45PacketCuts o D src dst ls))
      ((ℓ ls * c45Cost D) * ℓ CNNAExterior.descent + ℓ ls * TreeN.two) := by
  refine TreeN.le_trans (ff_compile_exact_count o _ _ _) (TreeN.add_le_add_right _ ?_)
  rw [TreeN.mul_comm (ℓ (c45MoveList D src dst ls)),TreeN.mul_comm (ℓ ls * c45Cost D)]
  exact TreeN.mul_le_mul_left _ (c45_move_count D src dst ls bs bt)

theorem c45_packet_exact (p o : N) (D : TreeN) (src dst : ι → W) (ls : List ι)
    (nd : ls.Nodup) (complete : ∀ i, i ∈ ls)
    (bs : ∀ i, TreeN.PathLE (ℓ (src i)) D) (bt : ∀ i, TreeN.PathLE (ℓ (dst i)) D)
    (sa : ∀ i j, j ≠ i → ffIncomparable (src j) (src i))
    (ta : ∀ i j, j ≠ i → ffIncomparable (dst j) (dst i))
    (rows : List (ι × TreeR QStar)) :
    p3exRunCuts p (c45PacketCuts o D src dst ls)
      (ffCombination p rows (fun i => ffModeAt p o (src i))) =
      ffCombination p rows (fun i => ffModeAt p o (dst i)) := by
  obtain ⟨h,e⟩ := c45_move_safe o D src dst ls nd complete bs bt sa ta
  have ts : ls.Pairwise (fun i j => ffIncomparable (dst i) (dst j)) :=
    nd.imp (fun ne => ta _ _ ne)
  have te : ls.Pairwise (fun i j => ffIncomparable
      (ffRouteFinal src (c45MoveList D src dst ls) i)
      (ffRouteFinal src (c45MoveList D src dst ls) j)) := by rw [e]; exact ts
  have hc := ff_compile_calculated p o src _ h ls te rows (fun t _ => complete t.1)
  rw [e] at hc
  exact hc

end

end LocalStar.Rootless

