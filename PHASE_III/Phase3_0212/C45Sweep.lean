import Phase3_0212.C45Trail
-- CL-45 (claim cbff6d08cd9541f3ade81ae76e726d0d): accepted candidate C45Sweep.lean, body verbatim (intra-candidate import renamed to the integrated module name).

open ListOps

namespace LocalStar.Rootless

local notation "W" => R248Word TreeN.zero
local notation "ℓ" => LocalStar.countL

def c45Quiet (w v : W) : Prop :=
  ffIncomparable w v ∨ TreeN.PathLE (ℓ v + TreeN.two) (ℓ w)

theorem c45_hop_to_suffix (m : FFHop) : c45Suffix m.station m.to := by
  obtain ⟨v,b,u⟩ := m
  cases u
  · cases b
    · exact ⟨[p3daBinaryChild],rfl⟩
    · exact ⟨[cnnaBinaryOne],rfl⟩
  · exact c45_suffix_refl v

theorem c45_hop_to_shallow (m : FFHop) :
    TreeN.PathLT (ℓ m.to) (ℓ m.station + TreeN.two) := by
  obtain ⟨v,b,u⟩ := m
  have h : ℓ v + TreeN.two = TreeN.succ (TreeN.succ (ℓ v)) := by
    change ℓ v + (TreeN.one + TreeN.one) = _
    rw [← TreeN.add_assoc,TreeN.add_one,TreeN.add_one]
  cases u
  · change TreeN.PathLT (TreeN.succ (ℓ v)) (ℓ v + TreeN.two)
    rw [h]
    exact TreeN.lt_succ_self _
  · change TreeN.PathLT (ℓ v) (ℓ v + TreeN.two)
    rw [h]
    exact TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_succ_self _)

theorem c45_quiet_prevents_collision (m : FFHop) (w : W) (h : c45Quiet w m.station) :
    w ≠ m.to := by
  intro e
  subst w
  exact h.elim (fun h => h.1 (c45_hop_to_suffix m)) (fun h => TreeN.not_lt_of_le h (c45_hop_to_shallow m))

section
variable {ι : Type} [DecidableEq ι]

theorem c45_next_self (pos : ι → W) (i : ι) (m : FFHop) :
    ffRouteNext pos (i,m) i = m.to := by
  rw [ffRouteNext,ite_eq_left rfl]

theorem c45_next_other (pos : ι → W) {i j : ι} (h : j ≠ i) (m : FFHop) :
    ffRouteNext pos (i,m) j = pos j := by
  rw [ffRouteNext,ite_eq_right h]

theorem c45_tag_trail (pos : ι → W) (i : ι) {x y : W} {ms : List FFHop}
    (h : C45Trail x y ms) (hpos : pos i = x)
    (quiet : ∀ j, j ≠ i → ∀ m ∈ ms, c45Quiet (pos j) m.station) :
    let route := ms.map (fun m => (i,m))
    FFRouteSafe pos route ∧
      ffRouteFinal pos route i = y ∧
      ∀ j, j ≠ i → ffRouteFinal pos route j = pos j := by
  induction h generalizing pos with
  | nil v => exact ⟨FFRouteSafe.nil pos,hpos,fun _ _ => rfl⟩
  | @cons m z ms hh ih =>
    let pos' := ffRouteNext pos (i,m)
    have hq : ∀ j, j ≠ i → ∀ k ∈ ms, c45Quiet (pos' j) k.station := by
      intro j hj k hk
      rw [show pos' j = pos j from c45_next_other pos hj m]
      exact quiet j hj k (List.mem_cons_of_mem _ hk)
    obtain ⟨rs,ra,rb⟩ := ih pos' (c45_next_self pos i m) hq
    refine ⟨FFRouteSafe.cons pos (i,m) _ hpos
      (fun j hj => quiet j hj m (List.mem_cons_self ..)) rs,ra,?_⟩
    intro j hj
    exact (rb j hj).trans (c45_next_other pos hj m)

theorem c45_final_append (pos : ι → W) (xs ys : List (ι × FFHop)) :
    ffRouteFinal pos (xs++ys) = ffRouteFinal (ffRouteFinal pos xs) ys := by
  rw [ffRouteFinal,List.foldl_append]
  rfl

theorem c45_safe_append {pos : ι → W} {xs ys : List (ι × FFHop)}
    (h : FFRouteSafe pos xs) (g : FFRouteSafe (ffRouteFinal pos xs) ys) :
    FFRouteSafe pos (xs++ys) := by
  induction h with
  | nil pos => exact g
  | cons pos m ms ha hq hs ih => exact FFRouteSafe.cons pos m (ms++ys) ha hq (ih g)

def c45Sweep (paths : ι → List FFHop) : List ι → List (ι × FFHop)
  | [] => []
  | i::is => (paths i).map (fun h => (i,h)) ++ c45Sweep paths is

theorem c45_sweep (src dst : ι → W) (paths : ι → List FFHop) (ls : List ι)
    (hnd : ls.Nodup) (pos : ι → W)
    (unfinished : ∀ i, i ∈ ls → pos i = src i)
    (finished : ∀ i, i ∉ ls → pos i = dst i)
    (trail : ∀ i, C45Trail (src i) (dst i) (paths i))
    (quiet : ∀ i j, j ≠ i → ∀ m ∈ paths i,
      c45Quiet (src j) m.station ∧ c45Quiet (dst j) m.station) :
    FFRouteSafe pos (c45Sweep paths ls) ∧ ffRouteFinal pos (c45Sweep paths ls) = dst := by
  induction ls generalizing pos with
  | nil =>
    exact ⟨FFRouteSafe.nil pos,funext (fun j => finished j List.not_mem_nil)⟩
  | cons i ls ih =>
    obtain ⟨hin,hndt⟩ := List.nodup_cons.mp hnd
    let stage := (paths i).map (fun m => (i,m))
    let pos' := ffRouteFinal pos stage
    have q : ∀ j, j ≠ i → ∀ m ∈ paths i, c45Quiet (pos j) m.station := by
      intro j hj m hm
      by_cases hjm : j ∈ i::ls
      · rw [unfinished j hjm]
        exact (quiet i j hj m hm).1
      · rw [finished j hjm]
        exact (quiet i j hj m hm).2
    obtain ⟨hs,hi,hj⟩ := c45_tag_trail pos i (trail i) (unfinished i (List.mem_cons_self ..)) q
    have hu : ∀ j, j ∈ ls → pos' j = src j := by
      intro j hjm
      have ne : j ≠ i := fun e => hin (e ▸ hjm)
      exact (hj j ne).trans (unfinished j (List.mem_cons_of_mem _ hjm))
    have hf : ∀ j, j ∉ ls → pos' j = dst j := by
      intro j hjm
      by_cases he : j = i
      · subst j
        exact hi
      · have ho : j ∉ i::ls := fun h => (List.mem_cons.mp h).elim he hjm
        exact (hj j he).trans (finished j ho)
    obtain ⟨ht,he⟩ := ih hndt pos' hu hf
    exact ⟨c45_safe_append hs ht,(c45_final_append pos stage _).trans he⟩

theorem c45_sweep_complete (src dst : ι → W) (paths : ι → List FFHop) (ls : List ι)
    (hnd : ls.Nodup) (complete : ∀ i, i ∈ ls)
    (trail : ∀ i, C45Trail (src i) (dst i) (paths i))
    (quiet : ∀ i j, j ≠ i → ∀ m ∈ paths i,
      c45Quiet (src j) m.station ∧ c45Quiet (dst j) m.station) :
    FFRouteSafe src (c45Sweep paths ls) ∧ ffRouteFinal src (c45Sweep paths ls) = dst :=
  c45_sweep src dst paths ls hnd src (fun _ _ => rfl)
    (fun i h => (h (complete i)).elim) trail quiet

theorem c45_count_map {α β : Type} (f : α → β) (ls : List α) :
    ℓ (ls.map f) = ℓ ls := by
  induction ls with
  | nil => rfl
  | cons h t ih => exact congrArg TreeN.succ ih

omit [DecidableEq ι] in
theorem c45_sweep_bound (paths : ι → List FFHop) (ls : List ι) (k : TreeN)
    (h : ∀ i, TreeN.PathLE (ℓ (paths i)) k) :
    TreeN.PathLE (ℓ (c45Sweep paths ls)) (ℓ ls * k) := by
  induction ls with
  | nil => exact TreeN.zero_le _
  | cons i ls ih =>
    rw [c45Sweep,p3ps_count_append,c45_count_map]
    change TreeN.PathLE (ℓ (paths i) + ℓ (c45Sweep paths ls)) (k + ℓ ls * k)
    exact TreeN.le_trans (TreeN.add_le_add_right _ (h i)) (TreeN.add_le_add_left _ ih)

end

end LocalStar.Rootless

