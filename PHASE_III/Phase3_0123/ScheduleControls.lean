import Phase3_0122.SideLayerModulus
import Phase3_0122.WaveReadout

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

theorem p3dtHost_const_schedule (w : List OmegaHaarAnchorIndex) : P3dtSideSchedule (fun _ => w) :=
  fun _ _ _ => ⟨[], (appL_nil w).symm, True.intro, fun _ h => h.elim⟩

theorem p3dtHost_side_base_disjoint (a d : OmegaHaarAnchorIndex) (z z' : TreeZ) (c c' : TreeN)
    (hc : c ≠ TreeN.zero) (hc' : c' ≠ TreeN.zero) (w w' : Word TreeN)
    (ha : a.root = .side z c hc w) (hd : d.root = .side z' c' hc' w') (hz : z ≠ z') :
    R251EdgeDisjoint a d := by
  intro e
  by_cases h : omegaBase e.1 = z
  · exact Or.inr (fun n => p3dt_side_edge_omitted d z' c' hc' w' hd e (fun h' => hz (h.symm.trans h')) n)
  · exact Or.inl (fun n => p3dt_side_edge_omitted a z c hc w ha e h n)

theorem p3dtHost_finite_layer_wave (g : OmegaNode TreeN.zero) (u v : List OmegaHaarAnchorIndex)
    (hu : p3dsLayerDisjoint u) (hv : p3dsLayerDisjoint v) (x : OmegaHaarNamedEnergyCompletion g) :
    omegaHaarCompletion_add g
        (p3dsLayerSum g u (p3dtWaveStep g (p3dsLayerSum g u) (p3dsLayerSum g v)
          (p3dtWaveStep g (p3dsLayerSum g u) (p3dsLayerSum g v) x)))
        (p3dsLayerSum g u x) =
      omegaHaarCompletion_difference g
        (omegaHaarCompletion_scale g omegaRealTwo
          (p3dsLayerSum g u (p3dtWaveStep g (p3dsLayerSum g u) (p3dsLayerSum g v) x)))
        (omegaHaarCompletion_scale g (omegaRealTwo*omegaRealTwo)
          (p3dsLayerSum g u (p3dsLayerSum g v (p3dsLayerSum g u
            (p3dtWaveStep g (p3dsLayerSum g u) (p3dsLayerSum g v) x))))) :=
  p3dt_wave_adjacent_read g (p3dsLayerSum g u) (p3dsLayerSum g v) (p3ds_layer_selfAdjoint g u)
    (p3ds_layer_selfAdjoint g v) (p3ds_layer_idem g u hu) (p3ds_layer_idem g v hv) x

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3dtHost_const_schedule
#print axioms LocalStar.Rootless.p3dtHost_finite_layer_wave
#print axioms LocalStar.Rootless.p3dtHost_side_base_disjoint
