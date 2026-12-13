import Phase3_0095.WaveChartBridge
open LocalStar.Rootless
private theorem z1 : ¬ (TreeN.zero = TreeN.one) := fun h => by cases h
private theorem z2 : ¬ (TreeN.zero = TreeN.two) := fun h => by cases h
private theorem o2 : ¬ (TreeN.one = TreeN.two) := fun h => by cases h
def p3cwHostContext : CNNAWaveTransportContext where
  p := OmegaNode.spine TreeZ.zeroZ
  v := OmegaNode.spine TreeZ.zeroZ
  c := TreeN.zero
  d := TreeN.zero
  cs := [TreeN.zero, TreeN.one]
  ds := [TreeN.zero, TreeN.one, TreeN.two]
  es := [TreeN.zero, TreeN.one]
  hc := ⟨fun h => h.elim z1 False.elim, fun h => h, trivial⟩
  hd := ⟨fun h => h.elim z1 (fun h => h.elim z2 False.elim), fun h => h.elim o2 False.elim, fun h => h, trivial⟩
  he := ⟨fun h => h.elim z1 False.elim, fun h => h, trivial⟩
  hv := Or.inl rfl
  hm := Or.inl rfl
  h2 := rfl
  h3 := rfl
  h2' := rfl
#print axioms p3cwHostContext
