# Dot: unabhängiger Hostlauf D2Arc / D2Mesh / D2Final

## Eingaben

- Native Basis `7ccf5859b9118ec7fc5062f8edfaf0f2dbb3069b` (Tree `21c9d4159700154d283fc32ce5dd49a4f08b0123`); lokaler Prüfcheckout `d78726ea42cc091791aaee126b2063b10414bc37`. Erneute SHA256-Kontrolle aller 1293 transitiven nativen Quellen und OLean-Artefakte der fünf direkten nativen Imports, keine geänderten relevanten Quellpfade und keine Änderung der Toolchain/Lake-Konfiguration zwischen Pin und Checkout. Vorhandene Abhängigkeiten übernommen, nicht alle 1293 neu gebaut.
- Dots sechs Winkeldateien aus `24195baaf8aee118a19088ed82b00890af313f87` bytegleich mit dem vorherigen lokalen Quellstand; jetzt alle sechs separat frisch gebaut und per Kernel wiederholt.
- `D2Scale`, `D2Relative`, `D2Tangent` aus `d2563a0ed526aae4f7b825c9b3f02daffb65a7d7`; `D2Arc` und `D2ArcCost` aus `8701f7df5dcd8ec3b911049ebb0408b7bb7d87bc`; diese fünf bytegleich in `a1a146a6f22f99304edc8101055ea0f825b75c52`. Letztere Revision liefert zusätzlich `D2Power`, `D2Mesh`, `D2Final`. Alle Originaldateien in `src/`.
- Lean 4.35.0, Compilercommit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, getrenntes Moduloutput-Verzeichnis mit `-j1 -DwarningAsError=true`, `leanchecker` je Ziel. Keine Linterabschaltung; vorhandene Heartbeat-Anhebungen der Originalquellen unverändert.

## Originalstand: nicht vollständig bestanden

| Modul | Build / Kernel | Bemerkung |
|---|---|---|
| AnglePair, AngleGlobal, AngleDyadic, AngleNames, AngleRefinement, AngleLimit | 6/6 PASS | Original |
| D2Scale, D2Relative, D2Tangent | 3/3 PASS | Original |
| D2Arc | PASS | Original |
| D2ArcCost | FAIL / nicht erreichbar | unqualifiziertes `back` ist zugleich `CNNA.JointStep.back` und `CNNA.SeriesD2Relative.back`, Originalzeilen 48, 51, 52. |
| D2Power | FAIL / nicht erreichbar | `rw` sieht die Ziele in nicht β-reduzierten Lambda-Anwendungen nicht, Originalzeilen 57, 129. |
| D2Mesh | FAIL / nicht erreichbar | `unfold ... energy ...` mehrdeutig (`CNNA.SeriesD2Arc.energy`, `LocalStar.energy`), selbst nach separat repariertem Import `D2Power`; Originalzeile 106. |
| D2Final | PASS | Originaldatei, aber erst nach den separat reparierten Importen; kein PASS der ursprünglichen gesamten Kette. |

## Getrennte minimale Hostreparatur

Die drei unveränderten, gescheiterten Originalquellen und ihre Ausgabeprotokolle sind erhalten. Patch-Quellen unter `patched/`, Unified-Diffs `D2ArcCost.patch`, `D2Power.patch`, `D2Mesh.patch`. Ausschließlich drei `CNNA.SeriesD2Relative.back`-Qualifikationen in D2ArcCost, zweimal `dsimp only` für β-Reduktion in D2Power, eine `CNNA.SeriesD2Arc.energy`-Qualifikation beim `unfold` in D2Mesh. Keine Aussage, Annahme oder Rechenregel geändert. Alle drei gepatchten Dateien frisch Build und Kernel Exit 0, danach D2Final unverändert Build und Kernel Exit 0. Insgesamt 14/14 Module Build/Kernel PASS **nur im reparierten Hoststand**, keine Annahme/Veröffentlichung der ursprünglichen Revision oder des Patches.

Die Original-Probes `ArcProbe.lean` und `Probemeshproof.lean` erfassen die 29 bzw. 36 Namen; zusätzliche Einzelmodulprobes prüfen sämtliche 303 öffentlichen Namen (198 Dot + 105 ChatGPT). Quellenidentitäts- und Pinned-Hashdaten werden getrennt von den reparierten Quellen aufbewahrt. Inventare der Revision sind unverändert: die alten Quellenhashes in `arc.tsv` und `meshproof.tsv` dürfen nicht als Hashes der Hostpatches ausgegeben werden. Neue Hashes siehe `SHA256SUMS`.

## Mathematischer Geltungsbereich

`D2Arc.limit_exists` konstruiert einen nativen Skalar A aus den dyadischen polygonalen Sehnenquadraten N²|1−w|²; die einengenden Intervalle haben expliziten Cauchy-Modulus. `D2Power.power_bracket` vergleicht die exakte Sehne beliebiger positiver Potenzen mit ihrer skalierten Einzelsehne. Daraus gewinnt `D2Mesh.polygon_error` für alle positiven nativen N die endliche Fehlerabschätzung, nicht nur dyadisch. Unabhängige rationale Zusatzproben: 6510 Potenzfälle (N=0..30) und 46 Halbierungsfälle mit den geforderten nichtnegativen Realteilen bestanden; sie sind keine Beweisvoraussetzung.

D2Finals `attained_limit` konstruiert aus dem **explizit vorgegebenen Richtungszweig** und einem benannten Einheits-Endkoordinatenpaar eine Folge tatsächlich optimaler gleichmäßiger Drehungen für sämtliche positiven Schrittzahlen der gegebenen Schedule. Die beiden Zeitvoraussetzungen sind hτ=1 und `scaledTime b (n b) → τ`; dann relative Kosten → 16⁻¹(64τ + hA), tatsächliche Inlet-Kosten zusätzlich multipliziert mit |x|². Der native Beweis braucht nicht mehr die Konvergenz eines extern vorgegebenen `N·Im w` zu einem Winkel. Die analytische Identifikation A=θ² für θ im standardisierten Bogenmaß (insbesondere Bezug von A zu `normalizedAngle` und π) bleibt eine separate Aufgabe. Kein Anspruch auf ungerichtete Wurzelwahl oder eine unabhängig angenommene physische Zeitskala.

Keine GitHub-Schreiboperationen und keine produktiven Ref-/Katalogänderungen durch diesen Hostlauf.

**Profilresultat:** 303/303 #check/#print axioms Exit 0 im reparierten Hoststand: 212 propext+Quot.sound, 81 Quot.sound, 10 axiomfrei. Die zwei Originalprobes (29 bzw. 36 Namen) ebenfalls unabhängig Exit 0.
