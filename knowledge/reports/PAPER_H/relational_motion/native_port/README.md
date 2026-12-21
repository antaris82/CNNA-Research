# Native TreeN-Fassung der Vergleichsstudien

Stand: 21.12.2026. **Unversiegelte native Studien; noch keine unabhängig geprüften oder integrierten Kandidaten.** Die ursprünglichen Dateien FirstEvent.lean und OmegaCell.lean bleiben als historisch gebundene Vergleichsrechnungen mit eingebautem Zahlenträger und unveränderten Prüfdigests erhalten. Für weitere native Arbeit sind die folgenden Fassungen zu verwenden.

| Modul | Thema | Öffentliche Theoreme |
|---|---|---:|
| [FirstEventTreeN](../src/FirstEventTreeN.lean) | native Ledger, Robustheit, Schwellen, Fortschritt, erster Zeitpunkt, LPO/MP | 23 |
| [TreeCellCoordinates](../src/TreeCellCoordinates.lean) | native bilaterale Koordinaten, Pfadkodierung, Fenster, Konus, inverse Nachbarn | 30 |
| [OmegaCellTreeN](../src/OmegaCellTreeN.lean) | native Gatter, Evolution, Paket, Kohärenz, Isometrie, direkte Pfadprofile | 66 |
| [NativePortControls](../src/NativePortControls.lean) | konkrete Kontroll- und Gegenbeispielsätze | 26 |
| **Summe** | 119 Studien- und Hilfssätze plus 26 Kontrollen | **145** |

## Konstruktion

CL-277: Alle Konten, Schwellen, Zeitstufen und Fortschrittsschranken sind `TreeN` aus `TreeNumbers.PathOrder`, also die unären Wurzelpfade der NumberFoundation. Die Ordnung ist `PathLE` bzw. `PathLT`. Addition ist Pfadkonkatenation; Multiplikation, Differenz, Scan und Bool-Präfix sind strukturell rekursiv. Die 23 ursprünglichen öffentlichen Theoremnamen sind vollständig in die native Fassung übertragen. `Ledger.first_event` liefert unter den expliziten Annahmen des ungeraden Budgets und der Fortschrittsbedingung eine erste robuste Stufe mit dauerhaft exklusiver Schwellenanzeige. Die LPO/MP-Sätze quantifizieren über native Pfadfolgen, nicht über die eingebauten natürlichen Zahlen.

CL-291: Die bilaterale Orientierung verwendet die bereits vorhandenen `TreeZ` (normalisierte Differenzen zweier `TreeN`-Pfade). `address` verwendet die bereits vorhandene native Paaradressierung `p3gTwice` und `p3gPairAddress`, nicht eine externe ganzzahlige Fensterarithmetik. `decode_address` und `address_decode` beweisen die gegenseitige Inversion zwischen TreeZ und TreeN. `nextAddress`, `prevAddress` sind inverse Nachbarbewegungen direkt auf TreeN. Alle Fenster und Iterationszahlen sind TreeN; `windowPaths_member` und `windowPaths_nodup` ergeben exakte Pfadfenster. `pathEvolve` und `pathLattice` arbeiten direkt mit `TreeN → C`. Die 64 ursprünglichen Theoremnamen der Zellstudie werden durch `TreeCellCoordinates` und `OmegaCellTreeN` abgedeckt; die früheren zweiseitigen Schranken sind als native Radius-/Fensterbedingungen formuliert. Insbesondere gelten jetzt `path_packet_exact`, `path_coherent` und `path_finite_speed` mit direkten Pfadprofilen. `word_inverse`, `profile_isometry` und `error_energy` erhalten die bisherigen reversiblen endlichen Aussagen.

Die Kodierung ist bijektiv bewiesen, die physikalische Auswahl dieser Zuordnung als ausgezeichnete Nachbarschaft ist nicht hergeleitet. Die endlichen Horizonte ergeben noch keinen überall definierten autonomen unendlichen Ω-Schritt, keine dynamisch hergeleitete Unteilbarkeit der Energie, kein Eigenzeitgesetz und keine physikalische Einzelauswahl. Auch bei nativer Arithmetik bleiben die Voraussetzungen der Ledger- und Gatterkonstruktion explizit.

## Prüfung und Reproduktion

Lean 4.35.0 (eb6cafb7290e8bd5f2937522d8d804f58f02bafc). Autorenseitiger gezielter Build sämtlicher vier Module mit Warnungen als Fehler; zusätzlich wurden SixArm und JointStep aus ihren unveränderten, veröffentlichten Entwurfsquellen neu kompiliert. Der Hostcache der produktiven Abhängigkeiten stammte von f727ba02. Gegen die Forschungsbasis 235c9a07 wurden die produktiven Lean-Quellen, lean-toolchain, lakefile.toml und lake-manifest.json verglichen: keine Änderungen. Kein vollständiger Neubau des gesamten Projekts; der gezielte `leanchecker -v`-Replay der sechs Entwurfsmodule lief mit Exit 0. [Axiomprüfung](axioms.txt): 68 ohne Axiome, 7 nur propext, 10 nur Quot.sound, 60 beide, keine weiteren Axiome. Die neue Studie und die Kontrollen enthalten keine direkten eingebauten Nat-/Int-Typen und kein Classical, Mathlib, sorry, admit, axiom oder native_decide.

[Quellidentitäten](modules.tsv), [Theoremendpunkte](audited_theorems.txt), [Axiomabfragen](AxiomAudit.lean), [Kernel-Replay](leanchecker.txt).

Für eine unabhängige Reproduktion: vollständiger Checkout der produktiven Basis 235c9a07 oder eines nachweislich quellgleichen Stands mit Lean 4.35.0. Baue die in [targets.txt](../targets.txt) benannten Projektziele mit Lake. Verwende ein leeres separates olean-Verzeichnis vorne im Lean-Suchpfad und kompiliere die Module in dieser Reihenfolge: SixArm, JointStep, FirstEventTreeN, TreeCellCoordinates, OmegaCellTreeN, NativePortControls; jeweils `lake env lean -j2 -DwarningAsError=true -R src -o <tmp>/<Modul>.olean src/<Modul>.lean` mit geeigneter absoluter Pfadangabe. Danach mit demselben Lean-Suchpfad `lake env leanchecker -v SixArm JointStep FirstEventTreeN TreeCellCoordinates OmegaCellTreeN NativePortControls` und die Axiomabfragen ausführen. Die nativen Studien sind nicht in den produktiven Lake-Zielen registriert; der Reproduktionslauf ist keine Integration.
