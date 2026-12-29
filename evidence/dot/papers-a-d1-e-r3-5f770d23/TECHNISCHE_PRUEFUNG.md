# Dot – technische Gegenprüfung AΩ, D1, E R3

Prüfcommit `5f770d236cd4eb153b18e69a99b94701edb2424e`, Supplement `e4b806a03df50f9d20ecb75dbc193897f5f66d22`, nativer Quellstand `d78726ea42cc091791aaee126b2063b10414bc37`. Alle 51 Hashes der Manuskript-Prüfdateien stimmen. Vergleich der nativen Produktionsquellen zeigt keine Änderungen zwischen d78726ea und e4b806a0; neue Study-/Supplement-Quellen stammen aus dem exakten Prüfstand.

## Neu ausgeführt

- 1.280 native Abhängigkeiten: Quellen und OLean-Digests mit den früheren, erfolgreichen, exakt quellengebundenen Host-Builds abgeglichen (`native-stock.tsv`). Keine generelle frische Kompilierung dieser 1.280 Abhängigkeiten behauptet. Der erste eigene Aufbau des Cachepfads ließ `public import` aus und meldete eine fehlende OLean-Datei; die Closure wurde korrigiert, bevor der eigentliche neue Replay erneut begann. Kein Fehler der gelieferten Lean-Quellen daraus gefolgert.
- Das unveränderte `replay.py` des Authors am exakten Supplement ausgeführt: 19/19 frische gezielte Lean-Builds (Lean 4.35.0, warningAsError) und Kernel-Replays Exit 0; 14 neue Module + 5 wiederverwendete Studien. 95/95 Deklarations-/Axiomabfragen, 79 Theoreme, 15 Definitionen, 1 Struktur. Zusätzlich 95/95 individuelle `#check @` in einem gemeinsamen Prüffile, Exit 0.
- Frischer native.tsv und axioms.log sind nach Sortierung der Zeilen jeweils exakt identisch mit dem Autorenarchiv. Die reine Reihenfolge unterscheidet sich; keine bytegenaue Rohlog-Identität behauptet. Axiome ausschließlich propext, Quot.sound oder keine.
- D1 249/249 ältere Anker einschließlich Dateihash und Namenszeile exakt: 194 native, 34 Vergleich, 16 D1-Studie, 5 A-Supplement. 98 unterschiedliche gepinnte Git-Blobs. Die Mathlib-Vergleiche hier quellengeprüft, nicht noch einmal neu gebaut.
- E: 231 native Modul- und 16 Kandidatenmanifest-Hashes exakt; 2.427/2.427 eindeutige Deklarationszeilen mit FQN, Modul und Art im kanonischen archivierten Kernelindex. Alle Quellbereiche gültig. 2.335 Namen direkt im Bereich, 92 vom Compiler automatisch aus den jeweils verankerten Struktur-/Induktiv-/Konstruktorzeilen erzeugt. Das ist Archiv-/Quellenabgleich, kein neuer Kernellauf über alle 2.427 Endpunkte. Vergleichsprüfung F/G/H läuft getrennt.
- Alle Autoren-Pythonkontrollen (examples.py, D1 regression.py, E check_numbers.py, E check_waiting.py) tatsächlich mit Exit 0 wiederholt. Unabhängige mathematische Kontrollen siehe Einzelgutachten, getrennt von Autor-Reproduktionschecks.

Keine Kanonisierung, keine Resonanz- oder CL-Selbstannahme, kein vollständiger sauberer Neuaufbau des gesamten Projekts. Die mathematischen Aussagen und Modellannahmen sind getrennt von technischer Prüfung und physikalischer Deutung.

Separate E-Quellenprüfung: 617 Kandidatendateien aus 11 Manifesten exakt verifiziert; keine unabhängige Freigabe mitverfasster Kandidaten. Der erste naive Zeilenstart-Test im beigefügten `anchor-audit.log` listet Kommentare und automatisch erzeugte Namen, keine deklarationsbezogenen Fehler. Der vollständige folgende Range-/Eltern-/Konstruktornachweis und der archivierte Kernelindex belegen alle 2.427 E-Namen.
