# Dot – unabhängiger technischer Abschluss Paper D2

Prüfcommit `caadc2cb7e8c2d2cc5ed37e0071512d9ee1c9729` (Manuskript), nativer Quellstand `d78726ea42cc091791aaee126b2063b10414bc37`, Tree `39a693c56265b7ee80cfcb910c48dc62fe797dbe`. PDF SHA256 `aebda31a78be6d590e5cd8b2eeaa2a0ce5fa854d7491f6a5febb5f512ad0b108`, TeX SHA256 `08e50cf79633af1eb7a58e3889567c4ca4657304c35e92881a5ad6c5db263e75`. 13 Paket- und 42 ZIP-interne Dateihashes stimmen. Wissenschaftliches Gutachten getrennt (REVIEW.md; die dort beschriebenen Quellen-/Mathematikprüfungen sind unabhängig vom nachfolgenden technischen Nachlauf).

## Ergebnis: nativer Zielscope vollständig PASS

| Prüfung | Ergebnis |
|---|---:|
| Exakt geprüfte native Quellen / geordnete direkte Importe | 1.677 / 1.677 |
| Exakt quellen- und OLean-verifizierte wiederverwendete Artefakte | 1.534 |
| Neu seriell kompilierte Module | 143 / 143 Exit 0 |
| Frische direkte Kernel-Replays | 127 / 127 Exit 0 |
| Benannte Signatur- und Axiom-Abfragen | 436 / 436 Exit 0 |
| Ursprünglich technisch unvollständige Module | 14 / 14 PASS |
| Deklarationen in diesen 14 Modulen | 88 / 88 PASS (61 vormals Archiv, 27 nur Probe) |

Axiomprofile der 436 Deklarationen: 384 `propext, Quot.sound`, 37 nur `Quot.sound`, 9 nur `propext`, 6 axiomfrei. Alle 375 vorhandenen Autorenabfragen in ihrer exakten Axiommenge bestätigt. 61 zusätzliche Namen frisch geprüft, und sämtliche 27 vormals nur abgefragten Deklarationen nun mit eigenem Modul-Kernelreplay. Die 436/436 FQN-/Modulpaare wurden abschließend exakt gegen den Claim-Index verglichen, keine fehlenden oder zusätzlichen Namen.

## Bindung und technische Methode

Eigenständiger sauberer nativer Quellcheckout am Pin; Quellhash und Importreihenfolge sämtlicher 1.677 Module erneut verglichen. Wiederverwendete Binärartefakte nur aus dokumentierten erfolgreichen früheren Builds mit exakt übereinstimmenden Quell-/OLean-Hashes und bereits bestätigter Importclosure; die 143 übrigen Module im kanonischen Modulwurzel-Kontext mit Lean 4.35.0, `-R`, `-j1`, `warningAsError=true` kompiliert. Original-D2-Zielreplay priorisiert 14 ursprüngliche Lücken. Jeder der 127 direkten Targets wurde separat oder in kleiner Dreiergruppe mit leanchecker tatsächlich frisch replayed, danach #check und #print axioms aller im Prüfauftrag benannten Deklarationen. Der Ledger und die einzelnen Build-/Query-/Kernelprotokolle sind im ZIP. Der größte gemessene Prozess-RSS bei diesem Nachlauf war 3.349.184 KiB (`GenesisHaarNonRelaxation`, Exit 0). Kein neuer SIGKILL; das beweist nichts über die Ursache früherer Abbrüche. Keine Neuberechnung sämtlicher importierter Module oder vollständigen Projekt-Lake-Builds behauptet.

Alle 436 archivierten Native-Exportzeilen mit FQN, Modul, typeHash und valueHash samt 25 Exportdateihashes erneut bestätigt. 533 Receipt-Dateihashes stimmen. 487 Quellanker insgesamt (436 native +51 Vergleich) stimmen, davon 51 Vergleich ausschließlich Quellen-/Archivprüfung in dieser D2-Prüfung; **kein neuer Mathlib-Build für alle D2-Vergleichsquellen** beansprucht. Der vollständige Review-Katalog-Rebuild wurde hier nicht erneut durchgeführt (Autorenarchiv dokumentiert den separaten früheren Abbruch). Autoren-Python-Gegenrechnungen erfolgreich wiederholt: 27.351 exakt, 1.825 numerisch; eigene weitere Tests und analytischer Beweisabgleich im separaten Gutachten. Finite Tests sind keine universellen analytischen Beweise.

## Wissenschaftliche Grenze

Alle 13 nummerierten Resultate fachlich gegengeprüft; Modulusquantifikation, relative Energie-Normierung, ergänzende direkte Quellenbindungen und KMS-Cut-Voraussetzungen müssen wie im Gutachten präzisiert bleiben. Technischer PASS ist keine unabhängige Annahme mitverfasster CL-Kandidaten, keine globale/physikalische Schlussfolgerung und keine Kanonisierung oder Publikationsfreigabe. Das vollständige Ziel-PASS gilt dem exakt genannten Manuskriptstand.
