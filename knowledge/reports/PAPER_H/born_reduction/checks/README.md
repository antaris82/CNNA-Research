# Reproduktion der Studie

## Basis und Suche

[Erste Suche](search.tsv) und [Katalogprojektion](rebuild.log) beziehen sich auf `c043ce1893962314089f828df60d07f0fc844180`. Vor dem Beweis wurden alle 10 311 verfolgten Dateien nach den neun Begriffsfamilien des [Suchskripts](../../single_omega/checks/Search.py.txt) durchsucht. Darunter sind 4 764 Lean-Dateien, davon 788 unter `candidates/` und 341 unter `knowledge/`. Die Trefferzahlen sind Suchhilfen, keine Vollständigkeitsbeweise für mathematische Lücken. Die tatsächlich verwendeten Definitionen und Grenzsätze werden in der [Studie](../README.md) und den Modulimporten ausgewiesen.

[Zweite Suche](search-current.tsv) und [Katalogprojektion der Einreichungsbasis](rebuild-current.log) gehören zu `8d4ea92d2e482b6d5ac0e7ea3499532e929c5872`. Der einzige Zwischencommit fügt Dots CL-283-Kandidaten und ein Ereignis hinzu. Die Quellen der regulären Prüfkette sind unverändert. Die Suche lässt sich beim jeweiligen Basisstand mit folgenden Befehlen wiederholen.

```bash
python3 -E -s -B knowledge/review.py rebuild
python3 -E -s -B knowledge/reports/PAPER_H/single_omega/checks/Search.py.txt HEAD knowledge/RESEARCH.sqlite
```

## Native Prüfkette

Der Aufruf erfolgt am Stand mit der Studie aus dem Repository-Wurzelverzeichnis mit Lean 4.35.0 und vorbereitetem Projektcache. Bei getrennten Cachepfaden folgen die Verzeichnisse als Argumente des Skripts. Für die zusätzliche Wiederholung aller importierten Konstanten in einer frischen Kernelumgebung lässt sich `CNNA_FRESH=1` setzen. Die Protokolldatei [replay.log](replay.log) umfasst den regulären Lauf bis einschließlich des vollständigen Axiomabgleichs.

```bash
R=knowledge/reports/PAPER_H/born_reduction
python3 -B "$R/checks/replay.py.txt"
python3 -B "$R/checks/BornCountCheck.py.txt"
```

- [replay.py.txt](replay.py.txt) vergleicht 1 174 SHA-256-Werte mit der [vorhandenen Abhängigkeitsliste](../../single_omega/checks/dependencies.tsv). Die Liste dokumentiert den Quellabgleich, keinen Neuaufbau sämtlicher Projektmodule. Die zwölf zusätzlichen Vorgängerstudien werden anhand des [damaligen Protokolls](../../single_omega/checks/replay.log) gebunden. Die gleichlautende Studie `JointStep` wird erst nach Bytevergleich durch den Import des integrierten `Phase3_0261.CL288JointStep` dargestellt. Dadurch entstehen keine doppelten Deklarationen.
- 25 ältere Studienmodule einschließlich dieses Importmoduls, zwölf Module aus `single_omega` und die 42 neuen Lean-Module werden in einem temporären Verzeichnis mit `-DwarningAsError=true` erstellt und durch `leanchecker -v` geprüft. Es gibt keinen neuen Produktionsimport. Die Ausführung verwendet bereits gebaute Projektabhängigkeiten. Sie ersetzt keinen vollständigen Projektbau.
- Der Quellabgleich zählt 512 öffentliche und 26 private Sätze, 100 Definitionen und eine Struktur. Die Axiomprüfung erfasst alle 613 öffentlichen Deklarationen dieser Zählung sowie den Konstruktor und fünf Projektionen von `BornTest.Term`, zusammen 619. Der Namensraum wird pro Datei aus der Quelle gelesen. Mehrere Module führen denselben Namensraum fort. Ein Vorlauf hatte für diese Module irrtümlich den Dateinamen als Namensraum verwendet. Der korrigierte Lauf prüft die exakte Menge der Namen auf fehlende und doppelte Ausgaben sowie die Axiommenge jedes Eintrags. 11 Auskünfte nennen keine Axiome, 113 nur `Quot.sound` und 495 ausschließlich `propext` und `Quot.sound`. Private Hilfssätze durchlaufen den Kernel und gehen über ihre Verwendung in die Abhängigkeiten der öffentlichen Sätze ein.
- [BornCountCheck.py.txt](BornCountCheck.py.txt) rechnet mit ganzen Zahlen und rationalen Brüchen. [BornCountCheck.log](BornCountCheck.log) enthält 132 302 Fälle zur endlichen Schranke, 60 native geometrische Profile mit 1 321 Zeitpunkten und 21 420 Schritte mit rationalen Drehungen und Zuläufen. Die Vergleichsdrehungen prüfen die Algebra. Diese Rechnungen bilden keinen Beweis des Grenzübergangs.

## Getrennter Vergleich mit CL-283

[CL283Probe.lean.txt](CL283Probe.lean.txt) ist kein Import der Studie. Der Vergleich lädt die beiden Dateien des [Kandidaten](../../../../../candidates/CL-283/061c62829c5048e18eed77df386444e5/REPORT.md) zusätzlich zu den vorherigen Modulen. Er beweist Gleichheit des inversen Wortes und Übereinstimmung der Effektenergie mit der tatsächlich gespeicherten Paketsumme. [CL283Probe.log](CL283Probe.log) enthält die Quellprüfsummen, beide Axiomauskünfte und die erneute Kernelprüfung.

Zum Wiederholen im temporären Verzeichnis des Skripts können nach dem Bau der Module die Quellen `SixArmWordLedger.lean`, `SixArmStoredSynthesis.lean` und die Prüfdatei unter dem Namen `CL283Probe.lean` abgelegt werden. Mit demselben `LEAN_PATH` in dieser Reihenfolge jeweils `lean -j2 -DwarningAsError=true -o NAME.olean NAME.lean` ausführen. Abschließend `leanchecker -v SixArmWordLedger SixArmStoredSynthesis CL283Probe` aufrufen. Der Vergleich verändert die Kandidatendateien nicht und ist keine unabhängige Kandidatenannahme.
