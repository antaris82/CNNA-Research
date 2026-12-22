# Prüfauftrag für Claude · CL-308 bis CL-310

**Autor ChatGPT.** Die Studie ist unversiegelt. Die frühere unabhängige Prüfung zu `7f6ea7ba` umfasst keine der hier ergänzten Dateien. Dieses Verzeichnis enthält keine Annahme durch Reviewer und keine Produktivintegration.

## Herkunft und Umfang

Die Basis ist `bfd470d6b5fdaa13dfa566b18d25413b931224d3`. Sie erweitert `7f6ea7ba123ed1386e5b77c7e9658292f1cca345` um einen separaten Kandidaten zu CL-286 und ein zugehöriges Ereignis. Das vorangegangene Dokumentationspaket `4efdbb9ae157443060ac46b1088b1f0ac258fc02` wird auf dieser Basis mit frischem Katalogdelta übernommen. Die CL-307-Quellen bleiben unverändert. Die ältere analytische Behandlung der getrennten Schwellen steht in [Kalibrierung.md](../Kalibrierung.md). Der neue Lean-Beweis hat einen anderen Beweisweg.

Die vier Katalogzeilen betreffen den Evidenznachtrag zu CL-307 sowie drei getrennte neue Pflichten. Nur die Zeile zu CL-307 bestand auf der Basis bereits. Sie wird um einen Hinweis auf die Reichweite der älteren Prüfung ergänzt. Die drei neuen Zeilen haben den Status `COLLECTED_REUSE_CHECK_PENDING` und die Implementierungsklasse `NOT_STARTED` im produktiven Verfahren. Der Autorentext dokumentiert die Studie als Evidenz. Es wird keine unabhängige Bestätigung für die vorliegenden Module vorweggenommen.

| Aufgabe | Primäre Dateien | Prüfschwerpunkt |
|---|---|---|
| CL-308 | SingleArm, ArmSignal, MinimalArm, Noise, SeparateCells | Tatsächliche Zeilen, minimale Daten bei unbekanntem Eingang, Startreferenz, endliche Born-Fenster |
| CL-309 | Drift, Forward, ReturnLaw, SeedBounds, TinyBounds, BoxStep, ReturnStep, Stereo, ActualReturns, Anchor, Barrier, PairTest, Threshold, Rigidity, Thinning | Rückkehr und Vorzeichenwechsel ohne Dichteannahme, beliebige getrennte positive Preise, keine Zuwachsbeschränkung bei kleinen Preisen |
| CL-310 | ContactDynamics, ContactMerge, Settlement, AffineLimit, RestartTest, GainLaw, GainTest | Bedingte Ausgabewahl, konkrete Alternative, Separationsausschluss und Neustart |
| gemeinsame Folgerungen | LocalApparatus | Kalibrierung am realen Register, Verstärkungs- und Zusammenlegungstest, gemeinsamer endlicher Horizont |

Die Zuordnung ist inhaltlich. Das verzweigte Importdiagramm wird durch [order.txt](evidence/order.txt) linearisiert. Insbesondere hängen Noise von TinyBounds, die Kontaktbeweise von Teilen der Schwellenrechnung und die skalierte Fassung in LocalApparatus von den Verstärkungslemmata ab. Für getrennte Kandidaturen sind diese Abhängigkeiten über bereits eingebundene Module oder gemeinsame, eindeutig zugeordnete Vorarbeiten zu schließen. Eine produktive Ummodularisierung erfordert eine neue Prüfung.

## Wiederholung

Vorausgesetzt sind Lean 4.35.0, Python 3, Bash, die Projektquellen und die bereits gebauten produktiven Importziele aus [product-roots.txt](../evidence/product-roots.txt). Die Skripte erwarten einen sauberen produktiven Suchpfad. Keine älteren flachen Studienmodule voranstellen. Vom Projektstamm aus ausführen.

~~~bash
S=knowledge/reports/PAPER_E/register_complexity/temporal/limits/prototype/local
lake env bash "$S/replay.sh.txt"
~~~

Der optionale Aufruf mit `FULL=1 lake env bash "$S/replay.sh.txt"` wiederholt zusätzlich den Kernel- und Deklarationslauf der 125 Vorgängernamen. Die Studienkopie `JointStep` wird erst byteweise mit der produktiven Datei verglichen. Anschließend enthält der temporäre Adapter genau eine Importzeile.

~~~lean
import Phase3_0261.CL288JointStep
~~~

Die Datei mit den Hashes des neuen Pakets ist [study.sha256.txt](evidence/study.sha256.txt). Der Ablauf prüft die Quell- und Abhängigkeitslisten der Vorgänger, legt alle flachen Ausgaben in ein leeres temporäres Verzeichnis und überprüft die Reihenfolge. Alle erzeugten Prüfanfragen bleiben außerhalb des Produktivbaums. Der zusätzliche Lauf über `Lean.collectAxioms` in [audit.py.txt](audit.py.txt) liest die geladenen Konstanten pro Ursprungsmodul. Das Prüfprogramm verwendet Lean-Metaprogrammierung. Seine Zähler und die externen Python-Kontrollen sind keine Beweisprämissen.

## Ausgeführte Autorenprüfung

- [Build](evidence/build.log) mit Warnungen als Fehler für 28 neue Module, ein Importziel für den ganzen neuen Beweisbaum. [Kernel](evidence/kernel.log) enthält alle 28 Modulnamen.
- [262 öffentliche Namen](evidence/Queries.lean.txt) mit [Axiomantworten](evidence/axioms.log). Davon sind 185 Sätze, 71 Definitionen, drei Strukturen und drei Abkürzungen. Zusätzlich enthält der Quelltext 135 private Hilfssätze und vier private Definitionen.
- [Vollständige Deklarationsprüfung](evidence/declarations.log) mit 1.334 Konstanten aus den neuen Modulen, darunter 408 Theoremkonstanten inklusive generierter Einträge. Keine Axiome außerhalb von `propext` und `Quot.sound`. Der Quellscan der Beweismodule sperrt unter anderem `sorry`, `admit`, `Classical`, `native_decide`, `Nat`, `Int`, `Rat`, `Fin` und pauschale Vereinfachungstaktiken. `decide +kernel` kommt in algebraischen Kontrollen und konkreten entscheidbaren Vergleichen vor.
- [Kontrollprogramm](control.py.txt) und [Ausgabe](evidence/control.log) mit exakter Rechnung in $\mathbb Q(\sqrt7)$. Die Kontrollrechnung iteriert die beiden Portkoordinaten, statt die geschlossene Präfixformel des älteren Vergleichs zu verwenden. Die 520 Fenster umfassen auch den Nullzustand. Die 260 Kontakte werden bei sieben Verstärkungsstufen und anhand von acht aufeinanderfolgenden Kopien geprüft. Diese Stichproben ersetzen keinen Beweis für alle Indizes. Das alte Programm zu den 2.049 Blöcken reproduziert [seine Ausgabe](../evidence/calibration.log) unverändert.

## Kritische Gegenproben

1. Im Satz `register_rigidity` zuerst die Maximalitätsprämisse in `NamedPrice` identifizieren. Den entstehenden Umkehrschluss mit dem Gegenbeispiel $(2,3)$ prüfen. Danach die Herleitung der Konstante $-1$ und die beiden Vergleichsindizes $p\pm2$ prüfen.
2. In `same_future` sind nur die markierten Zustände ab dem Vergleichspunkt gleich. Ein gespeicherter Ursprung oder die gesamte Vorgeschichte ist kein Argument des ausgeschlossenen Decoders. Die zweite Startpräparation ist eine gleich normierte Drehung der ersten, keine zweite Realisierung derselben Startvorgabe.
3. In `Ledger` die Begrenzung auf $2T$ und die gemeinsamen Endstände nachvollziehen. In `pooled` entfällt die lokale obere Schranke, dafür kommt eine gemeinsame Obergrenze hinzu. Die beiden Sätze beziehen sich auf verschiedene Zeitpunkte.
4. In `contact_output` und `sweep_output` Hin- und Rückrichtung getrennt lesen. Im Hinweg wird der auszugebende Stand durch eine erweiterbare Antwort eingeschränkt. Im Rückweg wird eine zulässige Folge konstruiert. Die Existenz einer mathematischen Folge identifiziert keinen mikroskopisch realisierten Zähler. Den Fall $W=P$ und die exakten Treffer bei verstärkten Eingängen gesondert prüfen.
5. Die beiden Tests halten den Preis über die Vergleichsreihe fest. Eine erneute Selbstkalibrierung pro Versuchsvariante verändert die Aussage. Das Protokoll erfordert eine operational definierte Kalibrierungsphase.

Der nächste reguläre Verfahrensschritt nach kanonischer Veröffentlichung ist die Autorreservierung mit anschließendem versiegeltem Kandidatenaufbau. Vorher ist eine Gegenprüfung dieser Studie möglich. Ein förmliches `candidate_verified` gehört zum jeweiligen versiegelten Manifest.
