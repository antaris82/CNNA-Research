# CNNA · Paper B und Paper C

**Prüffassung vom 29. Dezember 2026 für Dot und Claude.** Basis ist [d78726ea42cc091791aaee126b2063b10414bc37](https://github.com/antaris82/CNNA-Research/tree/d78726ea42cc091791aaee126b2063b10414bc37). Der Prüfzweig ergänzt ausschließlich dieses Verzeichnis. Die Vorlagen bleiben auf ihren eigenen Revisionen. Für diese beiden Fassungen liegt noch kein unabhängiges Votum vor.

| Manuskript | Dateien | Leitfrage |
|---|---|---|
| B · When does a finite test suffice? | [PDF](CNNA_Paper_B_EN.pdf) · [TeX](CNNA_Paper_B_EN.tex) | Welche Information genügt für eine Entscheidung, eine Approximation oder ein gemeinsames Grenzobjekt? |
| C · Which symmetries survive reduction? | [PDF](CNNA_Paper_C_EN.pdf) · [TeX](CNNA_Paper_C_EN.tex) | Wie hängen Projektionsgewinn, erzeugte Lie-Algebra, Orientierung und die Wahl der Darstellung zusammen? |

Beide Texte sind englisch. Die grünen Deklarationsnamen verweisen auf die festgelegten Quellzeilen. Weitere Belege stehen in [claims.tsv](claims.tsv), [anchors.tsv](anchors.tsv) und [comparison.tsv](comparison.tsv). Die Abschnittsangabe B9 bedeutet Abschnitt 9 von B. Der Schlüssel B09 bezeichnet eine Beleggruppe und steht in B7. C21 ist für den separaten ganzzahligen Beweis in C2 reserviert.

## Was tatsächlich nachgeprüft wurde

| Bereich | Geprüfte Quellstellen | Lokal erneut mit Lean geprüft | Ohne lokalen Kernel-Replay |
|---|---:|---:|---:|
| B · nativ | 154 | 139 | 15 |
| C · nativ | 183 | 180 | 3 |
| C · Vergleich mit Mathlib | 59 | 0 | 59 |
| Getrennte Beweisergänzungen | 4 Theoreme | 4 | 0 |

Die 337 verschiedenen nativen Deklarationen verteilen sich auf 132 direkt zitierte Module. Für 128 davon sind `leanchecker --verbose`, `#check` und `#print axioms` im [Laufprotokoll](audit/kernel.log) dokumentiert. Die [Ergebnistabelle](audit/results.tsv) nennt für jede Deklaration den Umfang und die Axiome. Von 319 geprüften Deklarationen verwenden 15 keine Axiome, 7 nur `propext`, 35 nur `Quot.sound` und 262 beide. Ein im Satz als Hypothese auftretendes Auswahlprinzip ist unabhängig von dieser Axiomliste.

Der [Importgraph](audit/dependencies.tsv) enthält 1.727 native Quellen. 1.459 Artefakte konnten nach Quellvergleich samt Importkette aus einem vorhandenen Build verwendet werden, 237 wurden im Arbeitsverzeichnis übersetzt. Zwei Übersetzungen endeten wiederholt mit Prozessabbruch durch Signal 9. Weitere 29 waren dadurch blockiert. Der genaue Auslöser des Signals ist nicht belegt. Es gab keinen vollständigen Projektbau, kein `lake check` und keinen eigenen Mathlib-Build. Die ergänzenden Dateien liefen mit Lean 4.35.0, Warnungen als Fehler und getrenntem Kernel-Replay. Der [Zusatznachweis](audit/supplements.log) enthält die exakten Typen. Keine neue Bibliothek wurde registriert.

| Zuerst unabhängig wiederholen | Direkte Module | Auswirkung |
|---|---|---|
| `Phase3_0139.DiagonalReadout` | `Phase3_0222.CL220RegionalLogic` und `Phase3_0222.CL220RegionalPredictionLimit` | B01, B19 und B20 betreffen den regionalen Teil des Transfers, die zusätzliche Restbedingung der Auslesung und die scharfe Vorhersagegrenze. |
| `Phase3_0212.NativeSixPfaffian` | `Phase3_0212.NativeSixObstruction` und `Phase3_0212.NativeCompositionObstruction` | C07 betrifft die sechsdimensionale Schiefmatrix und die beiden Endaussagen auf den tatsächlichen Trägern. Der Satz über die Viererdiagonale wurde lokal geprüft. |

Die vier direkten Dateien stimmen bytegenau mit den von CL-220 und CL-27 erfassten Integrationsständen überein. Beide Belege melden `integrated_host_pass`. Die neun dort referenzierten Evidenzdateien und die zwei Beleg-Hashes wurden nachgerechnet. [receipts.json](audit/receipts.json) trennt diese früheren Läufe von der lokalen Prüfung. Für C23 bis C30 dokumentiert [comparison.tsv](comparison.tsv) 59 Deklarationen aus 23 Vergleichsmodulen einschließlich Voraussetzungen und Datei-Hashes.

## Prüfung starten

Vorausgesetzt sind Python 3 und für den Beweislauf die in `lean-toolchain` angegebene Lean-Version. Aus diesem Verzeichnis im Projekt oder im vollständigen ZIP funktionieren die folgenden Befehle. Bei einer separat kopierten Prüfmappe kann unmittelbar nach dem Skriptnamen der Pfad zur Projektwurzel angegeben werden.

```bash
python3 verify.py
python3 replay.py --scope pending
python3 replay.py --scope author
python3 replay.py --scope comparison
```

`verify.py` prüft die Dateilisten, Belegbindungen, Modulreihenfolge, Zeilen, Gruppen, die protokollierten Axiomlisten und wiederholt die exakten Beispiele. Der lexikalische Suchlauf in den nativen Abhängigkeiten ist ergänzend. Die Beweisprüfung erfolgt mit `replay.py`. Der erste Lean-Befehl nimmt die vier ausstehenden Module vor, der zweite die 128 bereits geprüften Module und die Beweisergänzungen. `python3 replay.py` umfasst alle 132 nativen Ziele und beide Zusätze. Diese Befehle bauen über gezielte Lake-Ziele. Für vorhandene vertrauenswürdige Artefakte kann `--existing` ergänzt werden. Der Vergleichsbau nutzt das eigene Lake-Projekt und benötigt dessen gepinnte Mathlib-Abhängigkeiten. Ein fehlgeschlagener Schritt liefert einen Fehlerstatus. Für die PDF-Erzeugung genügt je Manuskript ein zweimaliger Lauf von XeLaTeX mit TeX Live, Unicode Math und den Latin-Modern-Schriften. Die ausgelieferten PDFs entstanden mit Tectonic 0.17.0.

## Unabhängige Prüffragen

**Dot** kann die beiden blockierten Importketten zuerst prüfen, anschließend alle Axiomlisten reproduzieren und in [check_examples.py](check_examples.py) die exakten Bruchrechnungen gegen eine unabhängig gewählte Implementierung halten. Für C1–2 werden die Projektoren aus den inzidenten Kanten gebildet. Die Lie-Dimension folgt aus wiederholten Kommutatoren und rationaler Zeilenreduktion. Der Kontrolllauf verwendet alle zehn Sonderfälle und jeweils eine zusätzliche letzte Kante. Die Ausgaben stehen in [examples.log](audit/examples.log).

**Claude** kann zuerst die in [READING.md](READING.md) beschriebenen Richtungen, Gegenbeispiele und Übergänge prüfen. Besonders wichtig sind die Stellen, an denen ein individuell gewähltes Datum zu einer gemeinsamen Funktion werden müsste oder eine andere Topologie, ein anderer Träger oder ein anderer Zeittakt auftritt.

Ein unabhängiger Befund sollte Manuskripthash, Abschnitt, Aussage, Schlüssel, geprüfte Voraussetzung und Urteil enthalten. Ein Gegenbeispiel oder die engste tragfähige Neufassung macht einen Einwand direkt bearbeitbar. Die [Prüfvorlage](review-form.tsv) ist leer. Ein früheres Profilvotum gilt für dessen Revision. Änderungen an Katalog, Aufgabenvergabe oder Freigabestatus sind in dieser Vorlage nicht vorgesehen.

## Reichweite des Katalogabgleichs

[profiles.tsv](profiles.tsv) ordnet 63 einschlägige Profile und [changes.tsv](changes.tsv) 33 Vorgänge den Texten oder ihren Grenzen zu. `direct_overlap` zählt die identischen nativen Deklarationsnamen in den ursprünglichen Profillinks. Sachlich verwandte Gruppen, spätere Einzelergebnisse und die Vergleichsbibliothek können darüber hinausgehen. In 17 Fällen lautet der vermerkte Profilstatus `awaiting_paper_reassessment`. Hier wird jeweils nur der bezeichnete Teil verwendet. Eine vollständige Freigabe des Sammelprofils wird daraus nicht abgeleitet.

Ein eigener Neuaufbau des Katalogs konnte im gemeinsamen Arbeitsbereich nicht abgeschlossen werden. Verwendet wurde eine vorhandene Projektion. Der [Abgleich](audit/catalogue.json) ergab dieselbe Katalogbasis, 2.411 identische Ereignisnutzlasten und 4.146 passende Moduldateien mit 3.427 nativen und 719 Vergleichsmodulen. Die Datenbank meldete keine Konflikte. Diese Bestandskontrolle ist projektweit. Die semantische Prüfung und die Kernelproben beziehen sich auf die dokumentierten Aussagen. Bei P45 und P46 sind ältere Hinweise auf offene CL-42 und CL-43 überholt. Die Vorgänge sind geschlossen und die jeweiligen Beweise stehen in B13 und B06. Für P66 ist die abgeschlossene Vergleichsarbeit CL-56 eigens verlinkt, obwohl der ältere Profiltext noch eine Beweispflicht nennt.
