# CNNA · Paper B und Paper C

**Prüffassung B R2.1 und C R2 vom 29. Dezember 2026 für Dot und Claude.** Basis ist [d78726ea42cc091791aaee126b2063b10414bc37](https://github.com/antaris82/CNNA-Research/tree/d78726ea42cc091791aaee126b2063b10414bc37). Der Prüfzweig ergänzt ausschließlich dieses Verzeichnis. Die Vorlagen bleiben auf ihren eigenen Revisionen. Die beiden vorliegenden Voten betreffen die erste Fassung. Die unabhängige R2-Prüfung steht aus.

| Manuskript | Dateien | Leitfrage |
|---|---|---|
| B · When does a finite test suffice? | [PDF](CNNA_Paper_B_EN.pdf) · [TeX](CNNA_Paper_B_EN.tex) | Welche Information genügt für eine Entscheidung, eine Approximation oder ein gemeinsames Grenzobjekt? |
| C · Which symmetries survive reduction? | [PDF](CNNA_Paper_C_EN.pdf) · [TeX](CNNA_Paper_C_EN.tex) | Wie hängen Projektionsgewinn, erzeugte Lie-Algebra, Orientierung und die Wahl der Darstellung zusammen? |

Beide Texte sind englisch. Die grünen Deklarationsnamen verweisen auf die festgelegten Quellzeilen. Weitere Belege stehen in [claims.tsv](claims.tsv), [anchors.tsv](anchors.tsv) und [comparison.tsv](comparison.tsv). Die Abschnittsangabe B9 bedeutet Abschnitt 9 von B. Der Schlüssel B09 bezeichnet eine Beleggruppe und steht in B7. C21 ist für den separaten ganzzahligen Beweis in C2 reserviert.

## Rückmeldungen und aktueller Prüfstand

Die [Antworten auf alle 17 Punkte](REVIEW_R2.md) führen direkt zu den Befunden und zu den korrigierten Stellen. In C §4 gilt das Quadrat der Stufenreflexion genau auf dem Bild der Stufeneinheit als Identität. In B §1 stehen die beiden Eingaben der regionalen Folgerung für dasselbe Tripel aus Pinindex, Kanal und Folge. B §12.2 legt die Halbwinkeldaten im Phasenquotienten explizit fest. Die beiden Beweisergänzungen, die produktiven Module sowie alle Katalogdaten sind unverändert.

| Bereich | Deklarationen | Eigener R1-Lauf | Unabhängig im B/C-Review von R1 |
|---|---:|---:|---|
| B nativ | 154 | 139 | 154 Axiomprofile |
| C nativ | 183 | 180 | 183 Axiomprofile |
| C23 bis C30 mit Mathlib | 59 | 0 | Quellenprüfung aller 59 |
| Zwei isolierte Beweisergänzungen | 4 | 4 | Beide Module mit Lean geprüft |

[Dot](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8177151848) meldet 132 erfolgreiche Kernel-Replays der 132 direkt zitierten nativen Module und 337 Axiomabfragen. Für den Importgraphen mit 1.727 Quellen wurden laut Bericht 1.466 Artefakte nach Abgleich weiterverwendet und 261 neu gebaut. [Claude](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8177001167) meldet 337 Axiomabfragen und separate Replays der sechs zuvor betroffenen Module sowie beider Ergänzungen. Die [Originale der Prüfprotokolle](https://github.com/antaris82/CNNA-Research/tree/489dd5a45aa774bf4707936e6886d69c4891d764/evidence/claude/cnna-papers-b-c-d4faaaa5) sind auf Claudes Prüfcommit festgelegt.

Für R2 wurden alle sechs Einträge in Claudes [Hashliste](audit/claude-SHA256SUMS) am Original geprüft. Die vier referenzierten PDF- und TeX-Hashes gehören zur Erstfassung. Das Paket enthält zwei Protokolle daraus bytegetreu mit dem Dateipräfix `claude-`. [Axiomabfragen](audit/claude-bcprobe.log) und [Modulprotokoll](audit/claude-replay.log) sind getrennt. Der automatische Abgleich ergibt 319 identische lokale Profile und 18 zusätzliche Profile. Im Ganzen sind 15 Deklarationen axiomfrei, 7 benötigen nur `propext`, 35 nur `Quot.sound` und 280 beide. Diese Zahlen stimmen mit Dots Bericht überein. Für Dot liegt hier ein zusammengefasster Bericht vor. Eine im Satz angenommene Auswahlhypothese erscheint durch diese Rolle allein nicht als Kernelaxiom.

Die mit R1 bezeichneten Spalten in [claims.tsv](claims.tsv), die [Einzelergebnisse](audit/results.tsv), der [Importgraph](audit/dependencies.tsv) und das [ursprüngliche Protokoll](audit/kernel.log) dokumentieren R1. Die früheren Abbrüche mit Signal 9 bei `DiagonalReadout` und `NativeSixPfaffian` betrafen vier direkt zitierte Ziele. Die [18 Zeilen](audit/independent.tsv) verknüpfen die damaligen Lücken mit Claudes Rohprotokoll. Die Ursache des Signals bleibt unbekannt. Die früheren [Integrationsbelege](audit/receipts.json) zu CL-220 und CL-27 sind getrennt aufbewahrt.

## Erneute lokale Beweisprüfung für R2

Der [Auszug des R2-Laufs](audit/R2-local.log) enthält die Modulnamen und die Axiomabfragen. Für 128 direkte Module wurden vorhandene, am identischen Quellstand geprüfte Artefakte erneut mit `leanchecker` geprüft. Alle 319 lokalen Profile stimmen mit dem ersten Lauf und Claudes Angaben überein. Beide ergänzenden Dateien wurden neu kompiliert und erneut geprüft. Die 18 weiteren nativen Profile sind durch die externen Läufe gedeckt.

Ein erster Aufruf erkannte die symbolisch verlinkten Artefakte nicht. Nach Einbeziehung des tatsächlichen Cache-Verzeichnisses lief die Prüfung an. Nach 72 erfolgreichen Modulen wurde eine Sechsergruppe mit Signal 9 abgebrochen. Der weitere Lauf in getrennten Gruppen deckte alle 56 übrigen Ziele ab. Die Ursache des Signals ist nicht belegt. Der lokale Umfang bleibt auf die genannten Ziele begrenzt.

## Wiederholung

Die Befehle gelten aus diesem Verzeichnis im Projekt oder im vollständigen ZIP. Bei separater Prüfmappe kann direkt hinter dem Skriptnamen zusätzlich der Pfad zur Projektwurzel stehen. Für den Abgleich genügen Python ab 3.10 und die Standardbibliothek. Die Beweisläufe benötigen Lean 4.35.0.

```bash
python3 verify.py
python3 replay.py --scope proof
python3 replay.py --scope pending
python3 replay.py --scope author
```

- `verify.py` prüft die Dateihashes, Belegbindungen, Modulreihenfolge, Zeilen, Gruppen, die historischen und externen Axiomlisten sowie die PDF-Bindung der Prüfvorlage. Es wiederholt die [exakten Gegenrechnungen](audit/examples.log). Der lexikalische Suchlauf ist eine Zusatzkontrolle.
- `proof` baut und prüft die beiden Ergänzungen. `pending` ist der beibehaltene Befehlsname für die vier in R1 lokal ausgefallenen direkten Module. `author` umfasst die übrigen 128 Module und die Ergänzungen. `python3 replay.py` führt den gesamten nativen Umfang aus. Die Skripte prüfen bei Neuläufen pro Deklaration die exakte Axiommenge und verwenden gezielte Lake-Ziele. `--existing` setzt bereits vorhandene, vertrauenswürdige, zum Quellstand passende Artefakte voraus.
- `python3 replay.py --scope comparison` baut die 23 Vergleichsmodule im eigenen Lake-Projekt und benötigt dessen Mathlib-Abhängigkeiten. Diese Option wurde im B/C-Lauf nicht ausgeführt. Es gibt keinen erneuten Gesamtbau des Projekts oder vollständigen `lake check`.
- Die optionale Prüfung von Claudes externem Sammellemma ist in [REVIEW_R2.md](REVIEW_R2.md) erklärt. Sie ist vom normalen Lauf getrennt.
- Die eigenständigen TeX-Quellen lassen sich mit XeLaTeX zweimal übersetzen. Die PDF-Fassungen entstanden mit Tectonic 0.17.0, Latin Modern und Computer Modern. Die [Dokumentprüfung](audit/documents.log) umfasst die 30 Seiten und alle externen Linkziele. Layout und Bildschirmgrafiken wurden zusätzlich gesichtet.

## Wiedervorlage

Dot und Claude können ihre getrennten, revisionsbezogenen Befunde mit [review-form.tsv](review-form.tsv) abgeben. Die [Lesepfade](READING.md) nennen Reichweiten, Gegenbeispiele und Übergänge der Serie. Die R2-Autorenprüfung entscheidet weder über das unabhängige Urteil noch über eine Veröffentlichung.


## Reichweite des Katalogabgleichs

[profiles.tsv](profiles.tsv) ordnet 63 einschlägige Profile und [changes.tsv](changes.tsv) 33 Vorgänge den Texten oder ihren Grenzen zu. `direct_overlap` zählt die identischen nativen Deklarationsnamen in den ursprünglichen Profillinks. Sachlich verwandte Gruppen, spätere Einzelergebnisse und die Vergleichsbibliothek können darüber hinausgehen. In 17 Fällen lautet der vermerkte Profilstatus `awaiting_paper_reassessment`. Hier wird jeweils nur der bezeichnete Teil verwendet. Eine vollständige Freigabe des Sammelprofils wird daraus nicht abgeleitet.

Ein eigener Neuaufbau des Katalogs konnte im gemeinsamen Arbeitsbereich nicht abgeschlossen werden. Verwendet wurde eine vorhandene Projektion. Der [Abgleich](audit/catalogue.json) ergab dieselbe Katalogbasis, 2.411 identische Ereignisnutzlasten und 4.146 passende Moduldateien mit 3.427 nativen und 719 Vergleichsmodulen. Die Datenbank meldete keine Konflikte. Diese Bestandskontrolle ist projektweit. Die semantische Prüfung und die Kernelproben beziehen sich auf die dokumentierten Aussagen. Bei P45 und P46 sind ältere Hinweise auf offene CL-42 und CL-43 überholt. Die Vorgänge sind geschlossen und die jeweiligen Beweise stehen in B13 und B06. Für P66 ist die abgeschlossene Vergleichsarbeit CL-56 eigens verlinkt, obwohl der ältere Profiltext noch eine Beweispflicht nennt.
