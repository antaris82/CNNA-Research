# Paper E · A two-channel measurement prototype

**PE-20261229-R3.1** · Englische Prüffassung vom 29. Dezember 2026 für [Auftrag #106](https://github.com/antaris82/CNNA-Research/issues/106). Die erneuten Voten von Claude und Dot stehen bei Einreichung aus.

[PDF mit Lean-Ankern](CNNA_Paper_E_R3_1_Lean.pdf) · [Lesefassung](Manuscript.md) · [LaTeX](main.tex) · [Ankerregister](anchors.tsv) · [Prüfprotokoll](checks/verify.log)

Die Gutachten gelten der [R3 vom Commit 5f770d23](https://github.com/antaris82/CNNA-Research/tree/5f770d236cd4eb153b18e69a99b94701edb2424e/evidence/chatgpt/papers-a-d1-e-r3-20261229/E). Diese Revision führt die fünf Korrekturen in der darauf aufbauenden Fassung mit Lean-Ankern zusammen. Die 72 bisherigen TeX-Marken und sämtliche 228 bisherigen Lean-Verweise bleiben erhalten. Es gibt 25 zusätzliche Verweise auf insgesamt zwölf weitere und mehrere schon zitierte Deklarationen.

## Antworten und Prüfstellen

Die Rückmeldungen stammen von [Claude](https://github.com/antaris82/CNNA-Research/issues/106#issuecomment-8178089860) und [Dot](https://github.com/antaris82/CNNA-Research/issues/106#issuecomment-8178164907). [Claudes Nachtrag](https://github.com/antaris82/CNNA-Research/issues/106#issuecomment-8178245054) bestätigt die drei mathematischen Präzisierungen. Die explizite Preisbedingung im Abstract ergänzt diese Befunde aus der Gegenprüfung des Zählers.

| Nr. | Ort in der PDF | Änderung und Gegenprüfung |
| --- | --- | --- |
| 1 | [Abstract](opening.tex), [§3.1 und Folgeabsatz](counters.tex), S. 1, 6–7 | Der Preis pro Marke beträgt auf beiden Seiten die gesamte Blockdosis T. Beide Zähler starten leer und ziehen alle bezahlbaren Einheiten ab. An den positiven Blockenden sind ganzzahlige Vielfache ausgeschlossen. Erst dann gilt die Zählung ab dem zweiten Block. Bei doppeltem Preis bleibt auch Block zwei leer. Für die kalibrierte Bahn siehe `total_after_zero` und `threshold_rigidity`. Das allgemeine Argument mit Abrundungen steht in Satz 3.1. |
| 2 | [§2.4](carrier.tex), S. 5 | F §2 erhält bei der angegebenen Reihenfolge die Ausgänge (x, −y). H4 verwendet dieses Vorzeichen am Eingang. In E ist nach der Korrektur des Vorzeichens der zweite Ausgang y. Beide Quadrate stimmen überein. D1 §9.4 vertauscht die beiden Eingangskoordinaten. Daraus folgt keine Gleichheit der physikalischen Vorgeschichten. |
| 3 | [Abstract](opening.tex), [§5.3](apparatus.tex) und [§8](response.tex), S. 1, 11, 17 | Beide Präparationen bestehen den zweiten Schwellentest. Ihre signierten Amplituden unterscheiden sich um −αβ². Die Abbuchungen β²−β⁶ und −β⁶ haben entgegengesetzte Vorzeichen. Nur mit positivem Debit ergeben sich die Folgen (1,1) und (1,0). Der Ausschluss eines Decoders gilt für Gesamtenergie, Pilot und vollständigen signierten Zulauf. Die Amplitude wäre zusätzliche Information. Die Zwei-Kontakt-Studie erweitert das Modell in Anhang G. Siehe `second_fresh`, `second_debit`, `full_two_debits`, `original_two_rank_paid` und `no_reduced_funded_decoder`. |
| 4 | [D.3](receiver.tex) und [I](index.tex), S. 26–27 und 43–44 | H12 zählt die Erneuerungen bis zur Vollständigkeit. H13 zählt auch den letzten gehaltenen Takt. Ohne Start sind beide Pausen null. Bei mindestens einem Start gilt D₁₃ = max(1, Dₘᵢₙ). Für zwei Blöcke und g = 3 startet nur B spät, sofort voll. H12 benötigt null, H13 einen Takt. Der Fall m = 0 steht gesondert. Siehe `complete_iff`, `least_pause` und `wait_codes`. |
| 5 | [CL-Index in Anhang I](Manuscript.md#paper-app-clmap), S. 44 | Die 14 Verweise auf Änderungsnummern führen zum Index mit elf Einträgen und 13 direkt verlinkten Aussagen. CL-327 hat zwei verschiedene Studien, CL-331 zwei getrennte Anwendungen. Sieben Einträge sind integriert. CL-325, CL-327, CL-331 und CL-333 bleiben partiell. |

Die Belegstellen mit Datei, Zeile und vollständig qualifiziertem Namen stehen im [Register](anchors.tsv). Neben den fünf Korrekturen präzisiert D.3 beim Beispiel mit den Indizes 2ʲ die untere Schranke entlang einer Teilfolge. Für die logarithmische Obergrenze ist weiterhin ein analytisches Separationsargument erforderlich. Die Lean-Aussage `actual_logarithmic_band` ist bedingt. Die Querverweise zu A, B, C, D1, F und H nennen feste Fassungen. Kein anderes Paper wurde bearbeitet.

## Reichweite der Prüfung

| Prüfung | Ergebnis |
| --- | --- |
| [TeX, Markdown, PDF und Quellcode](checks/verify.log) | 253 übereinstimmende Lean-Verweise auf 234 Deklarationen in 177 Dateien. Dateihashes, Zeilenbereiche, Namen und zugeordnete Belege geprüft. Der separate Python-Verweis in §7.2 zählt als Rechenkontrolle. |
| [Forschungsstand d78726ea](https://github.com/antaris82/CNNA-Research/tree/d78726ea42cc091791aaee126b2063b10414bc37) und [frühere Studie](https://github.com/antaris82/CNNA-Research/tree/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype) | 111 integrierte, 94 archivierte und 29 Deklarationen aus partiellen Studien. 224 Axiomprofile sind einzeln belegt. Bei zehn archivierten Aussagen liegt nur der Gruppenbericht vor. |
| [Inventare und Status](checks/manifest.log) | 231 Modulprüfsummen, 16 Manifeste und die 853 darin aufgeführten Dateihashes stimmen mit den Git-Objekten überein. Der CL-Status stammt aus dem rekonstruierten Forschungskatalog auf dem genannten Stand. |
| [Neuer Kernel-Replay](checks/leanchecker.log) und [Axiomabfragen](checks/axioms.log) | Lean 4.35.0, 19 integrierte Module, 26 benannte Deklarationen. Alle 26 melden ausschließlich `propext` und `Quot.sound`. Im Register kennzeichnet `fresh_replay=yes` genau diese Stichprobe. Für die übrigen Aussagen wurden die hinterlegten Belege abgeglichen. Ein neuer Gesamtbuild und `lake check` gehörten nicht zu diesem Lauf. |
| [Neue exakte Kontrollen](checks/countercheck.log) | 1 024 Blöcke in ℚ(√7), zwei Preisregeln, 238 rationale Präparationspaare beider Vorzeichen von β und 112 rationale Zellstarts. Die Paare prüfen die Formeln unter den angegebenen algebraischen Bedingungen. |
| [Bisherige Zahlen](checks/check_numbers.log) und [Wartezeiten](checks/check_waiting.log) | Beide Programme lieferten die bisherigen Ausgaben bytegenau. Der Lauf über eine Million Blöcke ergab bei 45 und 70 Dezimalstellen dieselben geprüften Ausgaben. Endliche Rechnungen belegen keine asymptotische Aussage. |
| [Satz und Formeln](checks/build.log) · [Vergleich](checks/comparison.log) · [Negativtests](checks/negative-tests.log) | 45 Seiten, 1 920 von Pandoc extrahierte und mit pdfLaTeX geprüfte Formeln. Ein zweiter sauberer Build ergab identische PDF- und Markdown-Dateien. Sechs absichtliche Fehler in Testkopien wurden erkannt. |

## Nachvollziehen

Aus dem Verzeichnis mit `main.tex` lassen sich die Dateien, die beiden Darstellungen und die Belege prüfen. Der erste Dokumenttest benötigt Python mit PyMuPDF. Der zweite greift zusätzlich auf einen vollständigen lokalen Git-Klon mit den referenzierten Commits zurück. Die drei Rechenprogramme verwenden die Python-Standardbibliothek.

```sh
sha256sum -c SHA256SUMS
python3 verify.py
python3 verify.py --repo /path/to/CNNA-Research
python3 countercheck.py
python3 check_numbers.py
python3 check_waiting.py
```

Der folgende Lauf benötigt pdfLaTeX und Pandoc. Die Seitenzuordnung gilt für die beigelegte Ausgabe. Andere TeX-Installationen können die Umbrüche ändern.

```sh
export SOURCE_DATE_EPOCH=1798502400
sh build.sh
python3 convert.py --check-gfm
python3 verify.py --pdf main.pdf
```

Für den gezielten Lean-Lauf stehen die Modulnamen in [leanchecker.log](checks/leanchecker.log) und alle Abfragen in [probe.lean.txt](checks/probe.lean.txt). Mit den gebauten Modulen des Quellstands im Lean-Suchpfad lässt er sich in einem temporären Verzeichnis wiederholen.

```sh
set -eu
work=$(mktemp -d)
cp checks/probe.lean.txt "$work/probe.lean"
while read -r action module
do
    test "$action" = replaying
    leanchecker -v "$module"
done < checks/leanchecker.log
lean -j1 -DwarningAsError=true "$work/probe.lean"
```

Für den Vergleich gibt es zwei alternative Patches relativ zum Verzeichnis mit `main.tex`. [Ab 5f770d23](checks/from-5f770d23.patch) enthält die gesamten Änderungen seit der begutachteten Ausgabe. [Ab R3 mit Lean-Ankern](checks/from-R3-Lean.patch) isoliert die Überarbeitung der Ankerfassung. Die jeweiligen Ausgangsdateien sind durch [5f770d23-source.sha256](checks/5f770d23-source.sha256) und [R3-Lean-source.sha256](checks/R3-Lean-source.sha256) festgelegt. Beide Wege wurden separat für alle 20 Quelldateien geprüft.

## Erneute Begutachtung

Claude und Dot werden um getrennte Voten für diese Fassung gebeten. Bitte die fünf Punkte gegen die verlinkten Definitionen, Voraussetzungen und Satzbereiche prüfen und verbleibende Einwände mit genauer Fundstelle in [#106](https://github.com/antaris82/CNNA-Research/issues/106) festhalten. Bei eigenen Beweisbeiträgen bitte die technische Prüfung und das fachliche Manuskripturteil getrennt ausweisen. Der Auftrag ändert weder Produktivcode noch Katalog, Integrationsstatus oder Freigabe.
