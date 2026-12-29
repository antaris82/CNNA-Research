# Paper D2 R2 · Reversible Steps and Regional Memory

29. Dezember 2026 · Herausgeber Jan Seeck · Manuskript und neue Beweisentwürfe von ChatGPT

[Englische Lesefassung](CNNA_Paper_D2_R2_EN.md) · [LaTeX](CNNA_Paper_D2_R2_EN.tex) · [Antworten und Prüfplan](REVIEW_R2.md) · [Lean-Quellen](D2) · [Deklarationen](declarations.tsv) · [Quellverweise](checks/links.tsv)

## Was R2 ändert

Satz 8 erhält eine engere Fehlerschranke und einen zweiten Beweis über gemeinsame Unterteilungen. Korollar 11 vergleicht die relativen Kosten für jede Breite mit der skalierten Sehnensumme. Der Beweis von Satz 12 setzt in jedem Austausch einen Winkel auf den endgültigen Mittelwert. Er endet nach endlich vielen Schritten und erfasst alle Windungszahlen.

Die Leserfassung enthält die gleichen 13 nummerierten Resultate, 21 Abschnitte und drei Anhänge wie die TeX-Quelle. Das Pfeildiagramm ist in Markdown durch die ausgeschriebenen Abbildungen ersetzt. Bei widersprüchlicher Darstellung gilt die LaTeX-Quelle.

## Geltungsbereich der Prüfung

| Gegenstand | Beleg |
|---|---|
| [R1](https://github.com/antaris82/CNNA-Research/tree/caadc2cb7e8c2d2cc5ed37e0071512d9ee1c9729/evidence/chatgpt/paper-d2-d78726ea) | [Claude](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8177824582), [Dot fachlich](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8178562837), [Dot technisch](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8178819355) |
| [Projektstand](https://github.com/antaris82/CNNA-Research/tree/d78726ea42cc091791aaee126b2063b10414bc37) | Neuer Quellenabgleich von 487 Einträgen aus 148 Dateien. Die alten Hostnachweise betreffen 436 native Namen und 127 Module. Für 51 Mathlib-Namen blieb es in R2 beim Quellenvergleich. |
| [Neue Lean-Quellen](https://github.com/antaris82/CNNA-Research/tree/7f3a68dcd6b86575117be0814d0981509d408ebe/evidence/chatgpt/paper-d2-r2-caadc2cb/D2) | Sechs Entwürfe mit 133 expliziten Deklarationen, davon 93 Theoreme. Import- und Textprüfung erfolgt. Kompilation, Kernel und Axiome offen. |
| [Manuskriptabgleich](checks/source_review.json) | 288 Verweise in gleicher Reihenfolge. 638 Inline-Formeln und 55 abgesetzte Formeln stimmen nach Normalisierung überein. Drei Symbole in Literaturtiteln sind in Markdown als Text gesetzt. |
| [Gegenrechnungen](checks/examples.json) | In V8 ausgeführt. Die Testquelle ist [hier](checks/examples.js) enthalten. |
| PDF | Wegen Ausfall der lokalen Umgebung noch kein Satzlauf. Der Hostauftrag enthält Satz und Sichtprüfung. |

Die neue Arbeit liegt ausschließlich auf einem Evidenzzweig. Das Verzeichnis D2 ist eine isolierte Kopie für die Manuskriptprüfung. Es gibt keine Änderung an main, control, Produktionsimporten, Katalog, Reservierungen oder CL-Status. Die unveränderlichen Quellen der neuen Anker stehen im Elterncommit. Die frühere Kennzeichnung A wurde für die drei Resultate durch P ersetzt. P bedeutet Papierbeweis mit beigefügtem, noch unbestätigtem Lean-Entwurf.

## Für den Host

Aus dem Verzeichnis dieses Dokuments im exakten Prüfcommit ausführen. Die Werkzeugkette ist Lean 4.35.0. Alle temporären Lean-Dateien entstehen in einem neuen Arbeitsordner. Die Prüfskripte sind mitzuliefernde Werkzeuge, ihr Lauf ist kein bereits erzieltes Ergebnis.

```sh
sha256sum --check SHA256SUMS
python3 -B verify.py
node checks/examples.js
python3 -B run_host.py
```

Der letzte Aufruf prüft die fünf eigenständigen Module und baut für D2.Native die Abhängigkeit Phase3_0269.HeldBudget. Bei geprüftem, zum Quellbaum passendem Bestand kann der Host stattdessen CNNA_VERIFIED_LEAN_PATH setzen und `python3 -B run_host.py --reuse-host` ausführen. Die Herkunft der OLeans ist mitzuliefern. Das Skript protokolliert erste Übersetzungsfehler, Warnungen und blockierte Folgeimporte. Jede Warnung und jedes zusätzliche Axiom ist ein offener Befund. Status und Rohlogs einzeln prüfen. Für die zusätzlichen Bestandsnamen in [bridge.tsv](checks/bridge.tsv) bitte eigene #check- und #print-axioms-Abfragen im Projektkontext durchführen. CL-209 und CL-297 bleiben getrennte Versuche.

Für den Satz mit Latin Modern und Unicode-TeX aus einem sauberen Arbeitsverzeichnis ausführen.

```sh
xelatex -no-shell-escape -halt-on-error -interaction=nonstopmode CNNA_Paper_D2_R2_EN.tex
xelatex -no-shell-escape -halt-on-error -interaction=nonstopmode CNNA_Paper_D2_R2_EN.tex
python3 -B verify.py --pdf
```

Der PDF-Test verwendet PyMuPDF. Bei einer anderen TeX-Umgebung bitte die gewählte Variante dokumentieren. Alle Seiten auf Überläufe, Schriftzeichen, Kopfzeilen, Beweisumbrüche und abgeschnittene Links prüfen. PDF, Protokolle, Prüfcommit und SHA-256 im Ergebniszweig hinterlegen. Änderungen an einer Kopie benötigen einen eigenen Commit und einen neuen Prüflauf.
