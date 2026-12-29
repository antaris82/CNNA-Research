# Prüfung am exakten Quellstand

Die Programme erwarten Python 3.13, Git, den vollständigen Git-Verlauf des Projekts und den lokal aufgebauten Katalog. Sie verändern keine Einträge im Produktionskatalog. Mit den folgenden Befehlen lässt sich das Dossier aus dem Prüfzweig neben dem isolierten Ausgangsstand lesen. Im Stammverzeichnis des Prüfzweigs beginnen. Das temporäre Verzeichnis muss für die Dauer der Prüfung erhalten bleiben.

```bash
set -eu
D="$PWD/knowledge/reports/R2_REVIEW_20261229"
T=$(mktemp -d)
git fetch origin main publication/control
git cat-file -e 1561ae0a2483b1a05d80cdf442895436fa611bf0:state.json
git worktree add --detach "$T/after" d78726ea42cc091791aaee126b2063b10414bc37
git worktree add --detach "$T/before" 0ce7e2660cc039ca4e8e85c3fb34525fda776fbe
(cd "$T/before" && python3 knowledge/validate_review.py preflight)
cd "$T/after"
python3 knowledge/validate_review.py preflight
python3 "$D/check_catalogue.py.txt" "$T/before/knowledge/RESEARCH.sqlite"
python3 "$D/audit_delta.py.txt" "$T/inventory"
python3 "$D/check_host.py.txt" "$T/inventory"
python3 "$D/check_examples.py.txt"
python3 "$D/paper_view.py.txt" --inventory "$T/inventory" --export "$T/Redaktion.sqlite"
python3 "$D/paper_view.py.txt" --inventory "$T/inventory" --paper E
```

Für einen schnellen Einstieg genügen der aktuelle Katalog und `python3 "$D/paper_view.py.txt" --paper G`. Für den umfassenden Vergleich wird die Steuerhistorie [`1561ae0a`](https://github.com/antaris82/CNNA-Research/tree/1561ae0a2483b1a05d80cdf442895436fa611bf0), Generation 1279, verwendet. Die Skripte setzen aktivierte Python-Assertions voraus. Beim Export muss der Dateiname neu sein. Die Skripte verwerfen eine abweichende Kennung, einen abweichenden Status, Hash oder eine unvollständige Bindung.

## Was die Skripte prüfen

- `audit_delta.py.txt` führt jeden Commit auf die veröffentlichte Charge oder den Wartungsvorgang zurück. Es erstellt `commits.tsv`, `events.tsv`, `modules.tsv`, `endpoints.tsv`, `attempts.tsv` und `receipts.tsv`. Die [Sollwerte](inventory.sha256) binden den Inhalt. Bei jedem der 6.277 Anker wurden Dateihash, Pfad, Name, Typ- und Werthash mit dem betreffenden Export abgeglichen. Der Abgleich zählt 26.708 Konstantenzeilen in 512 Modulen. 4.666 Anker sind Theoremdeklarationen. Der Rest besteht aus Definitionen und weiteren Deklarationsarten.
- `check_catalogue.py.txt` vergleicht den aufgebauten Katalog, die Einträge aller 33 Migrationsschritte, die Hostexporte und die Quellhashes aller 3.427 nativen und 719 Vergleichsmodule. Ohne optionalen Basispfad prüft das Programm nur den Endstand. `transitions.tsv` enthält beide Seiten.
- `check_host.py.txt` liest die archivierten, hashgebundenen Protokolle. Alle 512 neuen Modulnamen kommen in erfolgreichen Kernelprotokollen vor. Bei den 4.666 ausgewiesenen Theoremankern haben 106 keine Axiome, 18 nur `propext`, 392 nur `Quot.sound` und 4.150 beide. Diese Zahlen sind keine Anzahl unabhängiger mathematischer Resultate.
- `check_examples.py.txt` prüft 756 Winkelkonfigurationen, 4.088 Kombinationen aus Auswahl und Tiefe, 9.984 Intervallvergleiche, 399 Identitäten zur Primzahlzählung und 8.190 binäre Wörter sowie die beiden Zahlenreihen aus Tabelle 1 von E. Die Tests verwenden Brüche. Dezimalangaben dienen der Anzeige. Die endlichen Tests ergänzen die analytischen Herleitungen.
- `paper_view.py.txt` liest `RESEARCH.sqlite` über `mode=ro`. Der Export enthält nur die neue Prüfsicht und die zugehörigen Nachweise. Es entsteht keine zweite verbindliche Ausgabe des Forschungsbestands.

## Beispielabfragen in der exportierten Datenbank

```sql
SELECT destination, role, id, status, section, finding, test
FROM editorial WHERE destination='H' ORDER BY role DESC, id;

SELECT id, module, declaration, path, first, last, statement
FROM citations WHERE id='CL-324' AND declaration LIKE '%full_orbit_rate';

SELECT id, claim, role, manifest FROM delta_attempts WHERE id='CL-327';

SELECT paper, COUNT(*) AS items, SUM(anchors) AS anchors
FROM papers GROUP BY paper ORDER BY paper;
```

`papers` zählt je Kennung genau einmal. `editorial` und `paper_endpoints` wiederholen Querverweise absichtlich. Für Teilbefunde ohne registrierten Anker führt `source` zum abgelegten Bericht. Die ursprüngliche Fassung der festen Kopplung in [CL-327](../../../candidates/CL-327/df8d8a43c5a64691b76c95d468c348e2/src/BridgeNoGo.lean#L42) und der jüngere Versuch zum zweiten Kontakt dürfen nicht unter einer einzigen Beweisfassung zusammengefasst werden.

## Prüfstände und Wiederholung der Änderungen

| Manuskript | SHA-256 der Textgrundlage | Anwendung auf einer Kopie |
|---|---|---|
| A EN vom 29.12. | `ad63c08f24d7c1c83abd61b993a06644548b6952d309dd729bafc3dfc447293f` | Drei englische Einfügungen. Die private Fassung wird hier nicht neu veröffentlicht. |
| D1 EN, `f25b0075` | `4541d0fce696c7b590e2be6d0d1980f781948987e5345f24dbd3343872ca8529` | `patch -p1 --fuzz=0 < "$D/D1.patch"` neben der TeX-Datei |
| E R2, `Manuscript.md` | `a99ba645e84a1660608ac89d3ae2d2abb175da393e90397eaa96a74aee9a4a23` | `patch -p1 --fuzz=0 < "$D/E.patch"` neben der Markdown-Datei |

Alle drei Änderungen ließen sich ohne unscharfe Zuordnung anwenden. Zwei XeLaTeX-Durchläufe je englischer TeX-Fassung ergaben 41 Seiten für A und vier für D1. Die PDF-Seiten der bisherigen Indizes sind deshalb an die jeweilige Ausgangsausgabe gebunden. E wurde als Markdown-Vorschlag geprüft. Die Ausgabe R2 und ihre archivierten Prüferberichte sind unverändert.

Für A und D1 wurden die neun Zusatzmodule mit Warnungen als Fehler unter Lean 4.35.0 kompiliert und je Modul durch `leanchecker` erneut geprüft. Die 1.549 bereits kompilierten Abhängigkeiten aus dem lokalen A-Bestand wurden erst nach Vergleich der Quelldateien mit dem geprüften Stand wiederverwendet. `#print axioms` ergab für die vorgegebenen 769 Bestands- und 75 Zusatznamen wieder dieselben 844 Profile, davon 134 axiomfrei, 26 nur mit `propext`, 121 nur mit `Quot.sound` und 563 mit beiden. Das ist eine Namensprüfung der vorgegebenen Auswahl. Sie sagt nichts über eine vollständige semantische Deckung aller Prosaaussagen aus.

**Grenze des erneuten Laufs.** Beide Kataloge wurden erfolgreich neu aufgebaut. Der kombinierte Neuaufbau von Lean-Abhängigkeiten und der Gesamtbefehl `build.py --verify-only` erreichten in dieser Umgebung wegen Speicherabbrüchen keinen vollständigen Abschluss. Die statische Import- und Schichtprüfung für 3.427 Module lief durch. Die Dateihashes, Katalogkonsistenz, Migrationsbelege und die gebundenen Kernel- und Axiomprotokolle wurden zusätzlich separat geprüft. Es wird kein neuer vollständiger Build aller 512 Module und kein neues Veröffentlichungsgate behauptet.
