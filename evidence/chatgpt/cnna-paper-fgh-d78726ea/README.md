# CNNA · Paper F, G und H

**Prüffassungen vom 29. Dezember 2026** · [Quellstand d78726ea42cc091791aaee126b2063b10414bc37](https://github.com/antaris82/CNNA-Research/tree/d78726ea42cc091791aaee126b2063b10414bc37) · [Prüfplan für Dot und Claude](Pruefplan.md)

| Text | PDF | LaTeX | Primäre Prüffrage |
|---|---|---|---|
| F · What does a register count? | [10 Seiten](CNNA_Paper_F_EN.pdf) | [TeX](CNNA_Paper_F_EN.tex) | Welche Information genügt für eine Marke, eine gespeicherte Messung und eine positive Energiefreisetzung? |
| G · Which structures fit together? | [9 Seiten](CNNA_Paper_G_EN.pdf) | [TeX](CNNA_Paper_G_EN.tex) | Welche Zustände, Operatorrelationen und Zeitentwicklungen gelten in derselben Darstellung? |
| H · When does a view keep time? | [11 Seiten](CNNA_Paper_H_EN.pdf) | [TeX](CNNA_Paper_H_EN.tex) | Wann bestimmen regionale Daten die Zukunft, und was übersteht einen Wechsel der Auflösung? |

Der Zweig enthält ausschließlich Manuskripte und Prüfmaterial. Es gibt keine Änderung am produktiven Lean-Code, an den Wissensereignissen oder am Freigabestatus. Die gesonderte Prüfung durch Dot und Claude steht aus.

## Drei Stellen für den Einstieg

- **F, §§5 und 7.** Der reine Rotor und die orientierte Nachbarreferenz ergeben an derselben Präparation verschiedene Energiedifferenzen. Die Tabelle der aufeinanderfolgenden H17-Registerwerte gilt für den idealen Lauf. Bei der Auslösung mit positiver Reserveentladung ist zusätzlich der Zustand des Energievorrats wesentlich. F23 und F24 gehören zum partiellen Kandidaten CL-331.
- **G, §§3–6.** Jeder endliche Test des Außencharakters besitzt einen gemeinsamen Vektorzeugen. Einen Vektor für alle Tests gibt es auf dem Ausgangsträger nicht. Der Grundzustand auf der eingeschränkten Leiter wird durch eine weitere Bedingung bestimmt. An der endlichen Kommutatorgrenze ist der fehlende Randterm direkt sichtbar.
- **H, §§3, 7 und 8.** Ein einzelnes Kind und der vollständige Stern haben verschiedene Vorhersageregeln. Die beidseitige Begrenzung der Ausgabewirkung entscheidet über den starken Grenzwert. Der Wechsel der lokalen Ebene und die eigentliche Bewegung innerhalb der neuen Ebene müssen bei einer Differenzenbildung getrennt werden.

## Prüfumfang

| Paper | Ankergruppen | Quellverweise | Zitierte Module | Module mit lokalem Kernel-Replay und Axiomprobe | Verweise in diesen Modulen |
|---|---:|---:|---:|---:|---:|
| F | 30 | 175 | 71 | 45 | 106 |
| G | 19 | 108 | 35 | 31 | 100 |
| H | 33 | 225 | 73 | 54 | 154 |
| Gesamt, Module dedupliziert | 82 | 508 | 178 | 129 | 360 |

Die 508 Verweise bezeichnen 507 verschiedene Deklarationen. F und H teilen die Paketidentität `CNNA.ModeClock.packet_clock`. Die 360 lokal geprüften Verweise enthalten entsprechend 359 verschiedene Deklarationen. Die Axiomproben ergaben höchstens `propext` und `Quot.sound`. Das Sammelprotokoll enthält die erfolgreichen Läufe und ihre Eingaben. Die lokalen Wiederholungen betreffen 85 registrierte Module, 38 Studienmodule und sechs Module des isolierten Kandidaten zu CL-209. 90 dieser 129 Module wurden hier übersetzt. Für 39 wurden vorhandene, gegen die Quelldateien und die projektinternen Importe abgeglichene Objekte erneut vom Kernel geprüft.

| Kennung im PDF | Verweise | Bedeutung |
|---|---:|---|
| N | 311 | Registrierte native Quellen. Alle 311 Namen samt Modul, Art, Typ- und Werthash im gespeicherten Kernel-Export abgeglichen. Der Export ist ein Beleg eines früheren Laufs. |
| D | 136 | Forschungsentwürfe außerhalb der Registrierung. Die sechs ohne neue lokale Wiederholung haben eigene Studiennachweise. Das betrifft insbesondere den Umkehrschluss des Tiefenkriteriums und den reversiblen Drei-Orte-Controller. |
| C | 53 | Isolierte Kandidaten. Stellen und vorhandene Axiom- und Replayprotokolle abgeglichen. CL-209, 290, 293, 299 und 331 sind am Quellstand partiell. |
| M | 8 | Vier Module der separaten Mathlib-Brücke. Quelltext und Katalog wurden abgeglichen. Hier gab es keinen neuen Mathlib-Build. |

Die Zuordnung einer Deklaration zu einem Absatz trägt so weit wie ihre tatsächliche Signatur mit den im Namespace mitgeführten Voraussetzungen. Ein Quellanker bescheinigt weder eine neue analytische Herleitung noch die physikalische Modellwahl. Das gilt besonders für G §§6–7, den Projektornormschluss in H §8 und die analytischen Vergleiche in H §10.

### Prüfdaten

- [Alle Quellen und Deklarationen](audit/anchors.tsv) mit Gruppe, fachlicher Zuordnung, Pfad, Zeile, qualifiziertem Namen, Quellhash und kompaktem Deklarationsauszug. Abschnittsvariablen und implizite Voraussetzungen sind zusätzlich im Original oder in der elaborierten Signatur zu lesen.
- [Modulprotokoll](audit/checks.tsv), [Signaturen und Kernel-Ausgaben](audit/lean.log), [Axiomresultate](audit/axioms.tsv), [gezielter Lake-Build](audit/lake.log) und [unabhängige Kontrollrechnungen](audit/controls.log).
- [Inventar](audit/registered.tsv) mit 3.427 nativen und 719 Vergleichsmodulen. Alle 4.146 Dateien stimmen bytegenau mit den im Katalog gespeicherten Quellhashes überein. Das ist eine Vollständigkeitsprüfung des registrierten Bestands. Die fachliche Detailprüfung konzentriert sich auf die Manuskriptaussagen.
- [186 Problemprofile](audit/profiles.tsv), [414 Änderungseinträge](audit/changes.tsv) und [Importgraph](audit/closure.tsv). Die ursprüngliche Zuordnung umfasst P01–P138. Bei den späteren Profilen wird diese historische Tabelle nicht fortgeschrieben. Identische Anker und thematische Beziehungen sind eigene Spalten. Die 82 Gruppen sind eine Auswahl aus dem Gesamtbestand. Ein nicht zitierter Eintrag gilt weder als widerlegt noch als erledigt.
- [Kataloglauf](audit/rebuild.log), [Extraktion](audit/catalogue.log), [Quell- und PDF-Prüfung](audit/verify.log) und [Prüfsummen](SHA256SUMS).

### Grenzen des Laufs

Der unveränderte Datenbankaufbau wurde wegen Speichermangels abgebrochen. Anschließend wurden die Katalogdaten mit einer [speichersparenden Ausführung](audit/compact_replay.py) der vorhandenen Routinen ausgelesen. Sie teilt identische Zeichenketten, liest große Exporte und Anker schrittweise und gibt temporäre Indizes früher frei. Die 414 Einträge wurden mit null gemeldeten Konflikten rekonstruiert. Dies ist ein diagnostischer Lauf außerhalb des offiziellen Gates.

Der gezielte Lake-Build für `Phase3_0261.CL288FirstEventTreeN` war erfolgreich. Weitere Module wurden mit Lean 4.35.0 und Warnungen als Fehler direkt in einer getrennten Umgebung gebaut. Wiederholte SIGKILL-Abbrüche einzelner Prozesse begrenzen den lokalen Nachweis. Es gab keinen vollständigen Projekt-Build, kein vollständiges `lake check` und keine neue Serienfreigabe. Ein gemeinsamer Import älterer Studien und späterer integrierter Varianten kann denselben Deklarationsnamen doppelt einführen. Insbesondere wurden `O6TwoGapReturnDraft` und `BandLock` deshalb getrennt geprüft. Das ist eine Aussage über die Importumgebungen. Eine gemeinsame ausführbare Theorie aller Studien ist damit nicht bewiesen.

## Wiederholung

Die folgenden Befehle setzen ein vollständiges Repository mit der angegebenen Revision oder dem unveränderten Prüfzweig voraus. Im ZIP liegen die Prüfdateien auf der obersten Ebene. Im Zweig liegen sie unter `evidence/chatgpt/cnna-paper-fgh-d78726ea`. Aus diesem Verzeichnis heraus kann der Pfad zur Wurzel über Git ermittelt werden. Beim entpackten ZIP ist ROOT auf einen separaten Checkout zu setzen.

```bash
ROOT="$(git rev-parse --show-toplevel)"
sha256sum --quiet -c SHA256SUMS
python3 audit/verify.py "$ROOT"
python3 audit/controls.py
python3 audit/verify.py "$ROOT" --pdf
python3 audit/replay.py "$ROOT" F02
```

Der optionale PDF-Test verwendet PyMuPDF. Die übrigen Python-Tests benötigen die Standardbibliothek. Die letzte Zeile verlangt die Projekt-Toolchain Lean 4.35.0 samt Lake und leanchecker. Mit `--library PFAD` kann ein bereits unabhängig validierter nativer Objektbaum genutzt werden. Der [Einzeltest F02](audit/replay-example.log) wurde mit einem solchen Baum zusätzlich über das mitgelieferte Skript wiederholt. Ein vollständiger neuer Lauf ohne diese Option baut die benötigten nativen Projektmodule über Lake. Der Skriptaufruf akzeptiert mehrere Ankergruppen oder die Buchstaben F, G, H. Erfolgsstatus setzt alle angeforderten Wiederholungen voraus.

`replay.py` behandelt N, D und den separat hinterlegten 65-Modul-Stand von CL-209. Der Importgraph dafür hat 2.186 Module. Die lexikalische Suche darin fand nach Ausblenden von Kommentaren und Zeichenketten keine Vorkommen von `sorry`, `admit`, `native_decide`, `axiom` oder `Classical.choice` und keine Mathlib-Importe. Für weitere Kandidaten und den Mathlib-Vergleich meldet das Skript die separaten Verzeichnisse und beendet sich mit Status 2. Die genauen Wiederholungsdateien der Kandidaten stehen in der Spalte additional_evidence von [checks.tsv](audit/checks.tsv). Für die vier M-Module ist das Lake-Projekt unter `CONTINUUM_RESEARCH/MATHLIB_BRIDGE` maßgeblich.

Für einen unabhängigen regulären Kataloglauf in einer separaten Arbeitskopie mit vollständiger Historie gelten folgende Befehle.

```bash
(cd "$ROOT" && python3 -E -s -B knowledge/review.py rebuild)
python3 audit/catalogue.py "$ROOT" /tmp/cnna-fgh-review-catalogue
```

Vergleichsgrundlage für die erzeugten Tabellen ist die festgelegte Revision. Die Manuskripte wurden mit Tectonic 0.17.0, XeTeX und Latin Modern erzeugt. Alle drei TeX-Dateien sind einzeln kompilierbar. Der Linktest kontrolliert die Ziele auch im PDF.

## Vergleichstexte

- [Foundation, festgelegte Fassung](https://github.com/antaris82/b-ary_tree/tree/402f8eb9f724ab6bcdadc884c2a739bef78705ce/Topics/Foundation/paper) und [Paper A, englische Prüffassung](https://github.com/antaris82/CNNA-Research/blob/ea92ffe21dfcae811c7cb44f69da6bea43f00f00/evidence/chatgpt/cnna-paper-a-handedness-a8409e63/CNNA_Paper_A_EN.tex).
- D1, „Von der Haar-Spur zum Siebprodukt“, Entwurf vom 28. Dezember 2026. SHA-256 der herangezogenen TeX-Datei `0a88233ae69fa23aa025d591db2670cc0c62bb018c2dc81be9cb3cf2d5e25279`. Der Übergang in G15 verwendet die Einzelbreite und den normierten Rest.
- [Paper E, Prototyp R2 vom 24. Dezember](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_E/two_channel_prototype/Manuscript.md), [Paperplan](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PAPER_PLAN.md) und [Schnittstellen der Serie](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_INTERFACES.md).
