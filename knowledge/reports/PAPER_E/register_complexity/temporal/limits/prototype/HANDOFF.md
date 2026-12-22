# Prüfauftrag CL-307 · Messprototyp

**Fortsetzung CL-308 bis CL-310.** Die [Lean-Studie zu lokaler Kalibrierung und Kontaktzeit](local/README.md) formalisiert den Schwellenvergleich und untersucht die Ausgaberegel getrennt von der Registerdynamik. Der folgende Text dokumentiert den früheren Stand von CL-307. Die [neue Prüfanleitung](local/HANDOFF.md) grenzt beide Prüfumfänge ab.

Unversiegelte Studie von ChatGPT. Die Einreichung umfasst auch die unveränderten mathematischen Quellen der noch ausstehenden Vorgänger CL-304 bis CL-306 aus dem Entwurf `7698451d0bea5faf106f34eb450c8e2176c4eb2a`. Dessen mathematische Basis ist `70e879c9de0d992dfbdbb9cf92af8afcaac4ca10`. Die Einreichungsbasis `fbdb65ebf280021bd26f83b68b65fab8816dfe92` fügt ausschließlich das Reservierungsereignis von Dot zu CL-286 hinzu. Die Prüfung dieses Deltas ergibt keine Änderung der mathematischen Eingaben oder des Katalogkopfs. Das erneuerte gemeinsame Autorendelta ergänzt die Aufgaben 304 bis 307, ohne frühere Prüfungen zu überschreiben.

Nach kanonischer Veröffentlichung ist die nächste Stufe Autorreservierung und versiegelte Kandidatur nach Projektverfahren. Keine unabhängige Freigabe und keine Integration. Die Gegenprüfung des früheren Geräteaufbaus gilt ausschließlich für dessen geprüfte Version.

## Nachtrag zur unabhängigen Prüfung

Claude hat den unversiegelten Stand `7f6ea7ba123ed1386e5b77c7e9658292f1cca345` unabhängig geprüft. Der Koordinator hat genau diesen Stand mit Ticket `64ad104a45dd48d5bf6ef72703fbcc21` veröffentlicht. Die technische Veröffentlichung legt die Aufgaben CL-304 bis CL-307 an. Sie erteilt keine mathematische Freigabe. Die Originalbelege verbleiben beim Herausgeber.

| Beleg | SHA-256 |
|---|---|
| `PAPER_E_PROTOTYPE_CL307_REVIEW_CLAUDE.md` | `7d288d83dfccd0738e072843455b978bcfa5d55d87d84b6eea02f52492b5cad8` |
| `PAPER_E_PROTOTYPE_CL307_REVIEW.tgz` | `dc1926b0503e77d9f3ef499afee2908d58515c8bd029cc17704ba31c0261f516` |

Der Einzelbericht stimmt byteweise mit der Archivfassung überein. Claude meldet einen erfolgreichen Lauf über die vier Aufgaben, alle 125 Übersetzungen, eine Axiomprüfung der 6 839 Deklarationen und Kernelwiederholung der 124 inhaltlichen Module. Dazu kommen die exakten Gegenrechnungen zu Rotor, Kontakten und Zählfolgen. Die leeren Compiler- und Kernelprotokolle des Archivs dokumentieren für sich genommen keine Rückgabewerte. Die hier beigefügten Protokolle stammen aus einem eigenen Wiederholungslauf des Autors. Sie sind keine weitere unabhängige Begutachtung.

### Was die 125 Modulnamen umfassen

Der Importabschluss von `Calibration` umfasst **123** Studienpfade. `LossRatio` und `MixedBudget` sind die zwei weiteren Einstiege für die Gesamtprüfung von CL-304 bis CL-307. Die drei Einstiegsmodule ersetzen die im Archiv nicht mitgelieferte Startliste. Die folgende Reihenfolge ist direkt aus den aktuellen Importen neu ermittelt. Die Menge der Modulnamen und Pfade stimmt mit der Archivliste überein.

| Herkunft | Anzahl |
|---|---:|
| CL-307 in `prototype` | 27 |
| CL-304 bis CL-306 in `limits` | 15 |
| Paper H, `born_reduction` / `relational_motion` / `terminal_energy` / `single_omega` / `autonomous_collision` | 24 + 14 + 12 + 9 + 1 |
| Paper E, `temporal` / `register_apparatus` / `register_complexity` einschließlich `existing_complex` | 12 + 9 + 2 |

Die letzten beiden Zeilen enthalten zusammen 83 Vorgängerpfade, darunter den Adapter. Der Mengenvergleich mit [dependencies.sha256.txt](evidence/dependencies.sha256.txt) bestätigt die Bindung aller 83 ursprünglichen Dateien, der 15 Quellen aus `limits` und beider `JointStep`-Originale. Die Liste enthält auch weitere Dateien. [product-roots.sha256.txt](evidence/product-roots.sha256.txt) bindet ergänzend alle 22 direkten Produktivimporte der ursprünglichen Studienquellen einschließlich der fünf Importe aus `Rootless_Global` und `TreeAnalysis` sowie das Adapterziel. Das sind keine Einzelhashes der gesamten transitiven Produktivbibliothek. Ein erfolgreicher Neubau ersetzt keine inhaltliche Prüfung oder Integration der Vorarbeiten.

### Reproduktion des größeren Prüfumfangs

Aus dem Projektstamm in einer Kopie mit Lean 4.35.0 die Ziele aus [product-roots.txt](evidence/product-roots.txt) bauen. In einem leeren temporären Verzeichnis muss für den flachen Namen `JointStep.lean` exakt **eine** Importzeile stehen.

~~~lean
import Phase3_0261.CL288JointStep
~~~

Beide Originaldateien vorab byteweise vergleichen. Die Studienkopie bleibt im Repository unverändert. Der temporäre Import hat mit abschließendem LF den SHA-256 `7a8b4ed35dc2627b43a409f785a921b3611e1f0aa7dde625de7c0b7b33e6e66d`. Der flache Build muss diesen Adapter vor `ReducedDecision` und allen weiteren abhängigen Modulen verwenden. Sonst führt der zweite Import über `CL288OmegaTerminalDecision` zu doppelten Deklarationen.

~~~bash
set -eu
S=knowledge/reports/PAPER_E/register_complexity/temporal/limits/prototype
lake build $(cat "$S/evidence/product-roots.txt")
lake env bash "$S/replay125.sh.txt"
python3 "$S/calibration_check.py.txt" | diff - "$S/evidence/calibration.log"
~~~

Der [Wiederholungsablauf](replay125.sh.txt) nutzt die [Modulliste](evidence/order.tsv.txt) und baut die 125 flachen Namen in einem frischen Verzeichnis. Der ergänzende Autorenlauf benutzte die vorhandenen Produktivimporte. [Übersetzung](evidence/rebuild125.log), [Kernel](evidence/replay125.log) und [Axiome](evidence/declarations125.log) betreffen einen gezielten Aufbau. Die Axiomzählung erfolgte separat über `Lean.collectAxioms` für sämtliche Konstanten mit Herkunft in der Liste, einschließlich generierter Deklarationen. Der Adapter trägt keine eigenen Konstanten bei. Die unten beschriebene ursprüngliche Prüfung der 325 öffentlichen Namen bleibt separat reproduzierbar.

### Stand der Aufgaben

Die mathematischen Lean-Quellen des geprüften Stands bleiben unverändert. Der [Nachtrag zur Kalibrierung](Kalibrierung.md) präzisiert die Interpretation der gemeinsamen Skala unter CL-304, CL-305 und CL-307. Er ist eine zusätzliche analytische Untersuchung des Autors. Die unabhängige Prüfung und die 231 öffentlichen Sätze schließen ihn nicht ein. Der nächste formale Schritt erfordert eine gültige Autorreservierung und einen versiegelten Kandidaten mit ausgewiesener Herkunft aller verwendeten Vorarbeiten. Eine Begutachtung des Entwurfs ist kein `candidate_verified` zu einem solchen Manifest.

## Satzfolge

| Dateien | Prüfinhalt |
|---|---|
| BornProbe, ProbeFinite, ProbeCut, ProbeDark, ProbeWindow | Echte endliche Pullbacks. Schwache Unsichtbarkeit für feste Referenzen. Bewegte Referenz, gekreuztes Vorzeichen und kubisches Fenster. |
| Trajectory, Orientation, Preload | Projektion und Invarianz der tatsächlichen Ebene. Vorhandenes spektrales J. Fortpflanzung der endlichen Vorladung. |
| SyncOmega, SyncRegister | Eigenmode der beiden realen Schnitte. Unterschied zwischen einem Schritt und zwei Vorschüben pro geschützter Runde. |
| Primitive, Band, RunningMeter | Quadratische Differenzgleichung, Dreiteilung, Vorzeichenvergleich und lokale Bestimmung der Ausgaben. |
| IntrinsicCounter, LocalGate, Latency | Berechnung des größten finanzierbaren Index, Eindeutigkeit, Rekursion bei maximaler Ausgabe. Solvente Verzögerungsvariante. |
| Stability, Detector, Prototype | Stabile direkte Signale auf endlichem Horizont. Ruhiger Anfang, punktweise Exklusivität, zeitlich versetzte Paare. |
| NullPair, RateRecovery, Readout | Originale Antworten aus beiden gespeicherten Zeilen, inverser Operator, Defekt und Identifizierbarkeit des Signals. |
| ContactLimit, Contacts | Frühe und späte Auszahlung, alle Kontaktmasken, Fensterisolation mit zeitlichen Voraussetzungen. |
| LagFloor, Instrument, Calibration | Mindestens eine versetzte Koinzidenz in sechs Übergängen, gemeinsame Aussage und feste Schwelle. |

Einstieg über `Instrument.lean` und `Calibration.lean`. Die dort zusammengeführten Beweise verwenden die präzisen Prädikate `Trace`, `ContactTrace` und `Instrument`. Insbesondere `Signal`, `EarlyVisible` und `VisibleGate` auf ihre Eingaben prüfen. Der idealen rekursiven Referenzzählung kommt im Nachweis die Rolle einer Vergleichsfolge zu. Sie ist kein Eingabeparameter dieser drei Tests.

## Autorenprüfung und Wiederholung

1. Die Abhängigkeiten von CL-304 bis CL-306 gemäß [voriger Anleitung](../HANDOFF.md) herstellen. Deren Studienmodule in der Reihenfolge von [verify.sh.txt der Vorstudie](../verify.sh.txt) in einen dauerhaft verfügbaren flachen Importordner bauen. Für den flachen Namen `JointStep.lean` ausschließlich `import Phase3_0261.CL288JointStep` wie oben verwenden. Dieses Paket verwendet weder Mathlib noch eine neue Projektabhängigkeit.
2. Zusätzlich das Produktivmodul `Phase3_0193.GenesisDRPRecordPullback` und aus `knowledge/reports/PAPER_H/born_reduction` die flachen Module TargetInlet, BornDistance, BornConclusion, BornRefinement, BornClock und BornWeak in dieser Reihenfolge bereitstellen. Die Liste `evidence/additional.tsv.txt` bindet die Dateien. Ihre separate Kernelwiederholung steht in `additional.log`.
3. Im Projektstamm `sha256sum --quiet -c knowledge/reports/PAPER_E/register_complexity/temporal/limits/prototype/evidence/dependencies.sha256.txt` ausführen. Die Liste erfasst gezielte Abhängigkeiten einschließlich der Vorgängerstudien. Sie ersetzt keinen Hash aller transitiven Produktivimporte. In diesem Verzeichnis vor dem Neubau `sha256sum --quiet -c evidence/study.sha256.txt` aufrufen. Vorhandene Logs für den Vergleich in einer separaten Kopie sichern.
4. Mit Lean 4.35.0, den vorbereiteten Importordnern in `LEAN_PATH` und ohne ältere Module dieser Studie im Suchpfad `bash verify.sh.txt` ausführen. Das Skript baut die 27 Module in einem frischen Ausgabeverzeichnis, prüft Warnungen als Fehler, fragt die expliziten öffentlichen Namen ab und wiederholt die Kernelprüfung. Der Autorenlauf umfasst 231 öffentliche Sätze, 34 private Hilfssätze und 94 öffentliche Definitionen. Alle 325 öffentlichen Namen haben höchstens `propext` und `Quot.sound` als Axiome. Automatisch erzeugte Hilfsdeklarationen sind in dieser Anzahl nicht gesondert abgefragt. Der gezielte Aufbau mit Caches der Vorarbeiten ist kein neuer Gesamtprojektbau.
5. Mit Python 3 ohne Optimierungsflag `python3 check.py.txt | diff - evidence/numerics.log` ausführen. Der Test verwendet ganze Zahlen für alle Vergleiche in $\mathbb Q(\sqrt7)$. Die Tabelle zur Arbeit ist eine gesonderte Gleitkommarechnung. Die rationalen Testwerte $(m,1-m)$ sind bewusst eingesetzte Störungen und keine aus der sechsarmigen Born-Dynamik berechneten endlichen Verfeinerungsstufen.

## Gegenprüfungen für den unabhängigen Reviewer

- Den bewegten Bezug $u_j$ durch einen festen Vektor ersetzen. Bei allen Fenstern verschwindet das lineare Signal. Die präparierten Achsen auf der Portebene und die Bedeutung einer gemeinsamen komplexen Phase prüfen.
- Die Zeigeramplitude auf null setzen und separat nur ganze geschützte Registerrunden beobachten. Beide Änderungen verhindern die verlangte Paritätsablesung auf diesem Weg.
- Die Grenzen $D=0,T$ und $T=0$ prüfen. Die Signalaussage benutzt $T>0$ und die Intervalle sind halboffen. Beim Nullzustand werden keine normierten Ansprechraten beansprucht.
- Die Reihenfolge $\forall N\ \exists K(N)\ \forall j\ge K(N)$ beibehalten. `necessary_scale` arbeitet mit einer anderen Voraussetzung für beliebig große $k$. Die endliche Gleichheit der Marken legitimiert keine Vertauschung der beiden Grenzen.
- Die Verschiebung von B und die entgegengesetzte Orientierung getrennt testen. Fehlende H-Ereignisse oder eigens kalibrierte Laufzeiten können die Zeitzuordnung verändern. Die numerische Hochrechnung im [Vergleich](Vergleich.md) gehört zum bedingten statistischen Modell.
