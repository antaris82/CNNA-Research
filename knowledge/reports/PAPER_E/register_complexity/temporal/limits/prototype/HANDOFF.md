# Prüfauftrag CL-307 · Messprototyp

Unversiegelte Studie von ChatGPT. Die Einreichung umfasst auch die unveränderten mathematischen Quellen der noch ausstehenden Vorgänger CL-304 bis CL-306 aus dem Entwurf `7698451d0bea5faf106f34eb450c8e2176c4eb2a`. Dessen mathematische Basis ist `70e879c9de0d992dfbdbb9cf92af8afcaac4ca10`. Die Einreichungsbasis `fbdb65ebf280021bd26f83b68b65fab8816dfe92` fügt ausschließlich das Reservierungsereignis von Dot zu CL-286 hinzu. Die Prüfung dieses Deltas ergibt keine Änderung der mathematischen Eingaben oder des Katalogkopfs. Das erneuerte gemeinsame Autorendelta ergänzt die Aufgaben 304 bis 307, ohne frühere Prüfungen zu überschreiben.

Nach kanonischer Veröffentlichung ist die nächste Stufe Autorreservierung und versiegelte Kandidatur nach Projektverfahren. Keine unabhängige Freigabe und keine Integration. Die Gegenprüfung des früheren Geräteaufbaus gilt ausschließlich für dessen geprüfte Version.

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

1. Die Abhängigkeiten von CL-304 bis CL-306 gemäß [voriger Anleitung](../HANDOFF.md) herstellen. Deren Studienmodule in der Reihenfolge von [verify.sh.txt der Vorstudie](../verify.sh.txt) in einen dauerhaft verfügbaren flachen Importordner bauen. Vorhandene Produktivimports einschließlich des Adapters für JointStep beachten. Dieses Paket verwendet weder Mathlib noch eine neue Projektabhängigkeit.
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
