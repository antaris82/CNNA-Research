# CNNA · Relationale Zeit, Bewegung und Messung

**Native Nachfolgestudien:** [TreeN-Umbau mit Prüfprotokoll](native_port/README.md). Die zwei ursprünglich nichtnativen Vergleichsrechnungen haben jetzt native Fassungen mit 119 öffentlichen Studien- und Hilfssätzen sowie 26 Kontrollsätzen. Diese sind unversiegelt und noch nicht integriert; die historischen 342 Theoreme sind davon getrennt zu zählen.

**21. Dezember 2026 · Paper H mit Anschlüssen an A bis G · offene Forschungsaufgaben CL-283 bis CL-294**

[Uhren und Bewegung](CLOCK_MOTION.md) untersucht Änderungen des Taktes, relative Geschwindigkeiten, Energiezufuhr und die Grenzen einer Trägheitsdeutung. [Ω-Prozess und Einzelauswahl](CNNA_Omega_Prozess.md) untersucht die Eingänge aus dem Außenraum und ihre Wirkung auf Energiespur, Interferenz und Messung. [Quellenprüfung](analysis/prior.md) ordnet die vorhandenen Intervalle, Boosts und Hindernisse ein.

Die beiden Studien verwenden denselben benannten Energieträger. Die erste untersuchte Verschaltung mit sechs Armen speist ein Gedächtnis. Die zweite koppelt zwei gegenläufige Modenfamilien fortlaufend. Dass beide als Regime derselben aus Ω ausgezeichneten Dynamik auftreten, bleibt eine Teilfrage von CL-213. Die hier entwickelten Beispiele prüfen die Tragfähigkeit der Begriffe. Sie enthalten gewählte Kopplungen und Präparationen.

## Welche Ergebnisse sind wie weit gesichert?

- **Lean (unversiegelte Studien; zwei nichtnative Vergleichsrechnungen).** Bei gleicher Energiegeschichte können verschiedene vorgegebene Außenphasen zu entgegengesetzten exklusiven Ausgängen führen. Eine bestimmte Änderung des Quelltakts hat einen exakten Zusatzaufwand. Eine gemischte Vergleichsrechnung (`OmegaCell.lean`, native Energiedrehungen mit eingebauter `Int`-/`Nat`-Indizierung) realisiert die Bewegung eines ganzen Pakets für jeden vorher festgelegten endlichen Horizont. Am reellen Modensymbol liefern zwei Ablesungen reziproke Faktoren mit konsistentem paarweisem Vergleich. Beim Addieren von Moden entsteht ein Streuterm.
- **Analytisch.** Die Phasenantwort der Nachbardrehung erfüllt das relativistische Gangverhältnis. Andere Ablesungen trennen sich bei endlicher Schrittweite. Im angegebenen langwelligen Grenzfall stimmen drei Uhren asymptotisch überein. Eine lokale zusätzliche Kopplung kann unter anschließender freier Entwicklung eine dauerhafte Drift mit wachsender Breite erzeugen.
- **Offen.** Physische Auswahl von Schaltung und Uhr, Bindung des bewegten Objekts, Bilanz eines autonomen Gebers, Lorentzkovarianz der gesamten Dynamik, Auswahl eines Messergebnisses und dessen Häufigkeitsgesetz. Die Rechnungen sind keine empirische Bestätigung.

## Zuordnung zur Forschungsdatenbank

Alle Einträge sind als offene Prüfaufgaben angelegt. Auch ein bereits ausgeführter Teilbeweis benötigt eine unabhängige Prüfung und gegebenenfalls weitere Sätze. Die Tabelle ändert keine Paper-Freigaben.

| Aufgabe | Federführung | Anschlüsse | Ausgangspunkt und verbleibende Prüfung |
|---|---|---|---|
| CL-283 | D2 | A, D1, E, H | [Sechs Arme](analysis/native.md) · Zulauf und Realisierbarkeit ganzer Folgen |
| CL-284 | E | D2, H | [Gegenläufige Anzeigen](analysis/controls.md) · Präparation und globale Symmetrie |
| CL-285 | H | B, D2, E | [Restbudget](analysis/controls.md) · physisch verfügbare Außenenergie begrenzen |
| CL-286 | F | B, D2, E, H | [Fenster und Phasen](analysis/phase.md) · relative Kalibrierung und Fehlerschranken |
| CL-287 | E | D2, F, H | [Spiegelvergleich](CNNA_Omega_Prozess.md) · Überlappung und verbleibende aktive Amplitude |
| CL-288 | B | E, H | [Erster geschützter Vorsprung](analysis/event.md) · logische Stärke, Frist und Rückwirkung |
| CL-289 | D2 | E, F, H | [Taktkosten](analysis/inlet.md) · erhaltener Zulauf und Ende der Anregung |
| CL-290 | H | D2, E, G | [Freie Drift](analysis/flight.md) · Schwerpunkt, Breite, Zeitversatz und Lagebegriff |
| CL-291 | D2 | A, D1, H | [Ω-Wort](analysis/cell.md) · Wahl der Kopplung und kontrollierte unendliche Fortsetzung |
| CL-292 | H | B, C, D1, D2, F | [Modenvergleich](CLOCK_MOTION.md) · Nachbaruhr, Paarvergleich und Übertragung auf Pakete |
| CL-293 | F | B, D2, H | [Gangraten](analysis/dispersion.md) · Auswahl des Uhrenoperators und gemeinsame Skalierung |
| CL-294 | H | D1, D2, E, F, G | [Lokaler Puls](analysis/dispersion.md) · gerichteter Geber, Rückstoß und Trägheitsmaß |

## Prüfstand und Reproduktion

Die ursprüngliche Quellensichtung und der erste Lauf der 14 Prozessmodule beziehen sich auf `6e926761`. Die vollständige neue Serie wurde auf [1860153e](https://github.com/antaris82/CNNA-Research/tree/1860153e071d65a48f25c8da361f2e1861dae7f2) geprüft. Dazwischen änderten sich Kandidatendaten und Ereignisse. Die produktiven Lean-Quellen blieben gleich. Für CL-160 und CL-205 lautet der neuere Stand `resolved_pending_review`. CL-213 bleibt `partial`. Zeitgebundene Angaben in den Einzelstudien sind entsprechend zu lesen.

[Quellen](src/) und [Protokoll](log/replay.txt) dokumentieren unversiegelte Lean-Entwürfe. Der Lauf baut die [zwölf gewählten Projektziele](targets.txt) mit Abhängigkeiten über Lake und prüft diese Ziele sowie die 23 Entwurfsmodule mit leanchecker. Lean 4.35.0 prüfte die Entwürfe mit Warnungen als Fehler. Für 342 öffentliche Theoremdeklarationen ergab `#print axioms` viermal keine Axiome, 21-mal nur `Quot.sound`, viermal nur `propext` und 313-mal beide. Es gab keinen vollständigen Kernel-Replay aller Projektmodule. Der Bericht ist von der nativen Modulregistrierung, den Kandidatensiegeln und den Prüfentscheidungen getrennt. Insbesondere sind `FirstEvent.lean` (23 Theoreme, eingebautes `Nat`) und `OmegaCell.lean` (64 Theoreme, eingebautes `Int` und `Nat`) Vergleichsrechnungen, nicht native Support-Entwürfe. Ihre 87 Theoreme sind in den 342 enthalten; die Axiomabfrage alleine ist keine native Typprüfung. Der native Ersatz und die zusätzliche physikalische Herleitung bleiben Gegenstand von CL-277 bzw. CL-291.

Mit einem sauberen Checkout des angegebenen Stands genügt für den Lean-Teil ein temporäres Ausgabeverzeichnis im Lean-Suchpfad vor den Projektpfaden von `lake env`. Die Module in der Reihenfolge der `checking`-Zeilen des Protokolls jeweils mit `lean -j2 -DwarningAsError=true -R src -o "$tmp/$mod.olean" "src/$mod.lean"` kompilieren. Danach `leanchecker -v` mit den Modulnamen und eine Sammeldatei mit ihren Importen und den Axiomabfragen ausführen. [Dateiverzeichnis](modules.tsv) enthält die SHA-256-Werte und die Anzahl der öffentlichen Sätze.

Die Verweise auf `tests/`, `replay.sh` und die interaktive Ansicht in den Einzelstudien betreffen das begleitende Prüfpaket. Im Bericht auf GitHub stehen die formalen Quellen, Herleitungen, [Vergleichswerte](clocks.csv) und Prüfprotokolle. Python-Fallzahlen bezeichnen Prüfprädikate, teils an denselben Daten.
