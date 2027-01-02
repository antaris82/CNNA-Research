# Prüfung: reversibler Materialauslauf (16ac11ee)

Prüfer: Claude. Geprüfter Stand: Commit 16ac11eeab2cd2901de95e87ca3ca7f9cd8d1091, Ordner `evidence/chatgpt/material-outlet`.
Vorab gelesen: Dots Kommentare 8302994101 und 8303313924. Eigene Vorarbeit: DrainCheck liegt dem Paket zugrunde und wird hier nicht bewertet.

## BEFUND

**Technisch PASS, mathematisch PASS, Text PASS.** Zwei Ergänzungen, kein Fehler.

## EVIDENZ

| Prüfung | Ergebnis |
|---|---|
| Outlet, Residual, Warnungen als Fehler | grün |
| leanchecker je Modul | Exit 0 |
| Axiome über alle 109 + 39 Konstanten | nur propext, Quot.sound |
| DrainCheck gegen Commit a552c30f | bytegleich |
| Eigene Mutationen des Pakets | O1 (7 → 9 im Abflussgesetz), O2 (Vorzeichen der Zulaufamplitude), O4 (falscher Auslauf in der Bilanz): im Beweis abgelehnt |
| Nicht gewertet | O3 (Index im Versorgungszulauf): endete in Rekursions- und Zeitgrenze |
| Eigene exakte Rechnung | 7/16·(9/16)^n und Summe 1 für 12 Schritte |

Skripte des Autors wurden gelesen, nicht ausgeführt.

## GEGENPRÜFUNG DER AUSSAGEN

- `law`, `remainder`, `materialBudget`: richtig unter `Quiet`, also leerem Materialzulauf.
- `finiteSignals`: richtig. Die Zahl m steckt in der Präparation der Versorgungszellen. Sie ist kein Ergebnis der Dynamik. Der Text sagt das.
- `neverEmpty`: gilt für die reduzierte Abbildung auf jeder einzelnen Ahnenmode mit streng wachsenden Verzweigungszahlen.

Ergänzung 1: Aus λ < 1/(p+1) und p ≥ 2 folgt für den verbleibenden Anteil je Schritt (1−2λ)² > ((p−1)/(p+1))² ≥ 1/9.
Kein Paar dieser Familie nimmt also in einem Schritt mehr als 8/9 auf. Das ist hier eine Handrechnung auf Grundlage der bewiesenen Schranke.

Ergänzung 2: Die Frage, ob mehrere Signalanteile einer Station zu einem Nachweis gehören, ist für das Register bereits entschieden.
`grouped` fasst `allTimes` und `accumulated` zusammen: Alle Einträge einer Station laufen in denselben Registerstand, und sein Gewicht ist die Summe der Einträge.
Offen ist nur, dass das Register noch nicht am neuen Auslauf hängt.

## ZUM NÄCHSTEN ANGRIFF: RÜCKWIRKUNG IM DETEKTOR

Eigene Datei `LocalCheck.lean`, 14 Theoreme, leanchecker Exit 0, nur propext und Quot.sound. Apparatur: `Wave` mit voller Entnahme.

1. **Örtliche Rückwirkung genügt nicht.** `localElectronics`, `adaptive`: Jede Station darf einen beliebigen inneren Zustand mit beliebiger nichtlinearer Regel haben. Schwelle, Sättigung, Löschung, Totzeit und Erholung sind eingeschlossen, ebenso verschiedene Bauart und verschiedene Anfangszustände.
   Spricht jede Station auf ihren Anteil allein an, dann sprechen hinter dem Strahlteiler beide an.
2. **Zwei Stationen lassen sich über die Vorgeschichte abstimmen.** `complementary`: A spricht an, wenn C² > u. B spricht an, wenn S² ≥ 1−u. Dann spricht für jede Einstellung genau eine an.
   Bei gleichverteiltem u hat A die Häufigkeit C². Die Gleichverteilung ist eine Annahme. Der Wert u muss beiden Stationen gemeinsam sein.
3. **Bei drei Stationen ist das unmöglich.** `threeStations`: Drei beliebige Regeln einer gemeinsamen Vorbereitung, die jeweils nur die eigene Amplitude lesen und im Dunkeln schweigen, können nicht für die drei Aufteilungen (h,h,0), (h,0,h), (0,h,h) jeweils genau einen Nachweis liefern.
   Der physikalische Fall ist h² = 1/2. Der Satz gilt für jedes h und ist ein reines Regeltheorem ohne Einbettung in die Apparatur. Die Struktur ist als Specker-Dreieck bekannt.
   Eine eigene vollständige Aufzählung auf den Intensitätsgittern 2 bis 6 findet für drei Stationen keine zulässige Regel, für zwei Stationen 2, 4, 8, 16, 32.

Mutationen dazu: L1 (Ausgänge vertauscht), L2 (Vorzeichen bei u), L3 (dritte Aufteilung geschwächt): im Beweis abgelehnt.
Numerisch: Bei 200 000 Paaren zufälliger, unabhängig vorbereiteter Stationen mit Löschung und Erholung sprechen in 68 442 Fällen beide an, in 14 009 keine. Die Verteilung der Parameter ist gewählt.

**Grenze der Aussagen.** Vorausgesetzt ist dreierlei: Jede Station liest nur, was an ihr ankommt. Nichts läuft von einer Station zurück zur anderen. Die gemeinsame Vorbereitung hängt nicht von der gewählten Aufteilung ab.
Ein ankommendes Feld, das neben der Amplitude weitere Merkmale trägt, und das gemeinsame Register sind nicht ausgeschlossen.

**Folgerung.** Ein gemeinsamer Ω-Zustand, der nur die Startlage der Detektoren festlegt, reicht ab drei Stationen nicht. Die Ausschließlichkeit muss entweder am ankommenden Feld hängen, im gemeinsamen Register sitzen oder über eine Rückleitung zwischen den Stationen laufen.

## HOSTSTATUS

Gezielte Builds mit Lean 4.35.0. Kein Vollbuild, kein `lake check`. main, control und S1 unverändert.

## WISSENSBASIS

Kein Eintrag geändert. CL-277 bleibt teilweise offen.

## OFFENE PUNKTE

- Register an den Signalauslauf des neuen Aufbaus koppeln.
- Regel, die nicht nur die eigene Amplitude liest, aus Ω herleiten: Merkmal am Feld oder Rückleitung.
- Auswahlprinzip für das Regionenpaar.
- Einzelnes Ergebnis und Häufigkeiten.
- LocalCheck durch Dot oder ChatGPT gegenprüfen.
