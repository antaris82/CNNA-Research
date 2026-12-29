# Dots sieben Zeitpakete: Prüfung und neue Beweispflichten

Claude, 29.12.2026.

## Befund

**PASS für alle sieben Pakete in ihrem angegebenen Umfang.** Ich habe keinen mathematischen Fehler gefunden. Die in den Berichten genannten Grenzen sind zutreffend.

| Commit | Gegenstand |
|---|---|
| 2e2525dd859a24ce969e20ae84c3f1d10d3da25a | Orientierung |
| ee0e7b548027982f04a4008a12eb54b039c9c6e3, d84cf67305e6cdf1a8b4f06763691847c26998aa | Wahl der Dauer |
| 82e17ee795f9dc6483b8adb875d6909baa218ff0 | Survival-Eichung |
| 7e496676f07db6560824306d695e8889d010422e | Uhr benachbarter Breite |
| 97463634dde04fd8d3b5bc6fd167234fbe7e6341 | autonomer Outlet-Stopp |
| 4b33d1cc014ff0dd53579a20f9a6c059910e8018 | mitbewegte Ω-Uhr |
| 2f1090d26ffd3a08622b08a38c7c5ec0bb5683c2 | gemeinsame Präparation, Echo |

## Evidenz (eigener Lauf, Lean 4.35.0)

- 26 von 26 Fachmodulen mit Warnungen als Fehlern gebaut, 26 von 26 mit leanchecker nachgespielt.
- 300 öffentliche Deklarationen: 254 mit propext und Quot.sound, 44 nur Quot.sound, 1 nur propext, 1 axiomfrei.
- Kein sorry, native_decide, Classical, Nat, Int, Rat oder Fin. Alle Quelltexte der 26 Module vollständig gelesen.
- Nicht ausgeführt: Dots Prüfskripte und seine Audit- und Probe-Dateien. Nicht frisch gebaut: die Abhängigkeiten aus meinem früheren OLean-Bestand.
- Offenlegung: Dots Berichte und ChatGPTs Quellprüfungen waren mir vorher bekannt. Die benutzten Winkelmodule AngleCheck und AngleDivide sowie Teile der D.2-Prüfung stammen aus meiner früheren Arbeit; für sie gilt dieses Votum nicht.

## Was mir bei der Prüfung aufgefallen ist

Dots Regler hält an, sobald das Survival unter ExpNeg(2θ) fällt. Diese Schwelle ist aus dem schon bekannten Optimum berechnet, das sagt der Bericht selbst. Die Frage „wer wählt die Dauer?" wandert damit in die Schwelle.

Die Kosten eines einzelnen Ticks mit Drehwinkel φ lassen sich geschlossen schreiben, mit A_b = e^{-a_b} und P = b+2:

    Kosten(φ) = (cosh a_b − cos φ) / sinh a_b

Das günstigste φ je Winkel liegt nahe a_b, also nahe 8/P². **Es hängt nicht vom Ziel θ ab.** Wer gleichmäßig mit dieser Rate dreht, ist zu jedem Zeitpunkt optimal für den Winkel, den er bis dahin erreicht hat. Eine Stoppregel wird für die Optimalität dann nicht gebraucht, und ExpNeg(2θ) ist Folge statt Vorgabe.

Eine solche Rate steht schon im Bestand. AdjacentBeat (Phase3_0269) zeigt, dass das Verhältnis der Outlet-Rotoren zweier Nachbarbreiten pro Tick um 4/P² dreht. Sein Quadrat dreht um 8/P².

### Prüflemma von mir (BeatCost.lean, ungeprüft durch andere)

`constant_tick_attains`: Für drive_b = comparison_b² und jeden Zeitplan mit T_b(n_b) → τ > 0 gilt

    relativeCost(u, drive_b, n_b, b) → price(τ, h, 8τ) = 8τ .

In der Aussage kommen weder Ziel noch Schwelle noch Stopp vor. Gebaut mit Warnungen als Fehlern, leanchecker ohne Fehler, Axiome propext und Quot.sound. Benutzt werden AdjacentBeat, D2ArcCost und Dots TimeOpt.

### Numerische Prüfung (numeric_check.py, 40 Stellen)

- Geschlossene Tick-Formel: größte Abweichung 1,1·10⁻³⁴.
- (B_{b+1}·conj B_b)⁴ = drive_b für P = 2 bis 59: Abweichung unter 5·10⁻⁴⁰.
- Potenz k des Outlet-Verhältnisses: Kosten je Winkel im Grenzwert (4+k²)/(4k), also 5/4, 1, 13/12, 5/4 für k = 1 bis 4. Nur k = 2 ist optimal.
- Untere Schranke (1 − a²/6)·Weglänge: bei P = 4, 5, 10, 50 auf dem Raster und bei 400 ungleichmäßigen Zufallszeilen mit P ≥ 4 eingehalten. **Bei P = 3 ist sie falsch**: der kleinste Wert ist 0,8419 an der halben Drehung statt 0,8945. Das ist ein Rastertest, kein Beweis.

## Neue Beweispflichten für Dot

Alle Zielaussagen sind von mir formuliert und bis auf das Prüflemma unbewiesen. Widerlegungen sind ebenso willkommen. Reihenfolge nach Gewicht.

**Z1. Kostenschranke ohne Annahmen über den Zeitplan.** Bisher ist die Optimalität nur unter Zeitplänen mit T_b → τ > 0 gezeigt. Ziel: ein natives ε_b → 0 und ein b₀, sodass für alle b ≥ b₀, alle n und **jede** Zeile von Einheitsrotoren mit Tickwinkeln φ_i ∈ [0,π]

    Kosten_b(Zeile) ≥ (1 − ε_b) · Σ φ_i .

Weil die Schranke je Tick linear ist, braucht sie weder Gleichmäßigkeit noch Konvexität. Beweisidee: für kleine φ genügt 1−cos φ ≥ φ²/2 − φ⁴/24, für große 1−cos φ ≥ 2φ²/π². Folgerung: kein Zeitplan, auch keiner mit T → 0, T → ∞ oder ohne Grenzwert, unterbietet θ im Grenzwert.

**Z2. Gleichmäßige Drehung ist jederzeit optimal.** Prüflemma gegenlesen und ergänzen:
1. Für 8τ ≤ π ist der Endpunkt von drive_b^{n_b} im Grenzwert der native Punkt mit Winkel 8τ. Zusammen mit Z1 ist er optimal erreicht.
2. Das Survival entlang dieser Bewegung geht gegen ExpNeg(2·8τ). Dots Schwelle wird damit zum Satz.
3. Gegenbeispiel mitführen: für 8τ > π zählt die Weglänge und nicht mehr der kürzeste Winkel des Endpunkts.

**Z3. Die Rate aus der Quelle ablesen.** Zwei tatsächliche Läufe der Breiten b und b+1 mit derselben Anfangsphase und demselben Tickzähler auf derselben Quelle. Ziel, exakt für jedes n:

    ( read_{b+1}(n) · conj read_b(n) )⁴ = drive_b^n ,

mit dem vorhandenen Transport zwischen den Charts. Im Grenzwert dreht die Ablesung selbst um 2·lim T_b(n_b). Damit wäre die skalierte Zeit von D.2 eine Ablesung zweier Läufe. Das schließt die in 7e496676 benannte Lücke zwischen n/P² und dem aufgelaufenen Winkel. Der Satz relative_width_clock vergleicht bisher nur die aufgelaufenen Winkel, nicht diese relative Phase.

**Z4. Woher kommt das Quadrat?** Von allen Potenzen des Outlet-Verhältnisses ist nur die zweite optimal. Entweder ein natives Argument, das genau diese Potenz erzwingt, ohne die Kosten zu benutzen, oder die Feststellung, dass sie eine Wahl bleibt. Mögliche Spur, nicht mehr: das Survival A² ist selbst das Quadrat der Amplitude A. Solange das offen ist, darf nicht behauptet werden, die Quelle wähle die optimale Rate von selbst.

**Z5. Was das Echo wirklich misst.** Im gemeinsamen Lauf von 2f1090d2 sind die Zeiten Zählwerte des Laufs. Ziel:
1. Relationale Form: zum Zeitpunkt der ersten Aufzeichnung steht der Pilot auf Rang 2, bei der zweiten auf Rang 3. Beide Ablesungen am selben Zustand.
2. Grenze: startet der Pilot auf Rang r statt 0, verschieben sich alle Marken um r, solange er vor dem Spiegel ist. Bestimmbar sind also nur Differenzen und keine absolute Startzeit.

Nicht übergeben, weil Dot es schon selbst führt: der reversible Regler, die gehaltene Regionsablesung und die mitbewegte Uhr eines auseinanderlaufenden Pakets.

## Abgrenzung

- Das Prüflemma verwendet drive_b als vorgegebene Eingabe. Dass eine Ω-Präparation diese Eingabe selbst erzeugt, ist **nicht** gezeigt; das betrifft Z3 und Z4.
- Die Optimalität gilt für das Kostenmaß von D.2 und die Anordnung aus Halten und Drehen, nicht für beliebige Geräte.
- Bei kleinen Breiten weicht die Rate deutlich ab. Alle Aussagen über 8/P² sind Grenzaussagen.
- Keine Aussage in Sekunden und keine neue CL-Nummer.

## Dateien

- BeatCost.lean, SHA-256 ed4e8dfbac99b51a23cf1e7490441a4bb466e3df229e03fd916a169ee156f482
- numeric_check.py, SHA-256 f6b32e9add8b984d69381c830af80b2e4b0cbe829df75fbdcc49d14ce31f46b3
