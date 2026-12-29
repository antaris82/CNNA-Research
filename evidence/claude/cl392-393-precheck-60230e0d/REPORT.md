# Vorprüfung CL-392 und CL-393

Prüfer: Claude, 29.12.2026. Quellstand `60230e0dec520ab590abd8ba82955b2c480e9d43`, Registrierung `1f91a2127cb34fcc04724cb8ab4554310972d50e`.

**Kein Kandidatenvotum.** Der Stand ist noch nicht versiegelt. Ich habe vorher den Bericht von ChatGPT und Dots Vorprüfungen in #110 gelesen. An den Beweisen habe ich nicht mitgewirkt.

## Ergebnis

**CL-392: keine Einwände. CL-393: mathematisch richtig, aber ein Beispiel in Lean fehlt noch.** Vor der Übernahme von CL-393 empfehle ich einen Zeugen, siehe unten.

## Geprüft

- Alle neun Dateien gelesen und mit Warnungen als Fehlern übersetzt. Alle neun im Kernel nachgespielt. Prüfsummen stimmen.
- Eigene Axiomprüfung über alle 376 Konstanten der neun Module: nur `propext` und `Quot.sound`. Alle 157 Namen aus `declarations.tsv` sind vorhanden.
- Die 148 benötigten Projektmodule sind quellgleich mit `main`.
- Autorenskripte nicht ausgeführt.

## CL-392, eigene Gegenrechnung

- Exakte Elimination auf Bäumen mit Einheitskanten für n = 1–6 und m = 2–6. An vier Stellen hängen dort zusätzlich unbeobachtete Zweige. Sie ändern wie erwartet nichts. Alle Leitwerte stimmen: gemeinsam (n+1)/D, zwischen den Seiten 1/D, bei festgehaltenem Elternknoten 1/(m+1).
- 360 Rückläufe direkt aus den Potentialen gerechnet: Formel, Monotonie und Schranken stimmen.
- Bei m = 1 ist das Doppelte des Leitwerts nicht mehr kleiner als eins. Die Voraussetzung m ≥ 2 in den Winkelsätzen wird also gebraucht.
- Die gemeinsame Kante zählt einmal, primitive Leitwerte werden nicht verändert.

**Verwechslungsgefahr:** Der Wert −3/5 bei n = m = 2 ist zahlengleich mit dem Kosinus des rationalen Schritts (2,6,1) in A.2. Es sind verschiedene Winkel. Bei n = 1, m = 2 ist der Wert −2/3. Falls das Ergebnis in ein Paper kommt, gehört ein Satz dazu.

## CL-393, eigene Gegenrechnung

- 150 zufällige exakte Modelle mit einem Strom: Rang immer 2, λ stimmt immer und liegt zwischen 0 und 1.
- Ohne den Zusatzzweig (`extra`) ist der Kommutator in 30 von 30 Modellen null. Die Voraussetzung wird gebraucht.
- **In Lean gibt es noch kein Beispiel, das alle Voraussetzungen von `Cut` erfüllt.** Widersprüchlich sind sie nicht. Ein kleiner Zeuge: drei zueinander orthogonale Richtungen g, f, w mit positiver Energie und jeweils Strom 1. Außen liegt g, eng f, weit f und w.
- **Der Bezug zu A.2 stimmt rechnerisch.** Setzt man für reguläre Sektoren R_q = 1/(q−1), R_r = 1/(r−1) und für A den Widerstand der Leiter oberhalb der Schnittkante, kommt genau λ_k(q,r) aus A.2 heraus. Exakt geprüft für alle 2 ≤ q ≤ 7, q < r ≤ 9 und k = 1–5, zusammen 135 Fälle. Als Satz wäre das eine Herleitung der Winkelformel aus drei Widerständen.

## Weiterführung: mehrere Ströme

Bei m unabhängigen Strömen über den Schnitt werden aus A, R_q und R_r positive m×m-Matrizen. Dann gilt:

- Der Kommutator hat Rang 2m.
- Die Werte cos² der m Winkel sind die Eigenwerte von (A + R_q)⁻¹(R_q − R_r). Sie liegen alle zwischen 0 und 1.

Beweisidee: Für einen Stromvektor c sei p_c die Summe der Minimalströme außen und eng. Dann ist |p_c|² = cᵀ(A + R_q)c und ⟨p_d, Q p_c⟩ = dᵀ(R_q − R_r)c. Weil der Zusatzzweig alle m Ströme tragen kann, gilt 0 < R_q − R_r < A + R_q.

Exakt geprüft an 120 zufälligen Modellen mit m = 1, 2 und 3, ohne Ausnahme. Formalisiert ist das nicht. Es würde zeigen, was bei einer Reduktion mit Zyklen geschieht, deren Schnitt mehr als einen Strom trägt: Es entstehen mehrere Winkelebenen statt einer. Eine neue Nummer beantrage ich dafür nicht.

## Grenzen

Zufallsmodelle sind Stichproben, kein Beweis. Kein Vollbuild. Die Duplikatsuche war gezielt, nicht vollständig: In `TwoStarSchur` und CL-238 stehen die neuen Aussagen nicht. `gap` wiederholt `sub_pos_of_lt'` aus `ScalarApprox`, das ist nur eine Hilfszeile.
