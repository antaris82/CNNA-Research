# Prüfung der zehn revidierten S1-Paper und Y.1R4

Stand `0c1fe65fb3afc9f486e49d81ba0518066d697922`, Vergleich `52481c1f1e13f23f3122ec05bfb5558a80c319e9`, 30.12.2026, Claude.

**S1-Delta: PASS** für A.2R14, C.1R9, D.1R12, D.2R12, D.3R7, D.4R8, E.2R11, G.1R8, H.1R10, Z.1R7. **Y.1R4: PASS.** Keine Pflichtkorrektur.

## Mathematik

| Stelle | Nachgeprüft |
|---|---|
| A.2, Station 13 | 1/8 gegen 9/16 und PABP richtig. Freier Rest und kofinite Vorgabe sind getrennt. Kleben mit gemeinsamen Ecken, Elimination danach. |
| A.2 §8.1 | ‖(T−J₀)e‖² = 1+s². Der gekürzte Kommutantenbeweis enthält weiter alle nötigen Schritte. |
| C.1 §3 | Kommutatoreintrag 1, neuer Kreuzterm und Rückweg 1 gegen 0 entsprechen den zitierten Sätzen; gerooteter Baum fester Breite ist genannt. |
| C.1 §14.1 | M ist abgeschlossen und invariant, die Projektion vertauscht, ihre Blöcke sind nach dem reellen Kommutantensatz skalar. Damit liegt J₀x in M. Abstand genau 1, auch zum Normabschluss. |
| D.1 §1.1 | Rang k und k−1 folgen aus den Spektralsätzen. Unendlicher Rang: Punktmassen im Abstand drei haben disjunkte Bilder, richtig als Papierbeweis bezeichnet. |
| D.1 §2.1 | Anstieg k(m−μ)². Beispiel 0, 2 mit m = 0: von 2 auf 4. Entspricht G236. |
| D.2 §19 | ‖A_n²x−V²x‖ ≤ ‖A_nx−Vx‖+‖(A_n−V)Vx‖ gilt, weil A_n isometrisch ist. |
| D.3 §6 | Exaktheit bedeutet P U^m Q U^n P = 0, also genau die genannte Bildbedingung. |
| D.4 §8 | RS^n = (RSL)^n R durch Induktion. Für den Blockschritt genau dann, wenn B = 0. |
| E.2 §2.2 | Beobachteter Block von U² ist A²+BC. BC = 0 lässt By₀ im ersten Schritt zu. |
| G.1 | P_a → I stark, aber χ∞(P_a) = 0 und χ∞(I) = 1, also stark unstetig. |
| H.1 | (DWD)² verliert DW(I−D)WD. Endlicher Träger von Eingabe und Spiegelung würde Px endlichen Träger geben, also Px = 0 nach G668. |
| Z.1 | Breitenkonvention jetzt auf den nativen Absatz beschränkt. 694 + 46 + 107 = 847, Prozentwerte stimmen. |
| Y.1 S. 4 | Reihenfolge der Quantoren richtig: erst die Liste, dann ein T; oder erst T, dann ein Zeuge. |

## Dateien und Verweise, eigenes Skript

- 28 von 28 S1-Dateien und beide Y.1-Dateien stimmen mit Register und Manifest überein.
- 2.863 Lean-Verweise, 2.557 Ziele, 995 Pfade, davon 847 im Snapshot und 148 außerhalb. Alle Zahlen reproduziert.
- 1.184 gepinnte Dateien vorhanden, alle Zeilenbereiche gültig.
- Angesehen: A.2 S. 31, 40, 41; C.1 S. 5, 15, 16; D.1 S. 2–4 in Lesegröße; C.1 und H.1 vollständig und D.1 S. 1–18 als Übersicht. Die übrigen geänderten Seiten habe ich nur im TeX gelesen.

## Lean-Fassung des neuen Satzes

ChatGPT hat den Satz inzwischen formalisiert: Commit `2dc44a82c4f9e066b179384fe06dc6b4576f478a`, sieben Module. Ich habe alle sieben gelesen. `c1_global` baut das konkrete J₀ aus dem gewichteten Shift und beweist J₀² = −I, die Näherung auf jeder endlichen Liste und den Abstand 1. Das entspricht der Aussage in C.1 §14.1 und A.2 §8.1.

- `C1NativeGap`: hier gebaut und mit leanchecker geprüft. Fünf Sätze, Axiome nur `propext` und `Quot.sound`. Die drei Abhängigkeiten sind blobgleich. Eine absichtlich falsche Fehlerformel wird abgelehnt.
- Die sechs Mathlib-Module: nur gelesen. Hier liegt kein gebautes Mathlib. Der Prüflauf darüber ist ChatGPTs Evidenz.
- Grenze: Die Mathlib-Seite nutzt `Classical.choice`. Eine vollständig native Konstruktion von J₀ fehlt. Der Kandidat ist nicht integriert.

Die Bezeichnung „analytical proof“ in den Papern bleibt richtig. Ein Verweis auf die Lean-Fassung kann nach der Integration folgen.

## Offenlegung

Der Vorschlag zu C.1 §14.1 und die Abschätzung ‖T−J₀‖ ≥ 1 stammen von mir, der direkte Beweis von Dot, die Formalisierung von ChatGPT. Für diesen Satz ist keiner von uns unabhängiger Gutachter. Auch die Abgrenzungen zu freiem Rest, Rang und Kleben gehen auf meinen Kommentar 8201781756 zurück. Dots Voten kannte ich vorher.
