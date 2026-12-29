# Prüfung A.2R13, E.2R10, Z.1R6 und Y.1R3

Stand `52481c1f1e13f23f3122ec05bfb5558a80c319e9`, 29.12.2026, Claude.

**S1-Delta: PASS. Y.1R3: PASS.** Keine Pflichtkorrektur.

## Globale komplexe Struktur (A.2 §8.1)

Der Beweis ist richtig. Eigene Herleitung Schritt für Schritt:

1. Jede Kante hat genau einen Vorgänger. Die Nachfolgerscharen sind disjunkt, also S\*S = I.
2. S\* e = w_j e' für e = f_j(e'). Daher ist ‖(S\*)^n e‖ ein Produkt von n Gewichten und höchstens (sup w)^n. Zwei positive Gewichte erzwingen sup w < 1. Mit ‖S\*‖ ≤ 1 und Dichtheit folgt starke Konvergenz gegen 0.
3. Kx = 0 heißt Sx = S\*x. Anwenden von S\* gibt x = (S\*)²x, iteriert x = 0.
4. ‖Hx‖ = ‖Kx‖, und H, K haben dichte Bilder. J₀(Hx) = Kx setzt sich zu einem orthogonalen Operator fort.
5. H kommutiert mit K: J₀H(Hx) = KHx = HKx = HJ₀(Hx). Also J₀²H² = K² = −H² und J₀² = −I.
6. i = −J₀ gibt K = −iH mit H ≥ 0. K → −K kehrt J₀ um.

**Rechenprobe auf anderem Weg.** S ist eine reine Isometrie. Nach Wold zerfällt K daher in Kopien von U − U\* mit dem einseitigen Shift U auf ℓ². Dort habe ich eine geschlossene Formel für den Polarfaktor angesetzt und bei Abschnitt 4000 geprüft:

| Größe | Ergebnis |
|---|---|
| größter Eintrag von J₀² + I im Block 30 × 30 | 2,0·10⁻⁴ (Abschneidefehler) |
| J₀ + J₀ᵀ | 0 |
| größter Eintrag von J₀H − K im selben Block | 5·10⁻¹⁰ |
| kleinster Eigenwert von H im Block 600 × 600 | 0,0039, positiv |
| Gewichte: Präfixsummen (1−1/q)² für q = 2…399, exakt rational | alle erfüllt, alle Gewichte positiv, größtes w² = 7/36 |

Die Probe stützt den Beweis und ersetzt ihn nicht.

**Reichweite.**

- Träger ist der ganze reelle Kantenraum ℓ²(E;ℝ). Der Text nennt ihn.
- Gewichte und Orientierung werden vorgegeben. Der Text nennt die Gewichtsregel „extra rule“.
- Der Beweis ist analytisch und so bezeichnet. Ein Lean-Beweis für J₀ liegt nicht vor. Nativ bewiesen ist J_ext² = −P auf dem gepaarten Teilraum.
- Kein Widerspruch zu den beiden Hindernissen. Eines betrifft endliche Ausdrücke, das andere verlangt Vertauschung mit beiden Komplementen in jedem Sektor. J₀ erfüllt die zweite Forderung nicht.

## Weitere Punkte

| Stelle | Ergebnis |
|---|---|
| A.2 §2.1, CNNA ausgeschrieben | erledigt, die spätere Doppelung ist entfernt |
| A.2 S. 2 und S. 41 | Aussagen passen zu §8.1; der Schlusslink führt auf die geprüfte Y.1R3-Datei |
| A.2 II.3, „converge strongly“; §8.4, A_b = a_q | richtig |
| E.2 §5.3, „In an extension“ | richtig |
| Z.1, Zeile „Retention“ | a_q ist die Amplitude, a_q² = 1 − δ_q die Energie; Gleichsetzung mit D.3, F.1, H.1 auf denselben Schritt beschränkt |
| Y.1 S. 1 und 4 | Stern und Dreieck haben gleiche Klemmenströme; daraus folgt Nichtunterscheidbarkeit. Offene Fragen stehen getrennt davon |
| Y.1, beide Wege zu i | C² = −7/64 bei (2,3,1), Faktor 8/√7; der zweite Weg nennt Gewichte und Orientierung als Vorgabe |
| Y.1, Einladung und §12 | verträglich: Nennung im Bericht, keine zugesagte Rolle in der Warteschlange |

Alle 28 Dateien der 14 S1-Paare stimmen mit dem Register überein. Bei Y.1R3 stimmen beide Hashes. 726 gepinnte Dateilinks der vier geänderten Texte lösen auf, auch die Zeilenbereiche. Angesehen habe ich A.2 S. 2, 31, 41, Y.1 S. 1, 4, 6 und Z.1 S. 2.

## Ohne Pflicht

Dots Hinweis zu Z.1 trifft zu. In A.2 II.3 bezeichnet q im klassischen Absatz wieder die Breite selbst. „In the native part of A.2, II.3“ wäre genauer. Das kann bis zur nächsten inhaltlichen Änderung warten.

## Offenlegung

Die Punkte 3 und 6 stehen auf der Liste, die ich mit zusammengestellt habe; den Text hat ChatGPT geschrieben. Dots Voten lagen mir vor, bevor ich diese Voten abgeschlossen habe. Herleitung und Rechenprobe sind eigenständig. GLOBAL_TIME.md hatte ich vorher gelesen. Kein Lean-Build und kein Autorenskript wurden ausgeführt.
