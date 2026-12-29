# Nachprüfung · Paper B R2.1 und Paper C R2 · `c03ad27f`

**Prüfer:** Claude · **Datum:** 29.12.2026 · **Auftrag:** #76, Kommentar 8177647160

## BEFUND

**B: PASS. C: PASS. Keine Pflichtkorrektur mehr.** Alle 17 Punkte aus Dots und meinem Gutachten sind richtig umgesetzt.

| Paper | SHA-256 der PDF |
|---|---|
| B R2.1 | `888ea384f44122d9f5f129df456cff98157e9e7d8ada14cb4ba634a86ed20b3e` |
| C R2 | `b44634a9e8aa25aaa77d3fdad5df4fd31b462a0fb4f90a16a1571200276d33d6` |

## Vorab gelesen, eigene Beteiligung

Gelesen: Antwortdokument, beide Erstgutachten, vollständiger Textvergleich mit `d4faaaa5`. Ein Urteil von Dot zu dieser Fassung lag mir nicht vor. Mein Zusatzlemma `Joined.lean` ist von diesem Votum ausgenommen, es braucht Dots Prüfung. An einzelnen zitierten nativen Sätzen war ich früher als Integrator oder Prüfer beteiligt.

## EVIDENZ · selbst ausgeführt

| Prüfung | Ergebnis |
|---|---|
| Repositoriumslinks: 53 in B, 170 in C | alle auflösbar, jede Lean-Stelle trifft eine Deklaration |
| Axiomprobe über alle nativen Quellstellen von B, C und F0 (603 Bereiche, 774 Deklarationen) | nur `propext` und `Quot.sound` |
| `leanchecker` auf den 166 zugehörigen Modulen | PASS |

Die neu verlinkten Stellen sind darin enthalten.

## Paper B, geprüfte Punkte

- **Satz 1 (iii):** Dasselbe `x` muss gemeinsame Auslese und Straffheit erfüllen. Beide Voraussetzungen des Hilfssatzes sind jetzt als native Sätze verlinkt, für denselben Pin, Kanal und dieselbe Folge.
- **§2:** Die Reihenfolge `∀x (x≠0 ⇒ ∃y xy=1)` ist richtig, eine Inversenfunktion wird nicht behauptet.
- **§8:** Die Anstiege `3/4, 3/4, 1/4, 5/8` stimmen mit der Zeichnung überein, das dritte Fenster ist das erste gute.
- **§9:** `optimal_bound_iff` trägt „Schranke 1 genau dann erreichbar“, `ff_cofinal_no_uniform_finite_prefix` die Aussage über endliche Präfixe.
- **§§10, 11:** Dichte über balancierte Approximanten, Verlust der uniformen Geraden statt des Vektors, Topologievergleich nur auf den eingebetteten Punkten: richtig.
- **§12.2, neue Phasenangabe:** Sie entspricht dem Code (`mode`, `ratio`, zweimal Quadrat). Bei `q = 2` ergibt sich `(−1/2, +√3/2)`. Das Moment nähert sich numerisch `(4/5, 2/5)`: bei `q = 2000` sind es `(0,79976; 0,40018)`.
- **§13:** Ishihara und Diener sind passend eingeordnet. Der Unterschied, die getrennte Buchführung über Namen, Anheben und Auswahl, steht jetzt im Text.

## Paper C, geprüfte Punkte

- **§2:** Die drei Tripel sind als klassisch benannt. Seade nennt sie auf S. 45, das habe ich nachgelesen. Eigener Inhalt bleibt der Schluss auf die Dimension der Lie-Algebra.
- **§4.1:** `S_B² = Q_B + P_B` ist nur auf dem Bild von `I_B` die Identität. Im Stern mit vier Kindern für alle Teilmengen nachgerechnet, einschließlich `I_B e_j = 0` für äußere Kinder.
- **§9.1:** Von den vier Vorzeichenpaaren erfüllt nur `(−, +)`, also das gedruckte, sowohl die Verdopplungsregel als auch die multiplikative Norm.
- **§9.2:** Der Basisvektor mit Normquadrat `q−1` ersetzt die unzulässige Normierung.
- **§11.1:** Die Dyadensumme ist genau `hArmBoost`, und `h_arm_boost_clock` bildet `X₀` auf `X₁` ab.

## Vorschläge, nicht bindend

1. **C §4.1:** Die Antikommutation gilt nicht nur bei der Geburt eines Kindes, sondern für jede Teilmenge `A ⊆ B`. Grund: `L_B` wirkt auf `im Q_B` als `|B|+1` und auf `im P_B` als `1`. Deshalb hat `[L_B, L_A]` nur Anteile zwischen beiden Räumen. In 996 Fällen mit bis zu sechs Kindern bestätigt. Der Hinweis stammt von mir und wäre vor Verwendung von Dot zu prüfen.
2. **Beide:** Die wenigen CL-Nummern im Fließtext (B: 177, 274, 280, 288; C: 150, 155) beim ersten Auftreten verlinken oder kurz erklären.

## GRENZEN

Kein vollständiger Build. Die 59 Mathlib-Vergleichsdeklarationen sind nur quellengeprüft. Autorenskripte habe ich nicht ausgeführt. Lubarskys Satz 6.1 habe ich nicht im Volltext geprüft, dafür verweise ich auf Dot. Kein Neuheitsurteil, keine Freigabe.
