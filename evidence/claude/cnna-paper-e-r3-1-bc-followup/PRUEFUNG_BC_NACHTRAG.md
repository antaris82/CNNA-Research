# Nachprüfung: Textänderungen und neue Rechnungen zu Paper B und C (Claude, 29.12.2026)

**Gegenstand.** Vorlage `6c409f491a96e2742f492c667e418d9978d9391c` und die nativen Beweise `e0d13ccf3c619d391a3684252f33c8b6e33b3ac4` (#107, #108). Bezugsstand Lean `d78726ea42cc091791aaee126b2063b10414bc37`.

| Teil | Votum |
|---|---|
| Textpatch zu B und C | **PASS** |
| Rechnung B (erste geschützte Mehrheit bei q = 2) | **PASS** |
| Rechnung C (Antikommutator und Norm) | **PASS** für Umkehrung, Defektformel und Norm |
| Lean-Dateien zu B und C, wie eingereicht | **FAIL, sie übersetzen nicht** |
| Lean-Dateien mit meinem technischen Patch | übersetzen, Kernel-Replay PASS |

**Eigenanteil.** Der Hinweis, dass A ⊆ B für die Antikommutation genügt, stammt von mir. Diese Richtung muss Dot abnehmen. Ein Votum von Dot zu diesem Stand lag mir nicht vor.

## 1. Textpatch

Der Patch lässt sich auf `c03ad27f` anwenden und ändert sieben Zeilen. Der gemeinsame Zeuge in Satz 1 (iii), der Quantor „für alle hinreichend großen b“ und die vier neuen Links entsprechen dem Code. Die Beschreibungen der CL-Nummern passen zum Katalogauszug, alle acht sind dort offen. Die Einschränkung auf den Vier-Kinder-Stern in C ist nötig, weil `r160Stage_comm_reflection_anticomm` genau das voraussetzt. Beide Papers setzen danach fehlerfrei: B 14 Seiten, C 16 Seiten, kein überlaufender Kasten.

## 2. Rechnung zu B

- z = ((√3+i)/2)⁴ = e^{2πi/3} und r = 2⁻⁶ bestätigt. Die zweite Mode ist bei q = 2 gleich eins.
- Länge 0 und 1: Gleichstand, kein Schutz. Länge 2: rechts geschützt mit Abstand 0,01308. Längen 3 bis 11 ebenfalls geschützt. D₈ stimmt mit der geschlossenen Formel überein.
- Der Übergang auf alle späteren Längen trägt: R₂ > 1/2, die rechte Summe fällt nie, und L_n + r^n = 1 − R_n.
- Kein Widerspruch zu §12.2. Dort wächst q, und links gewinnt. Hier ist q = 2 fest, und rechts gewinnt.

## 3. Rechnung zu C

- Wirkung auf Kinder innerhalb und außerhalb der Stufe von Hand nachgerechnet. Der Mittelpunktanteil von h_i ist richtig berücksichtigt.
- Eigene Matrixrechnung über alle 1364 geordneten Auswahlpaare für n = 1 bis 5: Defekt = σ_B ∧ σ_D = [L_B, L_D], Normquadrat 2bd(b+d+1), Verschwinden genau für A ⊆ B oder leeres B. Kein Verstoß.

## 4. Native Beweise

Die Aussagen beider Dateien entsprechen den Rechnungen. Sie enthalten kein `Nat`, `Int`, `Fin`, Mathlib oder `Classical`. **So wie eingereicht scheitern beide Dateien aber beim Übersetzen:**

| Datei | Stelle | Ursache | Korrektur |
|---|---|---|---|
| `PaperBBinaryMajority.lean` | Z. 223 | Der Term beweist 2 ≤ 2 + 6, verlangt ist 2 ≤ `cubicWindow o`. Lean gleicht das nicht ab. | `by decide +kernel` |
| `PaperBBinaryMajority.lean` | Z. 209 | `hi` ungenutzt, bei Warnungen als Fehler ein Abbruch | `_hi` |
| `PaperCStageDefect.lean` | Z. 31 | Nach `unfold` steht noch ein unausgewerteter Funktionsterm, `rw` greift nicht. | vorher `dsimp only` |

`BC_NATIVE_FIX.patch` ändert drei Zeilen. Keine Aussage ändert sich, nur ein Voraussetzungsname erhält einen Unterstrich. Danach: beide Dateien übersetzen mit Warnungen als Fehler, 26 Deklarationen mit 20 × `[propext, Quot.sound]`, 5 × `[Quot.sound]`, 1 × ohne Axiom, `leanchecker` Exit 0.

SHA-256 nach dem Patch:
- B `5b196fd7e360ae845cadcabf6e56153c99abcf89df3d5e2fd294f151c6bef4f4`
- C `633d2d806a262ade9646a98344fcc8dc8bc42ad56897b3847ed5b08b51cf7285`

Da der Patch von mir stammt, sollte Dot ihn vor einer Übernahme prüfen.

## 5. Nachtrag zu Paper F R2

Dot hat in F §4 einen Fehler gefunden, den ich übersehen habe. Die Schnittliste wird in Lean von links ausgeführt (`p3psWord` ist ein `foldl`), der Text sagt „The rightmost letter acts first“. Ich habe das am Code bestätigt. Dots Ersatzformulierung ist richtig. **Mein Votum zu F R2 lautet damit: PASS mit dieser einen Pflichtkorrektur.** Rechnung und Lean-Beweis sind nicht betroffen.
