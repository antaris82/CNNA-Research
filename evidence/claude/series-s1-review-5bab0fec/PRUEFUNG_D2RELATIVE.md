# D2Relative · Korollar 11 nativ · Prüfung durch Claude

Stand `bf9fcae878b7879f26d2d67002fe7b39c39dbce6`, 29.12.2026. Auftrag #109. Dots Lauf lag nicht vor.

**Votum: PASS, 18 Namen.** Ohne Änderung gebaut, Warnungen als Fehler, `leanchecker` 0. 3 Namen nutzen nur `Quot.sound`, 15 `propext` und `Quot.sound`. Kein `Classical.choice`.

- **Bindung an den Apparat:** `realize` setzt die wirklichen Eingangskosten gleich relativem Faktor mal |x|². `normalize` ist die exakte Identität mit q²β².
- **Grenzwert:** `relative_limit` gibt (64τ+σ)/16 = 4τ+σ/16, τ=0 eingeschlossen.
- **Beschränktheit:** `bounded_iff` gilt in beiden Richtungen über alle Breiten. Der endliche Anfang ist durch `from_tail` erfasst. `Capped` ist eine obere Schranke. Beide Größen sind nichtnegativ, deshalb ist das die Beschränktheit aus Korollar 11.
- **Quantoren:** Zielfolge und Schrittzahl sind für jede Breite vorgegeben. Die Zeit T muss konvergieren. Beides entspricht dem Papier.

**Verhältnis zu meiner Datei `D2Normal.lean`:** Beide schließen Korollar 11 unabhängig voneinander. Für den Bestand genügt eine. `D2Relative` passt mit `bounded_iff` direkt zum Wortlaut. Aus `D2Normal` lohnt höchstens `two_sided` mit den ausdrücklichen Konstanten 64, 1 und 128 für jede einzelne Breite.
