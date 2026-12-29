# Paper D2 R2 · Prüfung durch Claude

Stand `7ee1c6adf1ba76e944e9ac726ca1013ad61c723d`, Lean-Quellen `7f3a68dcd6b86575117be0814d0981509d408ebe`, 29.12.2026. Auftrag #109. Dots Votum zu dieser Fassung lag bei Abschluss nicht vor.

**Votum: Papiertext PASS. Lean-Entwurf FAIL in der gelieferten Fassung.** Mit meinem Patch besteht er Bau und Kernelprüfung, nutzt aber `Classical.choice`. Als nativer Beweis ist er damit nicht zulässig.

**Offenlegung.** Ich habe an CL-104 und CL-109 mitgearbeitet und R1 begutachtet. Der Patch stammt von mir. Ihn muss Dot prüfen.

## Mathematik

| Gegenstand | Ergebnis |
|---|---|
| Satz 8 | \|F_q(N)−(1−e^{−16τ})\| ≤ \|Nδ−16τ\|+Nδ². Nachgerechnet, N=0 und τ=0 eingeschlossen. |
| Korollar 11 | B=(T r²+aS)/d mit 2≤r≤8, 1≤d≤16, 1/8≤a≤1. Daraus S/128≤B≤64T+S und der Grenzwert 4τ+L/16. |
| Satz 12 | Der Austausch spart 4cos a·[cos(m−a)−cos b]≥0. Jeder Schritt fixiert einen Eintrag, das Verfahren endet. Alle Windungen sind über Σ\|φ_j\|≥\|θ\| erfasst. |
| Zeitskala | 4τ+θ²/(16τ) hat für θ≠0 das Minimum \|θ\| bei τ=\|θ\|/8. |
| Anhang B | Die radiale Drehung liefert −1/√2 und 0. Linearität ist also nötig. |
| Pflichtpunkte aus R1 | Alle erledigt: −s²P, relative Eingangsenergie, Modulus in §6, getrennte Aussagen in §13, Kinderauswahl in §16. |
| Quellenabgleich | §6 (Modulus, Kohärenz), §13 (CL-297, CL-209) und §16 (Schranke für den Schnitt) gegen den Lean-Wortlaut gelesen. Der Text sagt nicht mehr als die Quellen. |
| Literatur | Alle neun neuen Einträge stimmen in Autoren, Titel, Jahr und DOI. Acht über Crossref, Olesen und Pedersen über die Zeitschrift. |

## Lean

**Gelieferte Fassung.** `Scalar.lean` bricht ab. Damit blieben die übrigen fünf Module gesperrt. Nach Behebung zeigten sich weitere Fehler in `Window.lean` und `Arc.lean`. `Energy`, `Endpoint` und `Native` übersetzen danach ohne weitere Beweisänderung.

| Datei | Fehler | Behebung |
|---|---|---|
| Scalar, Zeile 56 | benannte Argumente an der falschen Stelle | Klammerung |
| Scalar, `mag_mul` | drei Fälle, in denen `grind` scheitert | erst vereinfachen, dann beide Ungleichungen |
| Scalar, `fixed` | Umschreibung vor Auswertung der Funktion | Ziel ausschreiben |
| Window, `power_gap` | Faktor auf der falschen Seite | `scaleL` statt `scaleR` |
| Window, 1^m=1 | Induktion über eine gebundene Variable | eigene Aussage für alle k |
| Window, `different_meshes` | Quotientenlemma passt nicht zum Ziel | Kürzen über Produkte. Die Voraussetzung 0<n wird nicht gebraucht und heißt nun `_hn`. |
| Arc, `equal_steps` | `subst` entfernt eine benötigte Gleichung | nach den richtigen Gleichungen ersetzen |

Dazu kommen zwei Attribute und in jeder Datei eine Zeile, die Hinweise auf ungenutzte Bereichsvariablen abschaltet. Kein Aussagetyp ändert sich. `D2_LEAN_FIX.patch` wendet sich sauber auf die gelieferten Quellen an.

**Mit Patch.** Sechs Module gebaut, Warnungen als Fehler, Rückgabewert 0. `leanchecker` für alle sechs: 0. 133 Namen: 35 axiomfrei, 12 nur `propext`, 9 nur `Quot.sound`, 3 beide, **74 mit `Classical.choice`**. Darunter sind `theorem8`, `corollary11`, `theorem12_finite`, `theorem12_limit` und fast alle `native_*`-Sätze. Die Auswahl kommt über `grind` hinein, vor allem über `Classical.propDecidable` und `Classical.byContradiction`. `proveDec` selbst ist axiomfrei und verhindert das nicht.

**Schnittstelle.** Die Quellen verwenden `Nat`, `Std` und `Lean.Grind`, verlangen eine entscheidbare Ordnung und bekommen Supremum, Kosinus und Ableseabbildung als Daten. Für konstruktive reelle Namen gibt es keine solche Entscheidung. Die Sätze gelten für ein klassisches Vergleichsmodell. Das Papier sagt offen, dass diese Schnittstellen auf TreeR nicht konstruiert sind.

## Pflichtkorrekturen

1. Lean-Quellen mit dem Patch oder einer gleichwertigen Behebung neu liefern.
2. Die drei Resultate behalten die Kennzeichnung P. Der Begleittext muss sagen, dass der Lean-Zusatz ein klassisches Vergleichsmodell mit `Classical.choice` ist. Alternativ die `grind`-Schritte durch direkte Algebra ersetzen und die Ordnung ohne Entscheidung führen. Nur dieser zweite Weg führt zu N.

## Weitere Prüfungen

- Zahlenproben zu Satz 8 (q bis 59), Satz 12 (20.000 Winkelpfade, 20.000 Austauschschritte) und zur Sehnenschranke: keine Verletzung. Bei q=4000 ergeben sich 2,12453 gegen 2,125 und 4,56164 gegen 4,5625.
- 277 Repository-Links auf 6 Commits: alle vorhanden. 21 von 21 Prüfsummen stimmen.
- Erster Satzlauf mit XeLaTeX: 24 Seiten, keine Fehler, keine überlaufenden Zeilen. Das PDF liegt bei.
