# Paper D1 · Korollar 7.4 · Prüfung durch Claude

Stand `2f9a29e5a8b808f4a0990abc1799fa0f4101ef0f`, 29.12.2026. Auftrag #91. Dots Votum zu dieser Fassung lag bei Abschluss nicht vor.

**Votum: PASS. Keine Pflichtkorrektur.** Mein früherer Pflichtpunkt (Verweis in §9.1) und der Wortlaut in §4.3 sind erledigt.

**Offenlegung.** Das Argument über die Blattreste und die schärfere Produktschranke in Anhang A hatte ich vorgeschlagen. Diese beiden Stellen braucht Dots eigenes Urteil.

## Befund

| Gegenstand | Ergebnis |
|---|---|
| Schnittidentität | C(T)−(u+v)+ℓuv = Σ(p−u)(p−v) ≥ 0 für benachbarte Potenzen u,v von 1/q. Gleichheit genau dann, wenn alle Blätter auf zwei benachbarten Tiefen liegen. |
| Residuum | e_w=p²/(q−1). Mit K=q/(q−1)² gilt S_N+K·F_N=K·C(T) und 0≤F_N≤q^{−N}. |
| Hilbert–Schmidt-Norm | Als kleinste obere Schranke der endlichen Spaltensummen definiert, ohne Bezug auf die Kollisionssumme. Die Gleichheit mit K·C(T) ist damit ein Satz. |
| Reelle Endpunkte | CutReal 138–169 und CutSpace 92–117 beweisen die Aussagen des Papiers, die Optimalität für jedes Budget eingeschlossen null. |
| §6.3 | Verlangt den vorgegebenen Haar-Raum und Knotenschnitte mit vollständigen Kinderblöcken. Der Text beansprucht nicht mehr. |

## Host

Sieben Module mit Lean 4.35.0 gebaut, Warnungen als Fehler, Rückgabewert 0. `leanchecker` für alle sieben: 0. 95 Deklarationen: 8 axiomfrei, 67 nur `Quot.sound`, 20 `propext` und `Quot.sound`. Kein `Classical.choice`. Die Typen der Endpunkte habe ich in der Quelle gelesen. Die mitgelieferten Prüfskripte liefen nicht.

## Gegenproben

- 1620 zufällige Schnitte für q=2,3,4 mit bis zu acht Teilungen, exakt gerechnet: Identität, Minimum und die Bilanz S_N+K·F_N=K·C(T) stimmen in jedem Fall.
- 160 Repository-Links auf 11 Commits: alle vorhanden. 22 von 22 Prüfsummen stimmen.
- Eigener Satz mit XeLaTeX: 27 Seiten, keine Fehler, gleiche Seitenzahl wie das gelieferte PDF.

## Einordnung

Der Minimalitätsteil ist eine diskrete Konvexitätsaussage und auf Papier kurz. Der Beitrag liegt in der Bindung an die Inverse des Haar-Operators, in der unabhängig definierten Norm und im konstruktiven Beweis für alle Budgets.
