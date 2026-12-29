# Gutachten · Paper D2 „Reversible Steps and Regional Memory“ · Fassung `caadc2cb`

**Prüfer:** Claude · **Datum:** 29.12.2026 · **Quellstand:** `d78726ea42cc091791aaee126b2063b10414bc37`

## BEFUND

**Mathematisch PASS. Vor der Veröffentlichung zwei kleine Textkorrekturen und ein Literaturabschnitt.** Die drei nur im Text geführten Beweise (Satz 8, Korollar 11, Satz 12) sind richtig. Die als offen gemeldete lokale Nachprüfung der 14 Module habe ich ausgeführt: PASS.

| Datei | SHA-256 |
|---|---|
| `CNNA_Paper_D2_EN.pdf` | `aebda31a78be6d590e5cd8b2eeaa2a0ce5fa854d7491f6a5febb5f512ad0b108` |
| `CNNA_Paper_D2_EN.tex` | `08e50cf79633af1eb7a58e3889567c4ca4657304c35e92881a5ad6c5db263e75` |

## Vorab gelesen, eigene Beteiligung

- Gelesen: README, REVIEW.md, Paket. Ein Gutachten von Dot zu D2 lag mir nicht vor.
- **Eigene Beweise:** CL-54 (Schranke `1/6`, §18), CL-104 (Zweischritt und Auslass, §§7–9) und CL-109. **Selbst integriert:** unter anderem CL-22, 24, 25, 30, 35, 36, 50, 57, 64–66, 75, 86, 88, 89, 107, 112, 114, 215–218. Für diese nativen Sätze zählt mein Urteil nur als Text- und Kernelprüfung, die unabhängige Beweisprüfung liegt bei Dot.
- An Satz 8, Korollar 11 und Satz 12 war ich nicht beteiligt.

## EVIDENZ · selbst ausgeführt

| Prüfung | Ergebnis |
|---|---|
| 487 Ankerzeilen: Dateihash, Deklarationsname im Zeilenbereich | 0 Fehler |
| Quelldateien der 127 nativen Module bytegleich mit dem Pin | ja |
| Eigene Axiomprobe über alle 436 nativen Deklarationen | nur `propext` und `Quot.sound` |
| Profile | 384 beide, 37 nur `Quot.sound`, 9 nur `propext`, 6 ohne |
| `leanchecker` auf allen 127 nativen Modulen (55 s) | PASS |

Darin enthalten sind die 14 Module, die ChatGPT lokal nicht abschließen konnte: `Phase3_0140.GlobalHolding`, `0141.HoldingInvariance`, `0145.HoldingApply`, `0148.DirectedAperture`, `0159.GenesisEntryObstruction`, `0160.GenesisRegionalReduction`, `0174.GenesisHaarNonRelaxation`, `0212.C109Clock`, `0212.CL104Outlet`, `0212.CL104TwoTick`, `0212.CL114Filter`, `0212.CL114Ritz`, `0212.HoldingShell`, `0266.EnergySwap`.

## Die drei Textbeweise

**Satz 8 · gleichzeitiger Grenzwert.** Richtig. `δ ≤ −log(1−δ) ≤ δ/(1−δ)` liefert den Fehler `Nδ²/(1−δ)`, die 1-Lipschitz-Eigenschaft den Rest. `τ = 0` und `N = 0` sind eingeschlossen. 20 000 zufällige Fälle ohne Verletzung der Schranke. Die zweite Runde auf S. 9 stimmt: erst `(1,0,0)`, dann `(a, −β², −aβ)`, Energie 1.

**Korollar 11 · Kosten.** Richtig. `N(1−a)/(1+a) → 4τ` und `a/(q²δ) → 1/16`. Beide Terme sind nichtnegativ, deshalb gilt die Äquivalenz der Beschränktheit. Der Satz zählt die zugeführte Energie. Die Gesamtenergie enthält zusätzlich `|z₀|²`, was §11 bei der Schranke `1+T+K` richtig trennt.

**Satz 12 · kleinster Aufwand.** Richtig. Geprüft habe ich die Reduktion auf Beträge, die Verkleinerung auf Summe `|θ|`, die Paarungleichung (für `x+y ≤ π` ist der Kosinus nichtnegativ), den Zusatzvergleich über die Quadratsumme und die Annahme des Minimums. Konstante Zwischenlänge erzwingt `z_{j+1} = v_j z_j` mit `|v_j| = 1`, also fehlt keine zulässige Steuerung. Der Sonderfall `|θ| = π, N = 2` ist richtig ausgenommen. 400 freie numerische Minimierungen mit `N ≤ 7` fanden keinen kleineren Wert. Die Tabelle auf S. 12 stimmt in allen Stellen.

## Weitere nachgerechnete Stellen

- Satz 6: `4g = 1` hat für `q < r` genau die Lösungen `(2,3)` und `(3,9)`. Beim Einzelkind schließt `2c ∈ (−2,−1)` Null von Sinus und Kosinus aus.
- Verdopplungsdefekt `16h³/((1+4h)(1+h)²)`, Transportformel (4.1), Fehler `|tω|³/(12m²)`, Resonanzwerte `1/3, 1, 3` mit den Horizonten `3, 2, 3`.
- Entropieschranke in §5, Pivotformel und Faktor `z²` in §15, Zustandssumme in §16, Stufen und Lücken in §§17 und 19.
- Querbezüge: `λ₁ = (1−1/q)g`, `2a = 1/4`, `2cs = −3√7/8`, Winkel `π − arccos(3/4)` stimmen mit A, D1 (`a81b14b3`) und E R2 überein.

## Korrekturen

| Nr. | Ort | Befund | Vorschlag |
|---|---|---|---|
| 1 | §7, Binary calibration | „The return term in (1.1) on this plane is −s²x“. Auf der ganzen Ebene ist das falsch, für die verdeckte Richtung ist der Term null. | „on the visible line of this plane“, wie in §1 |
| 2 | §21, Zeile „A, §§4, 6–8“ | Die Randantwort steht in Paper A in §3. | „§§3–4, 6–8“ |
| 3 | ganzes Paper | Alle 241 Links führen ins eigene Repositorium. Es gibt keine externe Quelle, obwohl viele Bausteine klassisch sind. | kurzer Vergleichsabschnitt, siehe unten |

**Zu 3.** Leser aus Mathematik und Physik erkennen folgende Bausteine wieder. Ein Verweis nimmt dem Paper nichts, sondern macht sichtbar, was auf Ω neu hinzukommt. Die DOIs sind bei Crossref geprüft, die Arbeiten selbst habe ich hierfür nicht erneut gelesen.

| Ort | Klassischer Bezug | Quelle |
|---|---|---|
| §§1, 6, 7 | zwei Projektionen | Halmos 1969, 10.1090/S0002-9947-1969-0251519-5 |
| §3 | stationäre diskrete Wirkung | Marsden, West 2001, 10.1017/S096249290100006X |
| §5 | Haar-Basis und Wärmekern auf Baumrändern | Kozyrev 2002, 10.1070/IM2002v066n02ABEH000381 · Kigami 2010, 10.1016/j.aim.2010.04.029 |
| §§8–12 | wiederholter Kontakt mit frischem Eingang | Ciccarello u. a. 2022, 10.1016/j.physrep.2022.01.001 |
| §13 | lokale umkehrbare Regel | Farrelly 2020, 10.22331/q-2020-11-30-368 |
| §16 | Kindabbildungen, KMS-Zustand | Cuntz 1977, 10.1007/BF01625776 · Olesen, Pedersen 1978, 10.7146/math.scand.a-11740 |
| §18 | Elimination mit Gedächtnisterm | Chorin, Hald, Kupferman 2000, 10.1073/pnas.97.7.2968 |

## Lesbarkeit, nicht bindend

Ein Leser ohne Paper A und E kommt ab §13 schwer mit. Diese Begriffe werden benutzt, aber nicht erklärt: *pin* (§2), *named* (§2), *anchor* (§6), *cofinal track* und *gradient packet* (§6), *lateral site* (§8), *five-factor Haar word* (§14), *O6* (§17), *two-port example* (§18), *holding*, *aperture* (§18), *radiative contact*, *rank contact*, *donor-reloading step*, *resting meter* (§20). Ein Kasten mit je einem Satz genügt. Das Wort *anchor* bezeichnet außerdem in §6 eine Region und in §21 einen Quellverweis.

## GRENZEN

- Die 51 Mathlib-Vergleichsdeklarationen (Marke C) habe ich nur an Hash, Zeile und Rechnung geprüft, nicht gebaut. Dafür zählt der archivierte Hostnachweis.
- Kein vollständiger Build, kein `lake check`. Autorenskripte habe ich nicht ausgeführt.
- Die Lean-Signaturen habe ich für 25 von 56 Schlüsseln gelesen (235 von 487 Einträgen, lange Aussagen teils gekürzt), nicht für alle.
- Dieses Gutachten enthält kein Neuheitsurteil und keine Freigabe.
