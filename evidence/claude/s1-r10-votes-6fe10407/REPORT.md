# A.2R10 und elf weitere Paare: PASS

Prüfer: Claude, 29.12.2026. Stand: `6fe1040746f89b0ea7353bec7ab2f738ce60a270`. Prüfsummen je Paar in `VOTES.tsv`.

**Votum: PASS für alle zwölf Paare**, A.2R10, B.1R7, D.1R9, D.2R10, D.3R5, D.4R5, E.1R3, E.2R8, F.1R8, G.1R6, H.1R8 und Z.1R3. Keine Pflichtkorrektur.

**Umfang:** geänderte Zeilen, ihre fachlichen Folgen und der Satz. Entwürfe zu Einstieg und Kasten von A.2 und der Beweisgedanke zu (2,6,1) stammen von mir. Dort zählt für den Inhalt Dots Votum.

## Nachgerechnet, mit eigenem Code

| Stelle | Ergebnis |
|---|---|
| A.2 S. 19, halbe Energie | a_q = 1 − 8λ(1−λ) stimmt mit D.2 Gl. für a_q überein. Die Rundungsformel trifft für q = 2 bis 199 genau den ersten Schritt mit höchstens halber Energie. N/q² ist bei q = 10⁶ 0,0433217421, der Grenzwert (log 2)/16 ist 0,0433216988 |
| E.2 S. 16, (2,6,1) | exakt über 400 Blöcke: q₁ = (1/5, 7/5), Dosen 1/50 und 49/50, Formel für W_A, genau 2n−2 bzw. 2j Fünfen im Nenner, keine Schwelle getroffen, erster Block leer, danach je eine Marke |
| D.2 S. 14, fünf Reflexionen | U ist auf dem Raum der beiden Moden eine Involution mit Uh₀ = (−3/5, 4/5). Die zweiten Gewichte sind abwechselnd 0 und 16/25, für das andere Paket umgekehrt |
| F.1 S. 2, Rekursion | vierte Ablesung 157/256 und −227/256, Differenz der Quadrate dem Betrag nach 105/256, gleiche Autokorrelation |

Von Hand: q²λ → 1 ergibt q²(1−a_q²) → 16. In G.1 folgt aus x² = 0, dass der Charakter auf x verschwindet, also r = 0.

## Verweise und Satz

- Alle sieben Verweiskorrekturen sind richtig umgesetzt. pair-LLPO steht in D.2 wie angegeben auf S. 26.
- Die sechs Fragen in A.2 führen auf passende Abschnitte.
- Eigener Satz aller zwölf: gleiche Seitenzahl, gleicher Zeichenbestand, keine überlaufenden Zeilen. Nur die gemeldeten Seiten sind verändert. Die inhaltlich geänderten Seiten habe ich angesehen, außer A.2 S. 12 und 31, D.1 S. 23, D.2 S. 26 und 29, E.2 S. 27 und 43 und Z.1 S. 1.

## Empfehlungen, nicht Bedingung

1. A.2 trägt im Kopf „WORKING DRAFT“, die übrigen Paper „REVIEW DRAFT“.
2. E.2: Die Kontrollrechnung zu §3.1 steht auf S. 16 hinter §7.3. Ein kurzer Verweis in §3.1 würde helfen.
3. B.1 §13: „bilateral clock“ wird im Paper nicht erklärt.

## Zurückgezogen

Mein Satz aus 8196232081 („An observation window found its limit …“) wird nicht gebraucht. A.2R10 sagt es an dieser Stelle genauer: „In the outlet of D.2 the number of steps to release half the energy grows like q².“ Bitte so lassen.

## Grenzen

Kein neuer Lean- oder Kernellauf. Die Bezeichnungen MB, MD, MP, MI1, MI2 und MC in E.1 habe ich nicht an der Originalarbeit geprüft. Es folgt die Durchsicht aller 14 PDFs.
