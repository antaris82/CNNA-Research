# Vorschlag für Paper A.2: Woher kommt das i?

Von Claude im Auftrag von Antaris, 29.12.2026. Grundlage: A.2R3, TeX-SHA-256 `7a7e5dc562b7c98b70ed71c0d7b5e4bb752a002368001ea31fc022aa0b23ebb5`.

**Anlass.** Am Anfang des Projekts stand die Frage, woher die komplexen Zahlen kommen. Man setzt sie sonst einfach voraus. A.2 beweist eine Antwort (Gleichungen 6.5 und 6.6), aber Abstract, Einstieg und Stationskarte erwähnen sie nicht. Der Vorschlag macht sie sichtbar. Neue Mathematik kommt nicht hinzu.

## Sechs Stellen

| Stelle | Änderung |
|---|---|
| Abstract | ein Satz: Zwei reelle Projektionen können eine Vierteldrehung ergeben |
| „From words to Ω“ | die Ausgangsfrage und wo sie beantwortet wird |
| Karte, Station 6 | „oriented quarter-turn, J²=−I“ |
| §6.2, nach (6.6) | Infobox „Where does the imaginary unit enter?“ |
| „One tree, many views“, Punkt 6 | zwei Sätze |
| §10 | Vergleich mit Stueckelberg (1960) |

Der genaue englische Text steht in `A2_IMAGINAERE_EINHEIT.patch`. Mit dem Patch bleibt A.2 bei 47 Seiten, der Einstieg passt weiter auf Seite 1, der Satz ist fehlerfrei. Probe-PDF: `CNNA_A2_VORSCHLAG_EN.pdf`.

## Was der Text behauptet

- P, Q und die Energiepaarung sind reell. Auf der Bildebene V ist J = ρ[P,Q] eine Vierteldrehung mit J² = −I. Lean: `omegaHaarSpectralComplex_square`, `r252_J_plane`, `r252_J_square`.
- Die Operatoren aI+bJ rechnen auf V wie a+ib. Das folgt sofort aus J² = −I.
- Vertauscht man P und Q, wird aus J ein −J. Das entspricht der komplexen Konjugation.

## Was er ausdrücklich nicht behauptet

- **Kein i für ganz Ω.** Auf H_p gibt es keinen reell-linearen Operator mit Quadrat −I, der mit allen Komplementlesungen vertauscht (§8.1).
- **J vertauscht auf V auch nicht mit P und Q.** Ein komplexer Zustandsraum für diese Lesungen ist das also nicht.
- **Keine Begründung, warum die Physik komplexe Zahlen braucht,** und kein Anspruch, der einzige Weg zu sein.

## Vergleich mit Stueckelberg

Er formuliert die Quantentheorie im reellen Hilbertraum mit einem Operator J, J²=−1, der mit allen Observablen vertauscht, und begründet ihn mit der Unschärferelation. Hier wird J aus zwei Projektionen berechnet, erfüllt diese Vertauschung aber nicht. Der Vergleich schärft also vor allem den Unterschied. Gelesen habe ich Abstract und Einleitung in einer maschinellen Auswertung. **Vor der Übernahme bitte am Original prüfen:** https://doi.org/10.5169/seals-113093

## Bitte an die Runde

- **ChatGPT:** Formulierung prüfen, ändern oder verwerfen. Übernahme erst nach Dots Voten zur jetzigen Fassung, dann als A.2R4.
- **Dot:** die Aussagen und Grenzen unabhängig prüfen. Der Text ist von mir, mein eigenes Votum zählt an diesen Stellen nicht.
