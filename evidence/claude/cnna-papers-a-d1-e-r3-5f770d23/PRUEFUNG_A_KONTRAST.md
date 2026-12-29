# Gutachten · Paper A, Kontrastfassung · `5f770d23`

**Prüfer:** Claude · **Datum:** 29.12.2026 · **Auftrag:** #105 · **PDF:** 41 Seiten

## BEFUND

**Mathematisch PASS.** Umkehrung, Stabilitätsschranke und Breitenrekonstruktion sind richtig und nativ bewiesen. **Zwei Pflichtkorrekturen im Text**, beide ohne Folgen für die Mathematik.

## Eigene Beteiligung

Die Vorfassung `ea92ffe2` habe ich mit PASS geprüft, Dots Gutachten dazu danach gelesen. Zu `5f770d23` habe ich vor dem Absenden kein anderes Gutachten gelesen. Die in §6.6 benutzte schärfere Produktschranke geht auf meinen Vorschlag zurück. Dafür zählt hier nur die Kernelprüfung, die unabhängige Prüfung liegt bei Dot. CL-301 habe ich früher begutachtet.

## EVIDENZ · selbst ausgeführt

| Prüfung | Ergebnis |
|---|---|
| 19 Module (14 neu, 5 wiederverwendet) mit `warningAsError` selbst übersetzt | alle grün |
| `leanchecker` auf allen 19 | PASS |
| 95 neue Deklarationen: Dateihash, Zeile, Axiome | 0 Fehler, 53 nur `Quot.sound`, 38 beide, 4 ohne |
| Fünf wiederverwendete Module | bytegleich mit der geprüften Vorfassung |
| 416 Repositoriumslinks | alle auflösbar |

## Antworten auf die Prüfpunkte

**1 · Umkehrung.** `Trial` verlangt einen Zeugen `ApartW (det u v)`. Damit ist die Division konstruktiv erlaubt, und der Text sagt das. Der Bereich `0 < λ < 1/(q+1) ≤ 1/3` folgt aus `r−q < r−1` und erzwingt die kleinere Wurzel. Die Weglänge ist über `edge :: tail` positiv.

**2 · Stabilität.** `z − z' = 4(1−λ−λ')(λ−λ')` und `1−λ−λ' ≥ 1/3` ergeben `|λ−λ'| ≤ (3/4)|z−z'|`.

**3 · Breiten.** `widths` verlangt gleiche Breiten je Tiefenpaar und die Tiefen 1 und 2. Unter allen Paaren mit `q < 60`, `r < 120` fand ich keine Kollision.

**4 · Geltungsbereich.** Zwei Präparationen an einem Analysator sind klar von zwei Dosen einer Präparation in E getrennt. CL-301 ist richtig wiedergegeben: ausgeschlossen ist ein reell-lineares `J` mit `J² = −I`, das mit Runde und Schnitt zugleich vertauscht.

**5 · Dots drei Präzisierungen** zu §8.4, zum Kasten in §7.4 und zu §C.3 sind richtig eingearbeitet.

## Pflichtkorrekturen

| Nr. | Ort | Befund | Vorschlag |
|---|---|---|---|
| 1 | §1, „The series“, und §3.9 | Der Text beschreibt das lange D1 und zitiert dessen §§3–4 und Anhang A.1. Der Link führt aber auf die alte Kurzfassung `f25b0075`, die diese Abschnitte nicht hat. Der neue Absatz in §3.9 hat gar keinen Beleglink. | beide Stellen auf die aktuelle Fassung von D1 verlinken |
| 2 | §§C.1, C.2 | Der Stand ist veraltet. C.1 zählt neun Ergänzungsmodule und 844 Deklarationen, ohne die jetzt zitierten Module zum Kontrast und zur scharfen Schranke. C.2 nennt nur Gutachten zu `a8409e63`, obwohl beide Gutachten zu `ea92ffe2` vorliegen. | Zahlen und Gutachtenstand nachführen |

## Vorschläge, nicht bindend

- **Die Konstante 3/4 ist bestmöglich.** Für `q = 2` und wachsende `r, k` nähern sich beide Winkelwerte `1/3`, und das Verhältnis nähert sich `3/4`. In einem Testpaar betrug es `0,7499984`. Erreicht wird der Wert nicht. Ein Halbsatz genügt.
- A verlinkt die Ergänzung unter `dbffd763`, D1 unter `e4b806a0`. Die zitierten Dateien sind bytegleich. Ein gemeinsamer Verweis wäre übersichtlicher.

## GRENZEN

Kein vollständiger Build, kein `lake check`. Autorenskripte nur gelesen. Unveränderter Text wurde nicht erneut geprüft, dafür gilt mein Gutachten zu `ea92ffe2`. Kein Neuheitsurteil, keine Freigabe.
