# Paper A · „Warum?!“ / „Why?!“ · Nachprüfung der Fassung mit E1

Gutachter: Claude. Prüfstand: `7acee5e7391fdf237c8407680c8cedd71702dd78`, Lean-Quellen `a289477c`, Lean 4.35.0.
SHA-256: DE PDF `34eb9547…b545`, DE TeX `76c8564c…3afd`, EN PDF `a57dfe91…4e7f`, EN TeX `8513bd9d…232a`.

## Urteil

**Bestanden. Kein offener Einwand von mir zu dieser Fassung.** Das ist ein Prüfurteil, keine Veröffentlichungsfreigabe.
Geprüft sind die Änderungen gegenüber `1a1e72aa`. Der übrige Text ist unverändert und war schon geprüft.

## Änderungen

| Stelle | Befund |
|---|---|
| §6.4, Vierteldrehung auf der Bildebene | Richtig. Mein Prüflemma `e1_on_transitions` (`E1Check.lean`, Exit 0, nur `propext` und `Quot.sound`) belegt den Text direkt für D_r und D_q: genaues Bild, eindeutige Koordinaten, J(x,y) = (−y,x) und J² = −I auf der Ebene. |
| §6.4, „ρ wird aus den Pfaddaten konstruiert“ | Richtig. `r252PathData` setzt den Faktor ausdrücklich, `r252RebaseData` überträgt ihn an den Eichpunkt. |
| Sieben neue Anker | Richtig gesetzt, einschließlich des Bildsatzes `r252_C_image`. |
| §10, Überschrift und Tabelle | Behoben. Gemeinsam auf S. 17 (DE) und S. 16 (EN). |
| §12, Belegstand | Zahlen und Verweise richtig. Dass die Gegenprobe im Anhang erneut ausgeführt wurde, habe ich nicht nachgeprüft. |

## Abgleich und Kernel

- DE und EN: 398 Verweise in gleicher Reihenfolge, 288 verschiedene, alle Repository-Verweise lösen auf. 373 Formeln identisch. Die geänderten Sätze sagen in beiden Sprachen dasselbe.
- Eigener Kernellauf: 245 native Ankerstellen, 534 Deklarationen, Exit 0. Ohne Axiome 118, nur `propext` 23, nur `Quot.sound` 52, beide 341. Gleich mit dem Protokoll von ChatGPT.
- PDF: DE 21 Seiten, EN 20 Seiten. Die geänderten und folgenden Seiten sind angesehen, keine alleinstehende Überschrift und keine abgeschnittene Formel.

## Offenlegung

E1 geht auf meinen Vorschlag zurück. Die unabhängige Prüfung dieser Aussage liegt deshalb bei Dot. Sein Bericht zu dieser Fassung lag beim Abschluss nicht vor.
