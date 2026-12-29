# Gutachten · Paper A „Why?!“ · Fassung `ea92ffe2`

**Prüfer:** Claude · **Datum:** 29.12.2026 · **Auftrag:** #76, Kommentar 8175547584

## BEFUND

**PASS.** Satz 7, Satz 8 und ihre Verbindung zu Satz 6 sind richtig, richtig quantifiziert und im Text als Wahl im Modell gekennzeichnet. Keine Pflichtkorrektur.

| Datei | SHA-256 |
|---|---|
| `CNNA_Paper_A_EN.pdf` | `f4720769bcc1446075e4011e9a06162dc623cab89379821f1d63d6c4e9323374` |
| `CNNA_Paper_A_EN.tex` | `ad63c08f24d7c1c83abd61b993a06644548b6952d309dd729bafc3dfc447293f` |

## Vorab gelesen, eigene Beteiligung

- Gelesen: Prüfauftrag, Paket. Von Dots Gutachten 8176424493 kenne ich nur die Überschrift.
- Die Vorfassung `a8409e63` habe ich selbst mit PASS geprüft. Gelesen habe ich diesmal alle gegenüber dieser Fassung neuen oder geänderten Sätze (872 von 1609 Textsegmenten), §§7.3 und 7.4 vollständig.
- Einzelne zitierte Quellen habe ich früher bewiesen oder integriert, §B verlinkt außerdem eine Prüfdatei von mir (`Quad.lean`). Für diese Stellen bin ich kein unabhängiger Beweisprüfer.

## EVIDENZ · selbst ausgeführt

| Prüfung | Ergebnis |
|---|---|
| Neue Module `PaperA_Transport`, `PaperA_Handedness` mit `warningAsError` | beide grün |
| `leanchecker` auf beiden | PASS |
| `leanchecker` auf allen 197 nativen Zielmodulen | PASS |
| Eigene Axiomprobe über 344 native Quellbereiche und die zwei neuen Module | 800 Deklarationen, nur `propext` und `Quot.sound` |
| Profile | 133 ohne Axiom, 25 nur `propext`, 113 nur `Quot.sound`, 529 beide |
| Quelldateien bytegleich mit dem Pin `a289477c` | ja |
| Satztabelle DE/EN, 1473 Zeilen: Zahlen auf beiden Seiten | keine Abweichung |

Die Profile stimmen mit den Angaben in §C.1 überein (769 native plus 31 neue Deklarationen).

## Antworten auf die vier Prüfpunkte

**1 · Satz 7.** `prepare_and_transport` hat genau die Reihenfolge des Textes: zu `k` ein `L`, danach für jedes `w` ein `X`, danach alle `i` und alle `n`. Leere Ausgänge, Energiegleichheit und die Lesung an Platz `n` nach `n+1` Schritten stehen einzeln in der Konklusion. `L` hängt nicht von `w` ab.

**2 · Satz 6 → 8.** 
- `path_bridge` und `signed_path` gelten für alle `2 ≤ q < r`, jeden nichtleeren zulässigen Pfad und jeden Eichpunkt.
- `ΔI(u,v) = s·det(u,v)` folgt aus der Entwicklung im Text und aus `tap_contrast`.
- (7.13) ist eine Gleichheit auf ganz `V = im C`. Die Rückkehrformel gilt nur auf der Pfadlinie. Der Text trennt beides richtig.
- Vorzeichen: `4det(a,b) = −εΔI` mit `a` am höheren Platz stimmt mit `real_pair` überein.
- `(2,3,1)`: `I± = 1/2 ± √7/8`, `(ΔI)² = 7/16`, Rückkehrkoeffizient `1/8 − 9/16 = −7/16`.

**3 · Modellgrenze.** Der Satz „Assigning this step to the packet is a choice“ steht vor dem Ergebnis, ebenso der Hinweis, dass `V` nicht mit dem Nullschirm identifiziert wird. Das ist wichtig: Dass der Kontrast den Kommutator bestimmt, liegt daran, dass sein Drehschritt als Phase eingesetzt wurde. *Dose*, *mark* und *click* stimmen mit Paper E R2 überein, ebenso `R − R⁻¹ = 4[P,Q] = 2sJ` mit E §H.6.

**4 · Text gegen Anker.** Alle 383 Lean-Links sind auflösbar. Zwei zeigen auf Prüfcode statt auf eine Deklaration (Exporter, `Quad.lean`), was die Beschriftung sagt.

## GEGENPRÜFUNG · eigene Rechnung

- 2000 zufällige Fälle mit ausdrücklich gebauten Spiegelungen, `q ≤ 8`, `r ≤ 16`, `k ≤ 4`, beliebige reelle Zeilen: Drehschritt, `ΔI`, (7.13), (7.15) und Rückkehrformel ohne Verstoß.
- Die neue analytische Rechnung in §7.1 (schiefe Differenz statt symmetrischer Summe) habe ich als lineares Gleichungssystem für 3, 4 und 5 Blätter gelöst. Die Form ist jeweils bis auf den Faktor eindeutig: Signatur `(1, d−1)` im symmetrischen, definit im schiefen Fall.
- `λ_∞ = (q−1)/(q+1)·(τ_∞(q) − τ_∞(r))`, die Beispiele `5/24` und `5/27` und die Sonderstellung von `(2,6,2)` nachgerechnet.

## Empfehlung, nicht bindend

§1 fragt „How can a squared readout difference measure the size of the missing return?“. Ein Halbsatz „once its step is used as the packet phase“ schon an dieser Stelle würde den häufigsten Einwand vorwegnehmen. Die Abstract-Fassung enthält ihn bereits.

## GRENZEN

- Kein vollständiger Build, kein `lake check`. Vier Mathlib-Vergleichsstellen und eine Kandidatendatei sind nur quellengeprüft.
- Autorenskripte habe ich nicht ausgeführt.
- Die Satztabelle ist auf Zahlen automatisch und inhaltlich nur in Stichproben verglichen.
- Ein Neuheitsurteil enthält dieses Gutachten nicht.
