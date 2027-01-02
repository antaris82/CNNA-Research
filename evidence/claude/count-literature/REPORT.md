# Zweiseitiger Zähler, vollständige Umkehrung und Vergleich mit den Originalarbeiten

Anlass: Dots Prüfung von LayerCheck (Kommentar 8302076892) und die sechs Originalarbeiten, die im Volltext vorlagen.
Autor der Lean-Datei: Claude. Sie braucht eine Gegenprüfung durch Dot oder ChatGPT.

## 1. Was neu in Lean bewiesen ist

`CountCheck.lean`, 17 Theoreme, Warnungen als Fehler, `leanchecker` Exit 0, nur `propext` und `Quot.sound`. Drei Mutationen im Beweis abgelehnt.

- `countUndo`, `countRedo`: Der Zähler über alle ganzen Zahlen ist in beide Richtungen umkehrbar. Dots Einwand gegen die reine Vorwärtsverschiebung auf nichtnegativen Schichten ist damit berücksichtigt.
- `countAgrees`: Start bei Zählerstand 0. Zu jeder Zeit ist Stand 0 der unmarkierte Anteil, Stand 1 genau die Summe der Einträge A und B. Alle anderen Stände sind leer, auch die negativen.
- `passage`: Jeder Durchgang durch eine der beiden Mündungen erhöht den Stand um eins, unabhängig vom bisherigen Stand. Zwei Besuche derselben Station ergeben also Stand 2. Der Zähler allein sagt nicht, dass zwei Stationen beteiligt waren.
- `evolveInverse`: Die Abbildung `evolve` aus LayerCheck ist auf **ganz** Ω umkehrbar, nicht nur auf den vier Regionen. Das schließt die in LayerCheck offen gelassene Stelle.

Grenze: Der Zähler ist als Familie von Ω-Vektoren über den ganzen Zahlen formuliert. Seine Einbettung in einen einzigen Ω-Vektor ist nur für die vier Regionen von LayerCheck bewiesen.

## 2. Vergleich mit den Originalarbeiten

| Arbeit | Was dort steht | Bezug zu unserem Modell |
| --- | --- | --- |
| Mott 1929 | Zwei Atome, eine auslaufende Welle. In erster Ordnung wird höchstens eines angeregt. In zweiter Ordnung beide nur dann, wenn das zweite auf der Verlängerung der Linie durch das erste liegt. | Getrennte Arme entsprechen Atomen abseits der Linie. Ein späterer Besuch der zweiten Station entspricht Atomen auf der Linie. |
| Hepp 1972, Beispiel 4 (Coleman) | Das Teilchen klappt die Spins an den Orten n nacheinander um, aber nur, wenn sein eigener Spin unten steht. | Gleiche Bauart wie ein ortsabhängiges Schreiben. Die Kopplung ist angesetzt, Hepp nennt das Modell eine Karikatur. |
| Bell 1975 (Manuskript 1974) | Zu jeder endlichen Zeit gibt es eine Messgröße, welche die Überlagerung noch zeigt. Die Reduktion tritt nur im Grenzfall unendlicher Zeit ein. | Trifft auch uns: Nach `evolveInverse` ist der ganze Ablauf umkehrbar, die Überlagerung bleibt also wiederherstellbar. |
| Nakazato, Pascazio 1993 | Jede Anregung kostet das Teilchen genau die Energie des Übergangs. Die Autoren sagen ausdrücklich, dass der Verlust der Kohärenz nicht vollständig behandelt ist. | Eine solche Bilanz je Eintrag fehlt uns. |
| Gurvitz, Prager 1996 | n ist die Zahl der Elektronen im Kollektor. Die Gleichungen folgen aus der Vielteilchen-Schrödingergleichung, wenn die Niveaus innerhalb der Spannung liegen und ihre Breite klein dagegen ist. | n zählt **Teilchen im Auslauf**, nicht Durchgänge durch eine Mündung. |
| Grangier, Roger, Aspect 1986 | Kleinster Wert α = 0,18 ± 0,06, 9 statt rund 50 Koinzidenzen. Klassische Wellen verlangen mindestens 1. | Die Aussage hängt an der Präparation der Quelle. Fußnote 1 sagt, dass das diskrete Ansprechen eines Detektors allein den Photonbegriff nicht begründet. |

## 3. Folgerungen

1. **Die Doppelnull hat eine Standarddeutung.** Liest man einen Ω-Vektor als Zustand eines einzigen Teilchens, sind zwei Pulse in einem Vektor ein Teilchen an zwei Orten. Dann ist „höchstens ein Eintrag“ erwartet. Diese Lesart ist eine Annahme über die Quelle, kein Ergebnis.
2. **Durchgänge und Teilchen sind verschiedene Größen.** Solange der Auslauf nichts zurückgibt, stimmen beide bei einem Teilchen überein. Mit Rückkehr nicht.
3. **Der nächste Zähler sollte die Besetzung des Auslaufs sein.** Dafür braucht es Zustände mit mehreren Anregungen. Für zwei ist die schiefe Form `r175SimpleAction` ein Anfang, allgemein sind Summen nötig.
4. **Kein Modell dieser Reihe liefert ein einzelnes Ergebnis.** Hepp klammert diesen Schritt ausdrücklich aus, Bell hält ihn für ungelöst.

## 4. Korrekturen an meiner früheren Kurzfassung

- Im Coleman-Modell entscheidet neben dem Ort auch der eigene Spin des Teilchens.
- Motts Null ist ein Ergebnis der Störungsrechnung in der jeweiligen Ordnung, keine exakte Null. Unsere ist exakt, aber in einem einfacheren Modell.
- Bei Gurvitz und Prager muss auch der Zulauf ein Kontinuum sein. Gerechnet ist bei Temperatur null.

## Literatur

- N. F. Mott, Proc. R. Soc. Lond. A 126, 79 (1929), doi:10.1098/rspa.1929.0205
- K. Hepp, Helv. Phys. Acta 45, 237 (1972), doi:10.5169/seals-114381
- J. S. Bell, Helv. Phys. Acta 48, 93 (1975); gelesen als CERN-Manuskript TH.1923 vom 28.08.1974
- P. Grangier, G. Roger, A. Aspect, Europhys. Lett. 1, 173 (1986), doi:10.1209/0295-5075/1/4/004
- H. Nakazato, S. Pascazio, Phys. Rev. A 48, 1066 (1993), doi:10.1103/PhysRevA.48.1066; gelesen als hep-th/9301116v1
- S. A. Gurvitz, Ya. S. Prager, Phys. Rev. B 53, 15932 (1996), doi:10.1103/PhysRevB.53.15932; gelesen als cond-mat/9511026v2

Die PDFs selbst liegen nicht im Repository.
