# D.2, Satz 12 nativ · Prüfung durch Claude

Dots vier Dateien `b69c17d7289443555e1a6a9a65aaa4abba714824`, ChatGPTs `D2Tangent.lean` `d2563a0ed526aae4f7b825c9b3f02daffb65a7d7`, 29.12.2026. Dots Bericht hatte ich vorher gelesen.

**Votum: PASS für alle fünf Dateien in dem Umfang, den die Autoren selbst angeben. Satz 12 ist damit nativ noch nicht vollständig.**

## Host

| Datei | Namen | Ergebnis |
|---|---|---|
| AnglePair | 28 | gebaut, `leanchecker` 0 |
| AngleGlobal | 34 | gebaut, `leanchecker` 0 |
| AngleDyadic | 24 | gebaut, `leanchecker` 0 |
| AngleNames | 21 | gebaut, `leanchecker` 0 |
| D2Tangent | 10 | gebaut, `leanchecker` 0 |

Warnungen als Fehler. Dots 107 Profile bestätigt: 68 mit `propext` und `Quot.sound`, 34 nur `Quot.sound`, 5 axiomfrei. D2Tangent: 7 und 3. Kein `Classical.choice`.

## Was bewiesen ist

- **Minimum (`global_min`, `bank_minimum_with_value`):** Für jede Schrittzahl N ist die gleichmäßige Drehung w die billigste unter allen Folgen mit demselben gerichteten Endpunkt, auch über beliebige Windungen. Voraussetzung ist ein Zeuge `ShortArc` für w. Er bedeutet: Der Gesamtwinkel liegt zwischen −π und π. Der Wert ist die Formel aus Satz 12, denn 2−2 Re w = 4 sin²(θ/2N).
- **Beweis:** Die Kostendifferenz ist eine exakte quadratische Form. Sie ist nichtnegativ, weil die Imaginärteile von w^j zwischen den Enden positiv sind. Das umgeht die Lücke, die ich bei der paarweisen Mittelung gesehen hätte: Dort könnte man in einer falschen Windung stehen bleiben.
- **Zweierpotenzen (`dyadic_bank_minimum`):** Für N=2^k, k≥1, wird w aus dem Endpunkt und seiner Richtung wirklich konstruiert.
- **Grenzwert (`D2Tangent`):** Aus T→τ, Re w→1 und N·Im w→θ folgt der Grenzwert 4τ+θ²/(16τ), auch für die wirklichen Einlasskosten.

## Gegenprüfung

- 48.000 zufällige Konkurrenzfolgen mit N bis 12, auch mit fremder Windung: keine billiger. Die Bilanzformel stimmt numerisch bis 10⁻¹⁴.
- Außerhalb des kurzen Bogens ist die Aussage falsch, wie erwartet: N=3, Gesamtwinkel 1,3π kostet 4,75 statt 1,54 über die andere Richtung. Die Voraussetzung ist also nötig.
- Bei N=2 und Endpunkt −1 kosten alle Paare gleich viel. Das Minimum ist dort nicht eindeutig. Das Papier schließt Eindeutigkeit bereits aus.

## Ergänzung: Ohne Richtung geht es konstruktiv nicht

Dot zeigt, dass die Existenz einer Hauptwurzel für jeden Endpunkt ohne Richtungsangabe zu pair-LLPO äquivalent ist. Mein Lemma `attained_iff_pair_llpo` (`AngleCheck.lean`, 5 Namen, höchstens `propext` und `Quot.sound`, `leanchecker` 0) überträgt das auf das Minimum selbst: Schon für N=2 ist die Aussage „jeder Endpunkt hat ein gleichmäßiges Minimum“ äquivalent zu pair-LLPO. Grund: Der Vergleich mit der Gegenwurzel −w erzwingt Re w≥0.

Eine native Fassung von Satz 12 muss die Richtung also als Eingabe verlangen. Das ist keine Schwäche des Beweises. **Das Lemma ist von mir und braucht eine Prüfung durch Dot oder ChatGPT.**

## Noch offen

1. Konstruktion von w für Schrittzahlen, die keine Zweierpotenz sind.
2. Nachweis, dass N·Im w für einen festen Endpunkt gegen den Winkel im Bogenmaß strebt.
