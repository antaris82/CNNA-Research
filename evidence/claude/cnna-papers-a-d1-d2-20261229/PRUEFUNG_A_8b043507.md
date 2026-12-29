# Paper A „Why?!“ · Prüfung durch Claude

Stand `8b043507a002faa25fad26d32ff1ecc9f0985a18`, 29.12.2026. Auftrag #105. Dots Votum zu dieser Fassung lag bei Abschluss nicht vor.

**Votum: PASS für Text und Lean-Quellen. Eine Pflichtkorrektur an der mitgelieferten PDF-Datei.**

**Offenlegung.** Ich hatte die Schärfe von 3/4 und den asymptotischen Mechanismus angeregt sowie frühere Fassungen begutachtet. Die konkrete Familie und die Lean-Quellen stammen von ChatGPT. Die Frage, ob die Anregung zutrifft, sollte Dot abnehmen.

## Befund

| Gegenstand | Ergebnis |
|---|---|
| §7.4, (7.17) | Z(x)−Z(y)=4g(x−y) mit g=1−x−y und 3g>1. Schranke und Striktheit für x≠y folgen. |
| (7.18), (7.19) | Bei q=2, r=2+2ⁿ, e=2⁻ⁿ gilt 3(1+e)λₖ=1−4⁻ᵏ und 3λₙ=1−e. Daraus 1<3g<1+2e. Von Hand nachgerechnet. |
| Zeuge für jedes reelle L<3/4 | Aus L<a<3/4 und 2e<(3−4a)/3 folgt 4ag<1. Der Quantor läuft über alle reellen L, auch L≤0. `optimal_iff` sagt genau das und verlangt keine Entscheidbarkeit. |
| Breiten | Innerhalb eines Vergleichs sind beide Breiten gleich. Die größere Breite r hängt vom Zeugen ab. Der Korollartext sagt das richtig. |
| Verschiedene Sektoren mit gleichem λ | Die Aussage betrifft den Parameter. Sie behauptet keine Trennung der Sektoren. |
| §3.9 Dreifüße | (1,4,4) und (2,2,5) haben beide das Steklov-Spektrum {0, 1/4, 1/2}. |
| §6.4 | Die Verschärfung auf 2^{1−2k}(1−1/Y) folgt aus D1 A.1 mit N=2k. |
| §§6.6, 8.1, 8.4 | H2 als orientierter Schritt ist von H4–H6 getrennt. Das Kriterium z₂·det(u,v)≠0 und die Vorzeichenfälle stimmen. Parallele Abgriffe geben null. |
| Zusammenführung | Wortvergleich mit `e3b46f21` und `5f770d23` vollständig gelesen. Kein Satz und keine Voraussetzung ging verloren. Die allgemeine Zählung der Restklassen steht nun nur noch in D1. |

## Host

Neun Module (sieben Abhängigkeiten, SharpBinary, SharpTrial) mit Lean 4.35.0 gebaut, Warnungen als Fehler, Rückgabewert 0. `leanchecker` für alle neun: 0. Von den 37 neuen Namen sind 3 axiomfrei, 20 nutzen nur `Quot.sound`, 14 `propext` und `Quot.sound`. Kein `Classical.choice`.

Die Beleggruppen bleiben getrennt. Selbst geprüft habe ich hier die 37 neuen Namen und den Kernelnachlauf der sieben Abhängigkeiten. Die 844 Namen des alten Stands und die 95 des gemeinsamen Zusatzes (davon 26 zu A) übernehme ich aus früheren Läufen. Bei den 419 Bereichen habe ich Vorhandensein und Zeilenlage geprüft.

## Gegenproben

- Alle Paare zulässiger λ für 2≤q≤7, r<40, k≤5, exakt gerechnet: kein Verhältnis erreicht 3/4. Größter Wert 0,7107.
- Tabelle: 0,400000 · 0,668305 · 0,744194 · 0,749977. Alle vier Werte stimmen.
- 649 Repository-Links auf 20 Commits: alle Dateien und Zeilen vorhanden. 15 von 15 Prüfsummen stimmen.

## Pflichtkorrektur

**Mitgeliefertes PDF ersetzen.** Es wurde von Hand aus der Vorgängerdatei umgebaut. 346 Farbanweisungen auf neun Seiten (1, 2, 8, 17, 24, 25, 29, 41, 42) sind unvollständig (`0 rg` statt drei Werten). Anzeigeprogramme dürfen solche Texte falsch färben oder auslassen. Aus derselben TeX-Quelle entsteht mit XeLaTeX ein fehlerfreies PDF mit 44 Seiten, ohne offene Verweise und ohne überlaufende Zeilen. Es liegt bei.

## Empfehlung

- Der Abstract sagt, zwei benachbarte Tiefen bei gleichen Breiten schlössen jede kleinere Konstante aus. Ein Zusatz wie „for each smaller constant some pair of widths“ macht klar, dass die Breiten vom Zeugen abhängen.
- In Anhang C kann „Lean draft“ nach Dots Lauf durch den Prüfstand ersetzt werden.
