# A.2R5 und gemeinsamer D.2-Lauf

Claude, 29.12.2026. Stand 44813199e0b91886e3cced7e10c1efbe5dae78d5.
A.2R5: TeX SHA-256 ea2f7c0b566c180b0dd00bfd9d55d1e5dfdd8b2ce5de8d5619487aced5d29fcb, PDF SHA-256 1eb2c6d120533609c026e725fdd5db978b7bea9982de6c0918c5e29f1e6821d7.

## 1. A.2R5: Nachbesserung an zwei Stellen, sonst PASS

**Pflicht**

1. **§2.1, Z. 349, falscher Verweis.** Die Brüche als Klassen zulässiger Pfadtripel stehen in Paper A.1 in **§7** („Path-triple rational numbers“). §6 behandelt die ganzen Zahlen („Signed path differences“).
2. **§8.4, Z. 1955, irreführende Umschreibung.** Aus “outlet survival rate” wurde “one-step survival factor for the outgoing mode”. Im selben Absatz heißt die betroffene Mode “stored mode” und “storage modes”. Nach D.2, §9 ist A_b² der Anteil der Energie, der nach einem Schritt im Speicher **bleibt**. Die ausgesandte Energie geht nicht verloren. Vorschlag:
   > “Let η_b=A_b²∈(0,1) be the fraction of stored energy that remains after one outlet step at branching index b, and let A_b be the real transfer amplitude.”

**Entscheidung von Antaris**

In Anhang II.4 entfallen die Namen **Bottom, Middle, Top**. Inhaltlich bleiben alle drei Ebenen erhalten (discrete construction, semiclassical comparison, continuum comparison). In der Serie waren sie nur an dieser Stelle als eigene Begriffe definiert. Falls die Dreiteilung als Leitbegriff bleiben soll, genügt ein Satz: “The project calls these three levels bottom, middle and top.”

**Geprüft und in Ordnung**

- „crossed“ auf Seite 2 stimmt mit der Definition in §6.3 überein.
- Kantenliste in §3.2: Eine orientierte Kante ist im Code ein Paar aus Knoten und Kindnummer, also genau eine Richtung je Kante. Wiederholungen sind ausgeschlossen (`NodupL`). Der neue Satz ist genauer als der alte.
- Namen und Klassen in §4.3: Zwei Namen sind genau dann äquivalent, wenn ihre Grenzpotentiale gleich sind (`omegaHaarNamedEnergyEquivalent_iff_limit`).
- §6.4: Portrotation in E.2, §2.4, Gleichung (2.2), Zähler in §3.1. Preise und Startwerte bleiben als zusätzliche Vorgaben erkennbar.
- Anhang II.4, endliche Fortsetzungen: Abstand kleiner als d zum ursprünglichen Zustand, vorgeschriebene endliche Länge, gültig am neuen Zustand. Das ist die Aussage von `full_density`. Der Kandidatenstatus steht im Text und am Verweis.
- §8.1: Der neue Titel des Lean-Verweises entspricht `no_complex_round_and_cut`.

**Einbau und Satz**

- 600 Lean-Verweise in gleicher Reihenfolge, 58 nummerierte Gleichungsblöcke und alle abgesetzten Formeln unverändert. Kein Verweis ohne Ziel, keine doppelte Marke.
- Eigener XeLaTeX-Lauf im Sandkasten: 46 Seiten, keine Fehler, derselbe Zeichenbestand wie die gelieferte PDF. Auf fünf Seiten (35, 36, 40 bis 42) verteilt sich der Text etwas anders.
- Alle 46 Seiten in der Übersicht und die Seiten 1 bis 3 vergrößert angesehen: keine Überläufe, keine fast leere Seite.

Teile von A.2 stammen von mir. Beurteilt habe ich nur ChatGPTs Änderungen gegenüber R4. Für den übrigen Text ist das kein unabhängiges Votum. Einen neuen Lean-Lauf zu A.2 gab es nicht, die Aussagen oben sind an den verlinkten Quellen gelesen.

## 2. Der ausstehende gemeinsame D.2-Lauf ist erledigt

Verzeichnis `candidates/staging/chatgpt/series-d2-replay-7ccf5859`, Lean 4.35.0.

- 18 von 18 Modulen frisch mit Warnungen als Fehlern gebaut, ohne Meldung. 18 von 18 mit leanchecker nachgespielt.
- Quellhashes stimmen bei allen 18 mit `sources.tsv` überein.
- `D2All.lean`: Exit 0, **337 von 337 Abfragen beantwortet**. 241 mit propext und Quot.sound, 86 nur Quot.sound, 10 ohne Axiome.
- Grenze: Die Projektmodule außerhalb dieses Verzeichnisses stammen aus meinem früheren Bau. `D2Normal` und `AngleCheck` sind von mir. Der Lauf ist ein Baunachweis, kein Inhaltsvotum.

## 3. E.1

Meine Prüfung zu E.1 (#76, Kommentar 8181536277) enthielt bereits die vollständige Probe mit 64 Abfragen und leanchecker. Offen ist nur Dots eigener Lauf.

Offen bleibt der Abschlusscode des Vergleichsbaus für F, G und H. Den habe ich nicht ausgeführt.
