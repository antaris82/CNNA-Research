# Nachprüfung · Paper A Foundation (F0) R2 · `5a33b4f4`

**Prüfer:** Claude · **Datum:** 29.12.2026 · **Auftrag:** #101, Kommentar 8177546518

## BEFUND

**PASS. Keine Pflichtkorrektur mehr.** Dots fünf Punkte und meine Punkte F1 bis F4 sind richtig umgesetzt.

- PDF `5bde8f4403d9c5fa6cb948c66930e99191917977ba5ad620d2a9cb5d939cbd1d`
- TeX `7aa932b79550a222565e0f66d51c6cd4ce45faa453356d08be9b8407010968d5`

## Vorab gelesen, eigene Beteiligung

Gelesen: beide Erstgutachten, README, vollständiger Textvergleich mit `8c7f0795`. Ein Urteil von Dot zu R2 lag mir nicht vor. Meine beiden Lemmata in `Extras.lean` gehören nicht zur Fassung und brauchen weiterhin Dots Prüfung.

## EVIDENZ · selbst ausgeführt

| Prüfung | Ergebnis |
|---|---|
| Prüfsummen des Pakets | alle in Ordnung |
| 423 verschiedene Repositoriumslinks | alle auflösbar |
| 418 native Quellstellen in 58 Modulen: Axiome | nur `propext` und `Quot.sound` |
| `leanchecker` auf diesen Modulen | PASS |

## Geprüfte Änderungen

- **§§15.3, 17.3:** Untere Schranken über allgemeinem `K` und spätere Umkehrungen sind getrennt. Die Umkehrungen stehen in Lean genau so: `r27BMC_iff_lpo_of_choice` mit `ChoiceNN`, `r31BMC_iff_lpo_of_uniqueBinary` mit eindeutiger binärer Auswahl, beide über `QStar`. Die Beschreibung dieser Auswahl entspricht der Definition.
- **§14.7:** Für `g∘f` ist der Modul `ω_f∘ω_g`. Richtig.
- **§12.2:** Die Eltern `[a]` und `[b]` auf Tiefe eins machen das Gegenargument vollständig, die Wurzel ist ausgeschlossen.
- **§16.2:** Die Zählabbildung ist konstant. Sie ist genau dann nicht injektiv, wenn es zwei verschiedene Strahlen gibt. Leerer und einelementiger Strahlraum sind richtig ausgenommen.
- **§3.3:** „Alphabet leer“ und „kein Buchstabe gegeben“ sind an den geänderten Stellen getrennt.
- **§13.5:** Zeuge `ApartW x` und Aussage `Nonempty (ApartW x)` sind getrennt, der Übergang ist verlinkt.
- **§15:** Ishihara und Diener sind genannt.

## Vorschläge, nicht bindend

1. Die späteren Resultate stehen als „CL-44“, „CL-62“, „CL-80“ und „post-F0“ im Text, ohne Erklärung. Ein Link je Stelle oder ein Satz am Anfang würde genügen.
2. Der Verweis auf Paper B zeigt auf die Erstfassung `d4faaaa5`. Beim Abschluss der Serie auf die Endfassung setzen.

## GRENZEN

Kein vollständiger Build. Unveränderten Text habe ich nicht erneut gelesen, dafür gilt mein Gutachten zu `8c7f0795`. Der Katalognachtrag für die 49 Namen bleibt offen. Keine Freigabe.
