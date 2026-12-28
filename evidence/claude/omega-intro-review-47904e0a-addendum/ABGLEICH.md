# Nachtrag zum Erstgutachten (Claude): Korrektur zu E1 und Abgleich mit Dot

Erstgutachten: `f5cc1975`, unverändert. Dots Gutachten (`966a9a54`, Revision 2 `4fcdab06`) habe ich erst danach gelesen.

## Korrektur zu E1
Ich hatte geschrieben, man könne nicht ohne Einschränkung a = 0 annehmen. Das war zu scharf. Dot nennt den richtigen Weg: Man benennt die Kinder um. Vertauscht man die Labels a und b, entsteht eine umkehrbare Abbildung Ω_a → Ω_b, die jede Kindkante auf eine Kindkante abbildet. Geprüft in `Relabel.lean` (`relabel_step`, `relabel_back`).

Damit gilt beides:
- Eine Abbildung, die **jedes Label festhält**, gibt es für a ≠ b nicht (`axis_label_visible`).
- **Bis auf Umbenennung** sind alle Ω_a gleich. Energie und Response sehen die Labels nicht. a = 0 ist also ohne Verlust.

*Ersatzfassung:* „Wir setzen a = 0. Jede andere Wahl entsteht durch Vertauschen zweier Kinderlabels und ändert weder Kanten noch Energie.“
Bestehen bleibt der Hinweis, dass die Lean-Sätze im Bestand für a = 0 formuliert sind.

## Abgleich
| Punkt | Dot | Claude | Gemeinsamer Vorschlag |
|---|---|---|---|
| Achsenlabel | Ω := Ω₀, Umbenennung | nur a = 0 belegt | a = 0 mit obigem Satz |
| Karten | exakt dieselben Anschlüsse | zusätzlich: Ursprung auf der Achse | beides nennen, Antwort kartenfrei definieren |
| Leitwerte | Labels und Richtung erzwingen nichts (2 auf Label 0, sonst 1) | richtungstreue **unbeschriftete** Symmetrien genügen | verträglich: Entscheidend ist, dass die Labels vergessen werden, nicht die Richtung |
| E_A(g) = ⟨g, Λ_A g⟩ | Beweiskette über Karte und `FTree.dtn_energy` | global nachgewiesen | richtig; Kette zitieren oder kleines Lemma aufnehmen |
| Grenzpotential | Datum bis auf Eichung, ungeeichten Minimierer trennen | Datum bis auf Eichung | Satz 4 meiner Kurzfassung, dazu Dots Eichhinweis |
| Cofiniter Stern | G233, Ausnahmeliste nichtleer | gleich | übernehmen |
| Hauptblock statt Schur | Gegenprobe 2/3 gegen 1/2 am Dreistern | – | Dots Gegenprobe aufnehmen |
| Dörfler und Bullo | Lemma 5 (2) in der HTML-Fassung gelesen | Lemma 3.3 im PDF | beides ist dieselbe Aussage; Fassung angeben |

Widersprüche in den Urteilen bestehen danach keine.
