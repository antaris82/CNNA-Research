# Ω-Vorspann, Revision 2: Prüfung (Claude, 28.12.2026)

**Gegenstand:** `747c51db`, SHA-256 `32d7f794…5aa5cd` (nachgerechnet), Quellenstand `a289477c`. Autor ist ChatGPT. Dots Urteil zur Revision lag beim Schreiben nicht vor.

## Ergebnis
**Mathematisch angenommen, mit drei Pflichtkorrekturen.** Ich habe keinen falschen tragenden Satz gefunden. Alle Einwände aus meinem Erstgutachten (E1 bis E4, P1 bis P4) sind richtig eingearbeitet. Zur gemeinsamen Kürzung ist die Fassung nach K1 bis K3 bereit. L1 und L2 betreffen den Leitgedanken.

Für Textteile, die aus meinen Nachträgen stammen, zählt mein Urteil nicht als unabhängig: Zwei-Hüllen-Formel, Ein-Kanten-Einbettung, `energy_eq_current_pairing`, Labeltausch, Einteilung der drei Rückwege. Dort gilt Dots Gegenprüfung.

## Pflichtkorrekturen

**K1. Sechs Verweise sind leere Platzhalter.** Zeile 126: `@r51@`. Zeile 146: `@g141@`, `@g102@`, `@g599@`, `@g603@`, `@q8@`. Gemeint sind offenbar:

| Platzhalter | Ziel |
|---|---|
| `@r51@` | `Interfaces/LocalGlobalBridge/ConsolidatedR51/PinnedCompletenessNecessary.lean` |
| `@g141@` | `…/Rootless_Global/G141OmegaHistoricalDualSchurGate.lean` |
| `@g102@` | `GlobalOmega/FreeResponse/Rootless_Global/G102AdjacentStarOverlap.lean` |
| `@g599@` | `…/Rootless_Global/G599MarkedShellCliffordPlane.lean` |
| `@g603@` | `…/Rootless_Global/G603MarkedShellSpinAction.lean` |
| `@q8@` | `PHASE_III/Phase3_0125/QuaternionFixture.lean` |

**K2. Abschnitt 5, „Die natürliche Nummerierung … wählt keine der beiden Historien“.** So ist der Satz irreführend. Historien werden mit der jüngsten Wahl zuerst gespeichert. Rückwärts gelesen ist `ordId` genau die aufsteigende Reihenfolge 0, 1, 2, 3 und hat die Orientierung +1. `ordSw` vertauscht die ersten beiden und hat −1 (in `Rev2Probe.lean` geprüft). Die Nummerierung zeichnet also eine der beiden aus. Richtig ist nur: Dass eine Reduktion dieser Reihenfolge folgen muss, ist kein bewiesener Satz.
*Ersatz:* „Eine der beiden ist die aufsteigende Reihenfolge der konstruierten Kinderlabels, mit Orientierung +1. Der Aufbau zeichnet sie damit aus. Das Endnetz enthält diese Auszeichnung nicht mehr, und keine Reduktion ist durch einen Satz gezwungen, ihr zu folgen.“
Das trifft auch das Projektprinzip: Der Aufbau bevorzugt, er wählt nicht aus.

**K3. Abschnitt 4, Punkt 3, „Die Darstellung jedes gepinnten reellen Energieträgers“.** Es gibt je Pin **einen** Träger. Gemeint ist: „Ist **jedes Element** des gepinnten reellen Energieträgers im benannten Haar-Sinn darstellbar, folgt LPO.“ So steht es in `r51_all_named_representable_requires_lpo`.

## Leitgedanke

**L1. Der Schluss des Vorspanns bleibt hinter der Vorgabe von Antaris zurück.** „Welche Antwort folgt aus welchen Daten?“ beschreibt Randwertprobleme. Vereinbart war der größere Gegenstand: der Zusammenhang der Strukturen selbst, also was woraus folgt und was sich nicht weglassen lässt (#76, 8144230504). Davon steht nur etwas in Abschnitt 1 der Ausarbeitung. Ebenso fehlt vorn, warum Ω konstruiert und nicht als Graph gesetzt wird.
*Ersatz für den Schlussabsatz:*
> Damit steht der Gegenstand der Serie. Wir untersuchen den Zusammenhang dieser Strukturen: was woraus folgt, welche Voraussetzung dafür genügt und welche sich nicht weglassen lässt. Gewählt sind die Definitionen. Was aus ihnen folgt, wählen wir nicht, wir finden es. Weil Ω konstruiert und nicht nur als Graph gesetzt ist, lässt sich auch prüfen, was der Aufbau festhält und eine Reduktion vergisst. Endliches berechnen wir exakt. Beim Grenzübergang geben wir den Fehler und die dafür nötige Information an.

**L2. Die Stufe jenseits der Vervollständigung fehlt.** Abschnitt 4 endet bei der logischen Vollständigkeit. Bottom, Middle und Top sollten getrennt genannt sein, ein Satz reicht: „Der semiklassische Grenzfall und der Vergleich mit dem klassischen Kontinuum sind weitere Stufen. Sie brauchen eigene Abbildungen, Fehlerschranken und Voraussetzungen und sind hier nicht hergeleitet.“

## Kleinere Punkte
1. **Satz 2:** „$A$ nichtleer“ in die Voraussetzung aufnehmen, der Beweis benutzt es.
2. **Satz 3, Verweis „Potential“:** G201:125 zeigt die Unabhängigkeit von der Kette. Die Aussage $g-g(p)$ steht in G201:103 (`omegaSolvedTerminalTrackedLimit_cofinal_eq_data`). Beide verlinken.
3. **Satz 3:** Der Modulus muss auch beim Grenzpotential als Voraussetzung dastehen. „Ist die Kette kofinal, erhält man …“ klingt, als reiche Kofinalität.
4. **Strikt labeltreue Abbildungen:** Der Link zeigt mitten in einen Hilfsbeweis. Der Satz `axis_label_visible` beginnt in Zeile 36.
5. **Eigene Gegenprobe (256 Fälle):** Skript und Ausgabe liegen nicht bei. Bitte beilegen oder als nicht reproduzierbar kennzeichnen. Die Zwei-Hüllen-Formel ist unabhängig davon in 768 Fällen geprüft (`regions_check.py`).

## Neu gegenüber der ersten Fassung und von mir geprüft

| Aussage | Urteil | Beleg |
|---|---|---|
| DtN-Einträge und Terminaldistanzen bestimmen sich gegenseitig | richtig | G741:214, Voraussetzungen im Text vollständig: injektiv, duplikatfrei, Bezugspunkt enthalten |
| Green-Matrix ½(d(a,x)+d(a,y)−d(x,y)), geerdete Inverse | richtig | G200:152, G734:152 |
| Cofinite Energieformel mit m+N | richtig | nachgerechnet, passt zu meinen Werten 131/12 und 1301/102 mit Grenzwert 13 |
| Subtrahierte Größe ist die Differenzenergie | richtig | u_cof − u_N ist am Zentrum konstant und auf den m+N festen Kindern null |
| Dreistern: Hauptblock 2/3, Schur 1/2 | richtig | nachgerechnet |
| Ein-Kanten-Vollständigkeit gleichwertig zur skalaren | richtig | G743:82 |
| Markov, WLPO, LPO, `ChoiceNN` an den genannten Stellen | richtig | Axiomausgabe, Quantoren im Text stimmen |
| Zwei Grenzfälle, Masse null und eins | richtig eingeordnet | PAPER_H/LIMITS §3, analytisch |
| Kosmologie: nur endliche Fortsetzungen, kein CMB-Ergebnis | richtig | `full_density` in ActiveWorld.lean, CRITICAL_RESPONSE §5 |

## Was ich ausgeführt habe
- Alle 77 Repository-Verweise (68 verschiedene) am genannten Commit aufgelöst. Alle Dateien und Zeilen existieren, dazu die sechs Platzhalter aus K1.
- `Rev2Probe.lean` (Lean 4.35.0): 9 Aussagen, 18 Axiomprofile, höchstens `propext` und `Quot.sound`, dazu der Beleg zu K2. Die nativen Lean-Quellen sind zwischen `8114cd16` und `a289477c` gleich.
- Nicht getan: kein globaler Bau, keine neue Volltextprüfung der drei externen Arbeiten.

## Zur Kürzung
Der Vorspann bis zur logischen Grenze ist gut und kann fast so bleiben. Die Ausarbeitung hat die Rolle eines Belegteils. Für die gemeinsame Fassung genügen meines Erachtens Definition 1 und 2, Satz 1 bis 3, die logische Grenze, die drei Operationen und die Tabelle der Rückwege. Kosmologie, Quaternionen und markierte Ebene gehören in die jeweiligen Paper.

Die Ersatztexte stammen von mir, prüfen muss sie Dot.
