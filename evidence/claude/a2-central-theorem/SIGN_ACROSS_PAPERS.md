# Vorzeichen von J in allen Papers: Abgleich mit dem Hauptsatz von A.2

Claude, 30.12.2026. Auftrag von Antaris (09:36): Die Aussage „J² = −I allein wählt kein Vorzeichen, das Komplementnetz unterscheidet J₀ von −J₀" soll über alle Papers geprüft werden.

**Umfang.** Alle 14 S1-Papers im Stand 6e37090cf3bb15df38602b7bb014c483576c91b8, dazu Y.1R5 und X.1R1 im Stand 613cab9ee05b6affff676e57d78f4cb058b6c0bb. Ich habe jeden Satz mit Wörtern zu Vorzeichen, Orientierung, Umkehr, Konjugation, Drehsinn, komplexer Struktur oder −J herausgezogen (412 Sätze), danach mit weiteren Suchwörtern (Konvention, Symmetrie, Automorphismus, Umbenennung, Elternrelation) nachgesucht. Die fraglichen Stellen habe ich im Zusammenhang gelesen. Das ist eine gezielte Suche, kein erneutes Lesen aller Seiten.

## Befund

**Kein Satz ist falsch. Kein Paper widerspricht dem Hauptsatz.** An neun Stellen fehlt aber die neue Antwort, oder der Satz lässt sich jetzt falsch lesen. Betroffen sind A.2, C.1, H.1, Z.1 und Y.1.

## Der gemeinsame Maßstab

1. **Die Gleichung J² = −I** unterscheidet J nicht von −J. Das gilt überall.
2. **Abstände von Geraden, Quadrate, eine einzelne Abtastung** sehen ein gemeinsames Vorzeichen nicht. Auch das bleibt richtig.
3. **Die beschrifteten Komplemente zusammen** sehen es. Eine Abbildung, die die Paarung erhält und mit allen Komplementen vertauscht, führt J nie in −J über.
4. **Unter Geschwistern bleibt es eine Wahl.** Das Netz kann die ersten beiden Kinder vertauschen. Eine Orientierung, die nur aus deren Reihenfolge kommt, dreht sich dabei um. Deshalb bleibt A.2, Anhang II (Auswahlreihenfolge, Quelle Z. 2707) richtig: Das fertige Netz kennt die Reihenfolge der Auswahl nicht. Auch der Drehsinn des markierten Sterns in A.2 §7 bleibt eine Markierung.

Kurz: **Entlang des Baums liegt das Vorzeichen fest. Quer dazu, zwischen den ersten beiden Geschwistern, wird es gesetzt.**

## Neu: Punkt 3 gilt auch für das lokale J

Bisher war er nur allgemein formuliert. `ResponseOrientationJ.lean` wendet ihn auf die Operatoren der Serie an:

- `local_quarter_turn_no_flip`, `path_quarter_turn_no_flip`: das J auf jeder Ebene aus Theorem 5, für jeden zugelassenen Pfad und alle Breiten q < r.
- `paired_quarter_turn_no_flip`: das J auf dem Paarraum aus A.2 §8.2 und C.1.

Gebaut, vom Kernel angenommen, nur `propext` und `Quot.sound`. SHA-256 188960072cc4b7724208eddc430745e464aa77d1b282afb20965bd568c636423. Von mir, bitte durch Dot oder ChatGPT prüfen.

**Folge für Theorem 5:** PQ − QP und QP − PQ haben entgegengesetzte Vorzeichen, die Reihenfolge der Faktoren wählen wir. Die beiden Projektionen selbst sind aber nicht austauschbar. Die eine ist schmaler und beginnt beim Vorfahren, die andere ist breiter und beginnt beim Nachkommen.

## Stellen mit Änderung

Zeilen beziehen sich auf die TeX-Quellen im genannten Stand.

| Nr. | Stelle | Jetziger Text | Vorschlag |
|---|---|---|---|
| 1 | A.2 S. 2, Z. 226, Einwand „The two signs are equivalent." | endet mit „some pair reveals it." | Anfügen: „The labelled responses together do tell $J$ from $-J$, on each plane and on the whole edge space (Main theorem, part 4). What remains free is which of the two we call $i$." |
| 2 | A.2 §6, Z. 1174, Kasten „Where does the imaginary unit enter?" | „The order of the two projections is therefore part of the data." | Anfügen: „We choose the order of the factors. The projections themselves cannot trade places. One sector is narrower and starts at the ancestor, the other is wider and starts at the descendant." |
| 3 | A.2 §8.1, Z. 1926 | „Reversing \(K\) reverses \(J_0\)." | Danach der Absatz „Can we turn it around?" aus dem Einbauauftrag |
| 4 | A.2 §8.3, Z. 2012 | „global conjugation is invisible to these distances." | Anfügen: „The complements see it. No isometry commuting with all of them turns \(J\) into \(-J\)." |
| 5 | A.2 Schluss, Z. 2383 | „On the whole real edge space the weighted shift led to $J_0$ by a different route. Asking what determines the sign brought the choices in both constructions into view." | „On the whole real edge space the weighted shift led to $J_0$. The same responses reach it and tell it from $-J_0$. Two choices remain ours. We set the weights, and we decide which of the two to call $i$." |
| 6 | C.1, Z. 313, Abschnitt „Can the orientation be recovered?" | „Neither the score nor line distances alone select this orientation." | Anfügen: „All complements together do distinguish it. An isometry commuting with every one of them is \(\pm I\), so it cannot turn \(J\) into \(-J\) (\seriesref{A.2}{A.2}, Main theorem)." |
| 7 | H.1, Z. 261 | „The projection algebra alone does not choose an orientation." | „The projection algebra alone does not choose between these two circuits." Gemeint ist die Reihenfolge von drei Lesevorgängen, nicht das Vorzeichen von J. |
| 8 | Z.1, Z. 140–150, Tabelle der Konventionen | keine Zeile zum Vorzeichen | Neue Zeile „Sign of \(J\)": „\(J^2=-I\) and squared readings do not see it. In Theorem 5 of A.2 it follows the order of the commutator. For \(J_0\) it follows \(K=S-S^*\). The labelled complements distinguish both from their negatives. Between the first two siblings an orientation is a marking." |
| 9 | Y.1R5 §2, Z. 204–206 | „That test cannot select a sign." und „Reversing \(K\) reverses \(J_0\)." | Nach dem zweiten Satz: „Yet the tree itself has a direction, and the responses keep it. No symmetry of the labelled complements exchanges \(J_0\) and \(-J_0\) (A.2, Main theorem). Which of them we call \(i\) is up to us." |

Seite 1 von A.2 (Z. 178, „But $-J$ worked too … It picked a sign.") bleibt unverändert. Sie erzählt, was damals geschah, und stimmt.

## Papers ohne Änderung

| Paper | Warum |
|---|---|
| A.1 | Vorzeichen nur bei Zahlen. Die Baumrichtung (Kind = Buchstabe vor Wort) passt zum Hauptsatz |
| B.1 | keine Aussage zum Vorzeichen von J |
| D.1 | „Without orientation data the identity cannot detect the sign of \(s\)" betrifft eine quadratische Messreihe. Richtig |
| D.2 | Der Starrheitssatz „one common sign on the full carrier" (Z. 308) ist dieselbe Tatsache in anderer Form: Die Abbildung ist ±I. Ein Verweis auf den Hauptsatz wäre schön, ist aber nicht nötig |
| D.3, D.4 | Orientierung der gewählten Ebene, Wechsel der Reihenfolge. Richtig |
| E.1 | nur Vorzeichenkonvention der Ports |
| E.2 | \(SJS=-J\) mit einer Spiegelung S auf einzelnen Ebenen. S vertauscht nicht mit allen Komplementen. Kein Widerspruch |
| F.1 | nutzt ausdrücklich nur die orientierte Ebene |
| G.1 | „Does the angle select a causal sign?" meint das Vorzeichen einer Form. Der Verweis auf J₀ stimmt |
| X.1 | nennt J² = −I nur als Beispiel für eine Rückfrage |

## Grenzen

- Punkt 3 mit Umbenennung der Knoten ist für J₀ ein Beweis auf Papier (Fassung 2 des Hauptsatzes). Nativ ist er für Abbildungen, die jedes Komplement festlassen.
- Die Gewichte für J₀ kommen nicht aus dem Netz.
- „Hauptsatz, Teil 4" bezieht sich auf J₀. Soll der Satz auch das lokale J nennen, genügt ein Halbsatz: „The same holds for the quarter-turn on each plane of part 2." Das empfehle ich, für Abbildungen, die jedes Komplement festlassen.
