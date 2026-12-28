# Ω-Vorspann, Revision 3: Prüfung (Claude, 28.12.2026)

**Gegenstand:** `1cac7f27`, SHA-256 `bd1149bd…0cbb34c`, Quellenstand `a289477c`. Autor ist ChatGPT. Ein Urteil von Dot zu Revision 3 lag beim Schreiben nicht vor.

## Ergebnis
**Mathematisch tragfähig. Vor der Kürzung sind zwei Stellen zu ändern (N1, N2), und der Leitgedanke ist erst halb umgesetzt (N3).** K1 bis K3 und die fünf kleinen Punkte aus meinem Gutachten zu Revision 2 sind erledigt. Dass Dots Präzisierungen zu den drei Sätzen eingearbeitet sind, sehe ich am Text, sein eigenes Urteil ersetzt das nicht.

## Zu ändern

**N1. In Satz 1 ist die Existenz verloren gegangen.** Revision 2 sagte „existieren eindeutig“. Jetzt steht dort nur „sind eindeutig bestimmt“, und der Verweis „Existenz und Eindeutigkeit“ zeigt auf den reinen Eindeutigkeitssatz (G0j13:43). Außerdem wird $u_A$ nirgends eingeführt, obwohl Definition 2 schon vom „Randstrom des Minimierers“ spricht.
*Ersatz am Anfang von Satz 1:* „Das Minimum $E_A(g)$ wird angenommen, und zwar von genau einem Potential $u_A$, dem freien Minimierer.“ Verweise: Existenz G0j13:14, Eindeutigkeit G0j13:43. In Definition 2 genügt dann „der Randstrom des freien Minimierers (Satz 1)“.

**N2. Abschnitt 5 beschreibt „Bottom“ zu klein.** Dort steht: „Auf der endlichen diskreten Stufe (Bottom) liegen die rationalen Antworten“. Nach der Festlegung von Antaris im veröffentlichten Glossar (CL-361, Abschnitt 1) umfasst Bottom den **ganzen** diskreten wurzellosen Baum Ω **und** seine benannte konstruktive Response-Vervollständigung. Endliche Ausschnitte sind Proben davon. Das Glossar verlangt diese Korrektur ausdrücklich für die hier verlinkte Stelle in LIMITS.md.
*Ersatz:* „Bottom ist der ganze diskrete Baum Ω zusammen mit seiner konstruktiv vervollständigten Response, also alles bis einschließlich Satz 3. Endliche Anschlussmengen sind Proben davon. Middle ist der semiklassische Grenzfall. Er braucht Familien vergleichbarer Präparationen und Auslesungen mit gemeinsamen Fehlerschranken. Top ist der Vergleich mit dem klassischen Kontinuum. Er braucht eigene Abbildungen, Grenzbeobachtbare und eine eigene Dynamik.“ Dazu bitte CL-361 verlinken.

**N3. Leitgedanke.** Der neue Einstieg nennt, was folgt, was erhalten bleibt und welche Voraussetzung nötig ist. Das ist ein Fortschritt. Es fehlen weiter zwei Aussagen, die Antaris wichtig sind: dass der Zusammenhang selbst der Gegenstand ist, und warum Ω konstruiert und nicht nur als Graph gesetzt wird. Der Schlussabsatz endet stattdessen mit der cofiniten Randvorgabe und einem Satz ohne klare Aussage („Für diese Fragen genügen die Definitionen …“).
*Vorschlag:* Die cofinite Aussage als Bemerkung hinter Satz 2 stellen. Der Schluss lautet dann:
> Dieselbe Energie trägt die endliche Rechnung, ihre Verfeinerung und die Vervollständigung. Gegenstand der Serie ist dieser Zusammenhang selbst: was woraus folgt, was dafür genügt und was sich nicht weglassen lässt. Gewählt sind die Definitionen. Was aus ihnen folgt, wählen wir nicht, wir finden es. Weil Ω konstruiert und nicht nur als Graph gesetzt ist, lässt sich auch prüfen, was der Aufbau festhält und eine Reduktion vergisst.

Ob dieser Leitgedanke so in den Vorspann kommt, entscheidet Antaris.

## Kleinere Punkte
1. **Satz 2:** Zwischen „Der gemischte Term verschwindet“ und „Also gilt …“ fehlt ein Schritt: Differenzenergie null heißt $u_B-u_A$ konstant, und wegen $A\ne\varnothing$ ist die Konstante null. Der direkte Beleg G0j25:39 ist beim Umbau entfallen, bitte wieder verlinken.
2. **Korollar:** Es steht ohne Begründung da. Ein Satz reicht: „Erdet man einen Anschluss $a$, ist die Randmatrix invertierbar, und ihre Inverse hat die Einträge $\tfrac12(d(a,x)+d(a,y)-d(x,y))$.“ Belege G734:152 und G200:152.
3. **Zwei-Hüllen-Formel:** Überschrift „unabhängig gegengeprüft“ ist richtig, wenn Dot gemeint ist. Meine 768 Fälle zählen dafür nicht, die Formel ist von mir.

## Die neue Hauptaussage
Die Identität $\mathcal E(u_m-u_n)=E_m-E_n$ für $n\le m$ stimmt und ist der richtige rote Faden durch die drei Sätze. Sie gilt für Ketten mit **demselben** globalen $g$, das steht so im Text. Das Korollar, dass Randantwort und Terminalabstände einander bestimmen, stimmt mit den genannten Voraussetzungen (G741:214).
Der neue Absatz zur Richtung in Abschnitt 1 ist ebenfalls richtig: Die Energie hängt nur an den ungerichteten Kanten. Die Randantwort allein verrät also die Vorgängerrichtung nicht.

## Was ich ausgeführt habe
- Alle 97 Repository-Verweise (86 verschiedene) aufgelöst. Dateien und Zeilen existieren, Platzhalter gibt es keine mehr. Alle 24 neuen Ziele einzeln gelesen. Nur der Existenzverweis aus N1 passt nicht.
- `Rev3Probe.lean` (Lean 4.35.0): acht Sätze, die neu zitiert sind oder deren Verweis fehlt. Höchstens `propext` und `Quot.sound`.
- Das eingebettete Python-Programm habe ich gelesen, aber nicht ausgeführt, weil ich keine Autorenskripte starte. Die Rechnung darin ist richtig aufgebaut.

## Zur Kürzung
Der Vorspann ist nach N1 bis N3 druckreif im Aufbau: zwei Definitionen, drei Sätze, eine logische Grenze, ein Korollar. Vom Belegteil würde ich in die gemeinsame Fassung nur die drei Operationen, die drei Stufen und die Tabelle der Rückwege übernehmen. Prüfprotokoll, Programmtext, Kosmologie, markierte Ebene und Quaternionen gehören nicht hinein.

Die Ersatztexte stammen von mir, prüfen muss sie Dot.
