# Paper A · Was man aus dem Kontrast zurückgewinnt

**Entscheidung für den Herausgeber.** Den Hauptsatz, die Reihenfolge der beiden Spiegelungen und die Trennung von A und E beibehalten. In §7.4 lohnt sich eine kurze Umkehrung. Sie macht den experimentellen Informationsgehalt von Satz 8 präziser. Ein zweiter Zusatz in §8.1 grenzt die Übertragbarkeit der komplexen Struktur am Register ein. Alle drei Texte liegen als englische Änderungsvorschläge vor.

## Textstand und bereits enthaltene Ergebnisse

Grundlage ist die englische Einzelfassung vom 29.12.2026, SHA-256 `ad63c08f24d7c1c83abd61b993a06644548b6952d309dd729bafc3dfc447293f`. Der frühere [öffentliche Prüfstand](https://github.com/antaris82/CNNA-Research/tree/a8409e63af74b618658a1effc0418df6ffa9a18f) deckt nur eine frühere Fassung ab. Insbesondere wäre die Aufforderung „Satz 6 mit der Händigkeit verbinden“ für die jetzige Fassung überholt. Die lokale Beilage `PaperA_Handedness.lean` enthält u. a. `signed_path`, `smallest`, `tap_contrast`, `tap_operator` und `return_contrast`. Der Beleg zur linearen Rückkehr und die Auslesung leben auf verschiedenen Trägern.

| Stelle | Textentscheidung | Prüffrage |
|---|---|---|
| §§1–5, Anhang A | Definitionen von Adresse, Wurzelfreiheit, Energie, Projektor und gemeinsamer Kante beibehalten. Auf die geprüften Glossareinträge verweisen, sobald die Redaktion sie freigibt. | Sind bei jeder Reduktion der Vollzustand und die zulässigen Randdaten festgehalten? |
| §6.2, Satz 6 | Die Voraussetzungen $2\le q<r$, $k\ge1$ und die Zulässigkeit des Weges auch beim zweiten Messpunkt wiederholen. | Ist $\lambda$ der quadrierte Kosinus des Hauptwinkels und $c=2\lambda-1$ der Kosinus des Schritts? |
| §6.4, Quellzeile 1106 | „Port rotation H2“ anstelle der mehrdeutigen „counter phase“. H6 unmittelbar daneben als gesonderte Zählregel nennen. | [E, (2.2)](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_E/two_channel_prototype/Manuscript.md#L155-L169) setzt die Matrix ein. Sie legt weder eine Schwelle noch einen Detektor fest. |
| §§6.5–6.6 | Das Beispiel $(2,4)$ und $(3,9)$ sowie die Haar-Identität stehen schon im Text. Den Mehrfachbeweis der Produktabschätzung nach D1 verweisen, falls gekürzt werden muss. | Die gleiche Breite $q$ bestimmt die Tiefenfolge. Der zweite Ansatzpunkt darf sich ändern. |
| §7.3, Satz 7 | Die Quantorenfolge „für jede Nullrichtung, wähle den Schirmtransport, dann für jedes $w$ eine Präparation“ erhalten. | Was wäre zusätzlich für simultane Ausbreitung auf allen Schirmen nötig? Das bestehende Resultat wählt keine globale Transportregel. |
| §7.4, (7.14)–(7.15) | Zwischen Rückgewinnung aus reellen Daten und dem Kasten „Two preparations, one analyser“ die folgende Umkehrung einsetzen. | Bei kollinearen Abgriffen ist der Kontrast null, obwohl die Ebene eine Orientierung trägt. |
| §7.5 und §§8.1–8.3 | Den benachbarten Sternwinkel $\mu_{\rm star}=1/2$ vom Sektorwert $\lambda_1(2,3)=1/8$ trennen. CL-301 als präzisen Grenzfall ergänzen. | Die Kommutatornormierung ist an die jeweilige Projektorfamilie gebunden. |
| §§8.4–8.5, 9–10, Anhänge B–C | CL-242 als Beispiel für den festen Träger, CL-209/213 als Warnung beim Trägerwechsel, CL-324 als Beispiel logischer Kosten höchstens kurz nennen. Längere Beweise in B und H. | Der Takt trägt keine SI-Einheit. Aus dem Grenzoperator folgt keine Auswahl einer physikalischen Zeit. |

## Zur Aufnahme empfohlen · Kontrast ohne Skalarprodukt

Im Modell verwenden beide Präparationen dieselben geeichten Abgriffe und dieselbe Normierung. Setze $d=\det(u,v)\ne0$ und $z_k=(\Delta I(u,v)/d)^2$. Satz 8 gibt $\Delta I=s d$. Satz 6 ergibt

$$
\lambda_k=\frac{(r-q)(1-q^{-2k})}{(q+1)(r-1)},\qquad
0<\lambda_k<\frac{1}{q+1}\le\frac13 .
$$

Folglich ist $1-2\lambda_k>0$. Aus $z_k=4\lambda_k(1-\lambda_k)$ folgt **eindeutig**

$$
\lambda_k=\frac{1-\sqrt{1-z_k}}2,\qquad
|\lambda-\lambda'|\le \frac34\,|z-z'|.
$$

Denn $z-z'=4(1-\lambda-\lambda')(\lambda-\lambda')$ und $1-\lambda-\lambda'>1/3$. Die Abschätzung gilt für zwei zulässige Werte. Sie enthält keine Stabilitätsaussage für die Bestimmung von $q,r$ oder die Division durch einen verrauschten kleinen Flächenfaktor. Die Wahl der Wurzel kommt aus der Geometrie. Ohne diese Einschränkung liefern etwa $1/8$ und $7/8$ dasselbe $z$.

Zwei Kontrastbeträge bei den zulässigen Längen eins und zwei genügen damit unter den Voraussetzungen von §6.5. Ein einzelner Betrag lässt die dortige Kollision bei $1/6$ bestehen. Die zweiten Werte sind $5/24$ und $5/27$. Mit $q$ fest und $r$ wachsend nähern sich die Winkelwerte für $r$ und $r+1$ um den Faktor $1/[r(r-1)]$ bis auf einen festen Vorfaktor an. Die inverse Bestimmung der ganzzahligen Breiten besitzt daher keine gleichmäßige Auflösung aus endlicher Datenpräzision.

**Vorzeichenprobe.** Für $(2,3,1)$ ergeben sich $c=-3/4$, $s=\sqrt7/4$ in der festgelegten Reihenfolge, $I_\pm=1/2\pm\sqrt7/8$ für Koordinatenabgriffe, $z=7/16$ und $4\det(a,b)=-\varepsilon\Delta I$ in der Ableserichtung von (7.15). Beim Vertauschen der Abgriffe kehrt sich das Kontrastvorzeichen um. Die quadrierte Lesung und der Rückkehrdefekt bleiben gleich. Auf der Weggeraden ist $PR(I-P)RPe=-z e$ für die normierten Koordinatenabgriffe. Auf $V$ gilt $-4C^2=z I_V$. Keine dieser Formeln setzt die beiden Räume gleich.

**Optionale Verbindung zu D1.** Für festes $q,r$ und $z_\infty=4\lambda_\infty(1-\lambda_\infty)$ gilt

$$
z_\infty-z_k=4\lambda_\infty q^{-2k}(1-\lambda_\infty-\lambda_k).
$$

Das folgt durch dieselbe Faktorisierung. Für $(2,3,1)$ ist die Differenz $17/144$. Der Kontrastfehler ist damit an den lokalen Haar-Rest gebunden. Die Umkehrung, die Lipschitzabschätzung und diese Restformel sind hier analytisch hergeleitet. Sie haben in diesem Bericht keinen eigenen neuen Lean-Satz.

## Die Reichweite von J

[CL-301, `no_complex_round_and_cut`](../../../PHASE_III/Phase3_0267/NoComplex.lean#L91-L128) betrifft die volle reelle Energievervollständigung, den binären Standort und die geschützte Runde zusammen mit der erneuten Minimierung für den festgelegten Registerschnitt. Ein mit beiden verträgliches reell-lineares $J$ mit $J^2=-I$ müsste einen reellen dreidimensionalen Transferraum erhalten. Auf diesem Raum ergibt das eine unmögliche komplexe Struktur. Weglassen einer der beiden Kommutationsbedingungen ändert die Frage. Der Beweis widerlegt weder die Struktur der markierten Ebene noch eine komplexe Struktur für eine andere Entwicklung.

**Prüfstatus.** Von 411 Quellenzeilen im Git-Register der englischen Beilage ließen sich alle 411 an ihren jeweiligen Git-Objekten mit SHA-256 prüfen. Die 344 nativen Verweise betreffen 197 unterschiedliche Dateien. Alle sind auf `d78726ea` bytegleich. Das Formelregister hat 146 Zeilen für 54 Gleichungen. Dieses Ergebnis belegt die Quellidentität. Eine inhaltliche Einzelprüfung aller Aussagen in diesen 197 Modulen wäre umfangreicher. Bei Übernahme der neuen Absätze die Seiten des Formelregisters und der Sprachzuordnung neu erzeugen. Das ursprüngliche Register gehört zum 40-seitigen Stand.
