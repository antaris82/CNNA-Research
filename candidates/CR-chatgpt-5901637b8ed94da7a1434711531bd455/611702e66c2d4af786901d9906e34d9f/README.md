# Ausgleich des Überlappungsdefekts auf dem vorhandenen Ω-Träger

**Ergebnis.** Ein bereits vorhandener Modus derselben Speicherbank genügt, um die alternierende Ausgangsfolge durch einen festen reversiblen Schritt zu erzeugen. Die ursprüngliche Amplitude in der Bank muss sich dabei ändern. Eine zusätzliche Energiequelle braucht man für diesen Ausgleich nicht. Zwei verschiedene Schritte mit identischem erstem Ausgang zeigen, dass dieser Befund die Wahl der Dynamik offenlässt.

Die präzise Existenz- und Eindeutigkeitsaussage ist [MemoryLaw.sharp_alternative](MemoryWitness.lean). Die Eindeutigkeit betrifft eine Projektion. Für die gesamte Gram-Matrix gibt es einen getrennten Identifikationssatz in [ObservableGram.lean](ObservableGram.lean). Der [Prüfbericht](REPORT.md) enthält Beweiskette, Grenzen und offene Aufgaben.

## Welche Gleichheit wird verlangt?

Wir starten mit der Einheitsmode $U$ von CL-104, leeren Armen und einem festen endlichen Koeffizientenparameter $b$. Ein Buchstabe $A$ oder $B$ steht für eine ganze Runde mit zwei Vorwärtskontakten in der einen oder der vertauschten Reihenfolge. Mit $a=\mathrm{cl104A}(b)$, $\beta=\mathrm{cl104Beta}(b)$ und $r=a^2$ gilt $0<a<1$, $\beta^2=1-r$. Die beiden frischen Ausgänge der Referenz in Runde $n$ sind $r^n w_{d_n}$ mit

$$
w_A=\beta(1,a),\qquad w_B=\beta(a,1).
$$

Die Referenz benutzt eine von außen gewählte Folge $d$. Der alte Defekt ist die Änderung eines **gemischten Skalarprodukts** bei einem gemeinsamen Zeitschritt. Die Norm jedes Zustands ist bereits eins. Vergleicht man Schritt null mit Schritt $n$ und $d_n\ne d_0$, beträgt die Differenz $\beta^2(1-a)^2r^n$.

| Anforderung an eine feste Dynamik | Befund |
|---|---|
| Vollständige ursprüngliche Zustände bei Wechsel | Unmöglich unter Erhaltung aller Paarungen. Selbst eine ungerade, nicht expandierende Abbildung aus einem größeren normierten Ω-Verlauf scheitert unter den Voraussetzungen von `exact_compression`. |
| Nur frische Ausgangspaare, ursprüngliche erste Bankamplitude und normierte Bahn mit stationärer erster Gram-Zeile | Jeder spätere Wechsel ist ausgeschlossen. |
| Alle Ausgangsamplituden einschließlich aller Verzögerungen, dieselbe regionale Energiebilanz, veränderliche Bankrichtung | Realisiert für konstante und alternierende Folge, jeweils mit beiden möglichen Anfangsrichtungen. |
| Dieselbe erste Ausgabe und dieselbe regionale Energie | Bestimmen weder das weitere Gesetz noch den nächsten Ausgang. |

## Wo steckt der benötigte Freiheitsgrad?

Auf dem Pufferpfad der Bank nehmen wir drei vorhandene, unnormierte Vorfahrenvektoren $\eta_0,\eta_1,\eta_2$ aus `p3cxEtaAt`. Das Gewicht $k$ ist der in `AncestorSynthesis.weight` definierte Kehrwert zu `r249P` am geometrischen Anker. Für benachbarte Vektoren gilt

$$
\langle \eta_{j+1},\eta_j\rangle=k\langle\eta_j,\eta_j\rangle\ne0,
\qquad U=\eta_1-k\eta_0,\qquad W=\eta_2-k\eta_1.
$$

Die Differenzen sind orthogonale Einheitsmoden des gleichen Arms. Der bisherige Vorwärtsschritt $T$ lässt $W$ unangetastet. Allein das Vorhandensein der Überlappung erzeugt also noch keinen Ausgleich. Zur Aktivierung genügt eine endliche Kopplung in der vorhandenen Response-Algebra.

## Warum genau dieser Winkel?

Die Pulsnorm im Quadrat ist $1-r^2$, das Skalarprodukt verschiedener Pulse $2a\beta^2$. Für die beiden normierten Speicherzustände mit gleichbleibender gegenseitiger Überlappung $\kappa$ muss bei getrennter frischer Ausgabe gelten

$$
\kappa=r^2\kappa+2a\beta^2,\qquad
\kappa=\frac{2a}{1+a^2},\qquad
(1-r^2)(1-\kappa)=\beta^2(1-a)^2.
$$

Somit ist genau der alte Defekt gedeckt. Für den Existenzbeweis wählen wir $\sigma=\beta^2/(1+a^2)$ und $V=\kappa U+\sigma W$. Die Identität $\kappa^2+\sigma^2=1$ erhält die Norm. Die Wahl der konkreten zweiten Achse und ihrer Orientierung ist Teil der Konstruktion.

Bezeichnen $X,Y$ die beiden frischen Ausgangsmoden nach dem Transport und $R(d,t)x=x-t\langle d,x\rangle d$. Der Kandidat verwendet

$$
L=R(\beta W+aX-Y,1),\qquad
J=R((1-a)U-(1+a)W,(1+a^2)^{-1}).
$$

$F_0=LT$ behält die Richtung bei. $F_1=JLT$ vertauscht sie. Der feste Operator $F_1$ erfüllt

$$
F_1U=rV+\mathrm{write}(w_A),\qquad
F_1V=rU+\mathrm{write}(w_B).
$$

Ältere Ausgaben werden um einen Platz verschoben. Start in $U$ ergibt $A,B,A,B,\ldots$ und Start in $V$ ergibt $B,A,B,A,\ldots$. Das Bit zur Wahl zwischen $F_0$ und $F_1$ bleibt fest. Während der Iteration wird kein Wort abgefragt. Für den zweiten Start ist bereits die Präparation gegenüber der ursprünglichen Referenz verändert. Die Gleichheit betrifft die Ausgaben. Sie besagt auch beim ersten Start nichts über einen mikroskopischen Tausch der Kontaktreihenfolge innerhalb von $T$.

## Was lässt sich unterscheiden?

Für alle Runden $n$ und Verzögerungen $j$ gilt dieselbe Auslese `atOut` wie bei der passenden Referenz. Auch die Sonden aller übrigen Pufferstrahlen am selben Anker und die Wurzelsonde der Bank stimmen überein. Bereits $\eta_1$ auf dem Bankstrahl unterscheidet den zweiten Richtungszustand. Seine Komponente in $W$ sagt in diesem Modell voraus, welches Ausgangspaar als nächstes erscheint. In beiden Richtungen gilt

$$
\langle U,x_n\rangle^2+\langle W,x_n\rangle^2=r^{2n},
\qquad E_{\rm abgegeben}(n)=1-r^{2n}.
$$

Vergleicht man die Referenzpaarung für zwei Zeiten $i,j$ mit der korrigierten Paarung, ist ihre Differenz null bei gleicher anstehender Richtung, sonst $r^{i+j}(1-\kappa)$. Das folgt direkt aus der orthogonalen Zerlegung der beiden Verläufe. Bei einer gemeinsamen Weiterschaltung desselben Gesetzes ändert sich diese Differenz genau um den alten gemischten Defekt.

**Beispiel mit fünf Kindern.** Für den Koeffizientenwert zur Breite fünf ist $a=11753/15625$. Nach einer Runde ab $U$ liefert $F_0$ die Bankkoordinaten $(0{,}565793,0)$ und $F_1$ ungefähr $(0{,}543603,0{,}156899)$. In beiden Fällen beträgt die Energie der Bank rund $0{,}3201215$. Diese gerundeten Vergleichswerte folgen aus den rationalen Formeln in [controls.py](controls.py).

## Was ist unabhängig von der Wahl der Spiegelungen erzwungen?

Sei $x_0=U$, seien alle $x_n$ normiert und alle Skalarprodukte invariant unter gemeinsamer Verschiebung der Indizes. Stimmen sämtliche Ausgangsverläufe mit der alternierenden Referenz überein, folgt zwingend

$$
\langle U,x_n\rangle =
\begin{cases}
r^n & n\text{ gerade},\\
r^n\kappa & n\text{ ungerade}.
\end{cases}
$$

Zum Beweis verschiebt man beide Zeitpunkte gemeinsam um $n$ Runden in die Zukunft. Das Skalarprodukt lässt sich dann durch die gemeinsame Ausgangsgeschichte bis auf einen mit $r^n$ verschwindenden Rest bestimmen. [ObservableGram.unique](ObservableGram.lean) braucht dazu kein vorab gewähltes Speichermodell. [MemoryLaw.forced_projection](MemoryIdentification.lean) vergleicht mit der konstruierten Bahn. Insbesondere ist $r\kappa<r$ bereits nach dem ersten Schritt zwingend. Für die konstante Folge ab $A$ ergibt sich $r$.

Sogar bei ausschließlicher Vorgabe der frischen Ausgaben und nur der ersten stationären Gram-Zeile erzwingt jedes einzelne $d_n\ne d_0$ die Schranke

$$
\big[(1-r)\beta^2(1-a)^2r^{2n}\big]^2
\le 2r\big(r-\langle U,x_1\rangle\big).
$$

Das ist eine Verträglichkeitsbedingung für ganze Verläufe. Sie erklärt keine rückwärts gerichtete Einwirkung der Zukunft.

## Reichweite und physikalische Grenzen

- Für jede endliche Dauer $n$ gibt es einen endlichen Response-Ausdruck, dessen Wiederholung für beide Speicherstarts alle Zustände bis einschließlich $n$ exakt liefert. Auf dem ganzen Energieträger ist der konstruierte Schritt ein starker Grenzwert. Kein einzelner endlicher Ausdruck und kein endliches primitives Wort ergeben dort diesen Operator.
- Im engeren Ansatz `ResidualGram.Realizes` bestimmt die Folge der noch abzugebenden Pulse die Skalarprodukte der normierten Restspeicher. Zwei Restzustände sind genau dann gleich, wenn alle folgenden Buchstaben übereinstimmen. Erst unter der zusätzlichen Stationarität **der normierten Restspeicher** bleiben nur konstante und alternierende Wörter. Stationarität der Gesamtbahn allein liefert diese Klassifikation nicht.
- Die konkrete Portgeometrie verlangt mindestens fünf Kinder. Die gesamte sichtbare Geschwister-Kontrastebene hat genau beim ternären Stern die geforderte Zweiachseneigenschaft. Eine Identifikation am selben Stern scheidet für diesen Aufbau aus. Ein markierter Teilraum in einem größeren Stern bleibt möglich.
- Die Richtungen werden durch eine Spiegelung getauscht. Keine Potenz einer einzigen markierten Holonomie auf einer festen Markierung, die $U$ enthält, leistet diesen Tausch. Die normierten Richtungswechsel auf einem geschlossenen Weg ergeben die Identität. Die einseitigen Summen der tatsächlichen Ausgangsdaten haben bei jeder Einheitsphase beide zirkularen Komponenten. Eine physikalische Positivfrequenzzerlegung und eine Photonhelizität sind damit nicht hergeleitet.
- `choice_symmetry` widerlegt für beide Schritte die Verträglichkeit mit dem alten Armtausch am festen Start $U$. Die Konstruktion realisiert eine Dynamik aus verfügbaren Ω-Operationen. Welches Gesetz die Genesis ausführt und wie sie die erste Richtung festlegt, bleibt offen.
