# Ein Ω-Anfangszustand, wechselnde Ausschnitte und starke Grenzwerte

Unversiegelte Lean-Studie von ChatGPT zu Paper H, mit Bezug zu D2 und E, Stand `c388dead2132ed398d5bd8d01b2ebd7400654df4` von `antaris82/CNNA-Research`. Der Prüfstand liegt außerhalb des produktiven Modulpakets. Es gibt keine Änderung eines Katalogstatus und keine unabhängige Freigabe.

## Was bereits vorlag

| Primärquelle im Projekt | Tatsächliche Reichweite |
|---|---|
| `PHASE_III/Phase3_0105/Memory.lean`, Zeilen 44–102 | `cnnaMemory_exact_eliminate` trennt den verborgenen Zustand bei festem additivem Schritt und festem Schnitt exakt in Anfangsrest und gespeiste Geschichte. Die Rückkehrbilanz erfasst bereits wechselnde Isometrien bei festem Schnitt. |
| `PHASE_III/Phase3_0117/WordBudget.lean`, Zeile 189 | `p3cont_primitive_memory_bridge` realisiert die Elimination für ein wiederholtes primitives Wort. |
| `knowledge/reports/MEASUREMENT_REVIEW.md`, Abschnitt P56–P58 | Die sichtbare Blockgleichung mit Anfangsstörung und vollständiger Faltung ist bereits analytisch angegeben. |
| `PHASE_III/Phase3_0219/CL217ReadHistory.lean`, Zeilen 16–39 | Für ein festes Reflexionspaar genügen zwei aufeinanderfolgende vollständige Vektorablesungen. |
| `PHASE_III/Phase3_0217/CL215ProjectiveDynamics.lean` und `PHASE_III/Phase3_0218/CL216OutputStability.lean` | Vorhanden sind Kriterien für eine geschlossene regionale Regel sowie Fehlerfortpflanzung bei unterschiedlichen globalen Abbildungen. |

Die hier geprüfte Ergänzung lässt den sichtbaren Ausschnitt bei jedem Schritt wechseln. Sie führt die beiden getrennten Fehlerarten bis zu einem Kriterium für gemeinsame starke Grenzwerte zusammen. Die Quellensuche stützt diese Zuordnung, sie beweist keine Neuheit gegenüber jedem früheren Resultat.

## Exakte Gleichung

Der Träger ist `OmegaHaarNamedEnergyCompletion p` bei festem Pin. Es gelten die nativen Projektoren $P_n$ zur Energieminimierung am Leseanker $a_n$, $Q_n=I-P_n$ und die tatsächlichen Sektorreflexionen $R_n=2P_{b_n}-I$. Zwei beliebige Folgen von Ω-Ankern bestimmen $a_n,b_n$. Die Indizes sind `TreeN`. Die Anfangskonfiguration $X$ liefert $X_0=X$, $X_{n+1}=R_n X_n$ und $v_n=P_n X_n$. Keine unabhängige Anregung des Außenraums geht in die Rechnung ein.

Setze

$$
h_0=Q_0X,\quad h_{n+1}=Q_{n+1}R_n h_n,\qquad
g_0=0,\quad g_{n+1}=Q_{n+1}R_n(v_n+g_n).
$$

Dann gelten exakt

$$
X_n=v_n+g_n+h_n,\qquad
v_{n+1}=P_{n+1}R_n(v_n+g_n)+P_{n+1}R_n h_n.
$$

Der erste Summand der sichtbaren Gleichung hängt nur von den bisherigen Vektorablesungen und den gewählten Ankern ab. Der zweite wird durch den verborgenen Anteil desselben Anfangszustands bestimmt. Die rekursive Fassung von $g_n$ entspricht dem vollständigen Aufsummieren der früheren Einspeisungen mit den jeweils dazwischenliegenden, zeitlich geordneten Operatoren $Q_{j+1}R_j$. Dafür ist keine Rückkehrzeit vorgegeben.

In `MovingMemory.lean`, Namespace `LocalStar.Rootless.MovingMemory`, beweisen `history_split`, `exact_eliminate`, `visible_equation`, `reconstruct` und `unique_read` beide Richtungen. Jede Lösung mit vorgegebenem Anfangsrest stimmt mit der sichtbaren Geschichte des globalen Laufs überein. Das ist eine Elimination auf Funktionsebene. Die Berechnung des Gedächtnisses braucht im Allgemeinen weiterhin Energie-Vektoren.

## Was die anfängliche Auslassung tatsächlich kostet

Schreibe $E(z)=\langle z,z\rangle$. Für die Abweichung $r_n=v_{n+1}-P_{n+1}R_n(v_n+g_n)$ von der Vorhersage aus der **tatsächlich beobachteten** Vergangenheit gilt

$$
\sum_{j<n} E(r_j)+E(h_n)=E(Q_0X).
$$

`prediction_error` und `innovation_balance` geben die exakte Identität. Lässt man dagegen den Anfangsterm in der gesamten Rekursion weg und verwendet so die eigenen Vorhersagen weiter, entsteht nach `unforced_iff` genau die sichtbare Geschichte $\widehat v_n$ zum Anfangszustand $P_0X$. `silent_iff` charakterisiert die Gleichheit beider Geschichten durch das Verschwinden aller $P_{n+1}R_nh_n$. Für jeden Zeitpunkt einzeln gilt $E(v_n-\widehat v_n)\le E(Q_0X)$. Eine Summenschranke für diese rekursiven Abweichungen folgt daraus nicht.

Gegenprobe im separaten rationalen Zweiraummodell aus `check_finite.py.txt` mit $X=(0,1)$, Projektion auf die erste Koordinate und Reflexion um $(3/5,4/5)$. Der Anfangsrest hat Energie eins. Die rekursiven Abweichungsenergien summieren sich schon nach drei Schritten zu $1152/625$. Die Summe bei jeweils wahrer Vorgeschichte beträgt dagegen $244022976/244140625<1$. Das ist eine Gegenprobe zur unzulässigen Übertragung zwischen den Fehlerarten. Sie beansprucht keine Realisierung dieser konkreten Reflexion durch einen nativen Ω-Anker.

`initial_uniform` liefert zu festem $X$ und jeder dyadischen Energiegenauigkeit einen ausreichenden Anfangsanker, unabhängig von allen späteren Leseankern, Reflexionen und der Laufzeit. `exact_window` sichert jedem festen endlichen Zeitfenster sogar einen gemeinsamen Oberanker, oberhalb dessen die einmalig verfeinerte Präparation sämtliche verlangten Ablesungen exakt reproduziert. Das Fenster hat endlich viele Zeitpunkte. Die Projektionsbilder müssen keine endlichdimensionalen Räume sein.

## Gemeinsamer Grenzwert

Pro Verfeinerungsstufe $n$ sei $U_n$ ein beliebiges endliches Wort aus den nativen Reflexionen. Reihenfolge und Länge dürfen mit $n$ wechseln. Es gibt jeweils einen Präparationsanker $d_n$ und einen Schlussanker $e_n$. Definiere

$$
F_n=U_nX,\quad Y_n=U_nP_{d_n}X,\quad W_n=P_{e_n}Y_n.
$$

`split_loss` und `distance_loss` beweisen

$$
E(X)-E(W_n)=E(Q_{d_n}X)+E(Q_{e_n}Y_n),\qquad
E(F_n-W_n)\le 2\bigl(E(X)-E(W_n)\bigr).
$$

Daraus folgt `lossless_reverse`. Wenn $W_n$ stark gegen $L$ konvergiert und $E(L)=E(X)$ ist, dann konvergiert auch $F_n$ stark gegen $L$. Diese Richtung braucht keine Kofinalitätsannahme.

Für die Äquivalenz verlangt `Exhausts` von jeder der beiden Ankerfolgen, dass sie jeden festen Anker schließlich dauerhaft umfasst. Dies ist stärker als gelegentliches Erreichen ausreichend großer Anker. Monotonie und gegenseitige Abstimmung der beiden Folgen sind entbehrlich. Unter diesen Voraussetzungen gilt nach `joint_limit_iff`

$$
F_n\longrightarrow L\text{ stark}
\quad\Longleftrightarrow\quad
W_n\longrightarrow L\text{ stark}\ \land\ E(L)=E(X).
$$

`exact_reduced_limit` setzt unmittelbar die Endwerte der reduzierten Rekursion ohne Anfangsterm für $W_n$ ein. Die Zwischenanker sind beliebig. Der Beweis kontrolliert dabei die Auflösung des **festen Anfangszustands** und im Vorwärtsbeweis den Projektionsfehler des **festen Grenzwerts**. Er setzt keine ungerechtfertigte Gleichmäßigkeit der Auflösung für alle wandernden Zustände voraus.

Die Existenz von $L$ folgt aus diesem Kriterium allein nicht. Schon wechselnde endliche Wörter können unterschiedliche Ausgänge erzeugen. Das Resultat bestimmt weder die Auswahl der globalen Schrittfolge noch eine gemeinsame physikalische Zeit. Eine dynamisch rückwirkende Messung, die je nach Anfangszustand andere Reflexionsfolgen auslöst, ist bei der Fehlerabschätzung mit identischem Wort nicht mitbewiesen.

## Beweisquellen und Reproduktion

| Abhängigkeit | Nutzung |
|---|---|
| `Interfaces/LocalGlobalBridge/Rootless_Global/G563HaarSectorReflection.lean`, ab Zeile 10 | Definition und Energieerhaltung des realen Schritts |
| `Interfaces/LocalGlobalBridge/Rootless_Global/G555HaarCompletionExactOrthogonality.lean`, Zeile 111 | Pythagoras am jeweils nächsten Schnitt |
| `Interfaces/LocalGlobalBridge/Rootless_Global/G707HaarDirectedResponseConvergence.lean`, Zeile 49 | `r185Directed_response_energy` für einen festen Ω-Vektor |
| `PHASE_III/Phase3_0002/Approximation.lean`, Zeile 18 | Exakte orthogonale Fehlerzerlegung |
| `PHASE_III/Phase3_0010/PresentedClosure.lean`, Zeile 66 | Dreiecksabschätzung für quadrierte Energiedistanz |
| `PHASE_III/Phase3_0007/PairedSeries.lean`, Zeile 261 | Energie konvergiert bei starker Konvergenz |
| `Interfaces/LocalGlobalBridge/ConsolidatedR73/HilbertBridges.lean`, Zeile 54 | Äquivalenz zur nativen starken Konvergenz |

Gezielter Build mit Lean 4.35.0 und Warnungen als Fehler, `leanchecker -v MovingMemory`, Axiomabfragen aller 61 expliziten Deklarationen einschließlich 43 Theoremen. Vier Deklarationen sind axiomfrei, eine benötigt nur `Quot.sound`, 56 benötigen `propext` und `Quot.sound`. 897 transitive Projektquellen wurden mit dem Quellbaum des verwendeten Objektcaches byteweise abgeglichen. Der Cache wurde wiederverwendet. Es gab keinen vollständigen Projektneubau. Der Test umfasst zusätzlich 6.144 exakte rationale Dreischrittbahnen und die gesonderte Gegenprobe.

Im Studienordner mit den Programmen von Lean 4.35.0 im Suchpfad ausführen. Erstes Argument ist das saubere Git-Projekt, zweites ein Projektbaum mit passenden Lake-Objekten. Beide können dasselbe Verzeichnis sein.

```bash
bash replay.sh.txt /pfad/zum/projekt /pfad/zum/cacheprojekt
```
