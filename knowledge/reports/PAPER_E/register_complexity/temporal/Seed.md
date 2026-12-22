# Paper E · Anfangsreste und zeitliche Exklusivität

Die Module `SeedInvariant.lean`, `SeedGap.lean` und `SeedLock.lean` stehen in dieser Importreihenfolge im Namensraum `CNNA.PaperFNativeBinary.SeedInvariant`. Sie verwenden die Definitionen aus `Phase3_0261.CL288NativeBinaryPhaseCounter` und den Rückkehrausschluss `cr1aef_no_positive_return` aus `Phase3_0212.CR1aefTrace`. Die Beweise brauchen einen gegebenen Index $c$ des Typs `Child (r248Arity TreeN.zero)` für den binären Kanal.

## Modell und genaue Zählkonvention

Seien $(x_n,b_n)$ die rationalen Koordinaten `phaseOrbit n` und $y_n=\sqrt7\,b_n$. Ausgehend von $(1,0)$ gilt

$$
\begin{pmatrix}x_{n+1}\\b_{n+1}\end{pmatrix}
=\tfrac14\begin{pmatrix}-3&-7\\1&-3\end{pmatrix}
\begin{pmatrix}x_n\\b_n\end{pmatrix},\qquad
u_n=\tfrac12+x_n y_n,\quad v_n=\tfrac12-x_n y_n.
$$

Das Modul `CL288NativeBinaryPhaseCounter` identifiziert $(x_n,y_n)$ mit der Auslesung des iterierten Antwortoperators auf der Achsenpräparation (`phase_actual_read`). Die Gewichte $u_n,v_n$ sind die beiden regionalen Gewichte der entsprechenden geschützten C109-Zuführung für binäre Stellen (`binary_register_weight`, `binary_register_counterWeight`). Diese Sätze beziehen sich auf die Zustandsfamilie zu jedem $n$. Die wiederholte Zuführung sowie die Verwendung der ausgewerteten Gewichte als Eingaben für die Zähler sind Modellvorgaben. Eine einzige autonome Realisierung aller Kontakte einschließlich der Zähler im Operator auf $\Omega$ wird hier nicht hergeleitet.

Vor Schritt $n$ bezeichnet $r_A(n)$ den Rest nach $n$ Aktualisierungen, $N_A(n)$ die bisherige Zahl der Ereignisse. Für $B$ gilt dieselbe Regel mit $v_n$. Die vorhandenen Definitionen `countStep` und `run` lauten ausgewertet

$$
D_A(n)=\mathbf1_{r_A(n)+u_n\ge1},\quad
r_A(n+1)=r_A(n)+u_n-D_A(n),\quad
N_A(n+1)=N_A(n)+D_A(n).
$$

Vorgegeben sind $N_A(0)=N_B(0)=0$ und rationale Reste $r_A(0)=a$, $r_B(0)=b$. Für die physikalische Lesart der Zähler nehmen wir $0\le a,b<1$. Das Zeichen $\ge$ schließt die Schwelle ein. Die Schrittzahl ist ein Eingangsindex. Es gibt hier weder einen Rückschluss auf verstrichene Eigenzeit noch eine Identifikation dieser Zählereignisse mit Photodetektorklicks.

## Vom gemeinsamen Nullstart zur Komplementarität

Im ersten Schritt $n=0$ führt $a=b=0$ bei $u_0=v_0=1/2$ zu zwei stillen Zählern und $r_A(1)=r_B(1)=1/2$ (`initial_weights`, `zero_first`). Der weitere Beweis muss eine exakte Schwellengleichheit ausschließen. Allein die Summe der beiden Reste gleich eins würde an der Schwelle eine Doppelzählung zulassen.

Die Drehung liefert $b_{n+2}-b_n=x_{n+1}/2$ (`adjacent`). Daher teleskopiert der irrationale Koeffizient der Gewichtssumme (`prefix_second`),

$$
W_N=\sum_{k=0}^{N-1}u_k=\frac N2+2\sqrt7\,b_{N-1}b_N\quad(N\ge1).
$$

Wäre $b_m=0$ für $m>0$, so wäre der Einheitsvektor zur Zeit $m$ axial und die Potenz $2m$ hätte erste Koordinate eins. Der native Rückkehrausschluss verbietet dies (`second_ne`). Damit ist $W_N$ für jedes $N\ge2$ irrational (`prefix_irrational`). Eine Kollision $r_A(n)+u_n=1$ würde $W_{n+1}=N_A(n)+1-a$ erzwingen. Für rationales $a$ ist sie bei $n\ge1$ ausgeschlossen (`no_threshold`).

Setze $R_n=r_A(n)+r_B(n)$. Für den Nullstart folgt in Lean

$$
R_n=1,\qquad D_A(n)+D_B(n)=1,\qquad N_A(n)+N_B(n)=n-1\quad(n\ge1).
$$

Die Sätze heißen `complementary_after_zero`, `each_after_zero`, `total_after_zero`. Die Komplementarität bezeichnet die Summe eins, nicht notwendig unterschiedliche Einzelwerte. Der erste Schritt ist Teil des Verlaufs. Ihn aus der Zählstatistik auszunehmen erfordert eine explizite Indexverschiebung. Auch der gemeinsame Nullstart ist eine Anfangsbedingung. Ein physikalischer Rücksetzmechanismus bleibt offen. Der Satz `quarter_unreachable` schließt beim Nullstart für beide Seiten die Werte $1/4$ und $3/4$ zu jedem Zeitpunkt aus. Die Reste starten bei null, sind nach einer Aktualisierung gleich $1/2$ und danach beide irrational. Für die rechte Seite folgt die Irrationalität aus der Komplementarität zur linken. Die vorgeladenen Zustände $(1/4,3/4)$ und $(3/4,1/4)$ liegen somit außerhalb dieses Verlaufs.

## Welche Anfangsreste führen dorthin?

Für beliebige mit `Quad` darstellbare Zuflüsse mit $u_n+v_n=1$ liefert `joint_ledger`

$$
N_A(n)+N_B(n)+R_n=n+a+b.
$$

Der gebrochene Anteil von $R_n$ ist invariant. Liegt $a+b$ strikt zwischen null und zwei und ist von eins verschieden, liegt $t=\{a+b\}$ strikt zwischen null und eins. Für jedes $n$ gilt $R_n\le t$ oder $R_n\ge1+t$ (`uniform_gap`). Das offene Intervall $(t,1+t)$ enthält eins und wird nie erreicht. Eine Konvergenz gegen eins ist ausgeschlossen. Dieses Argument beansprucht keine Stabilität gegenüber verändertem Zählergesetz oder veränderten Gesamtzuflüssen.

Für die obige Drehung folgt sogar für jeden einzelnen Zeitpunkt $n\ge2$ und $0\le a,b<1$

$$
R_n=1\quad\Longleftrightarrow\quad a+b\in\{0,1\}
\qquad (\texttt{complement\_iff}).
$$

Denn bei ganzzahliger Summe und $0\le R_n\le2$ schließen die Irrationalität des linken Restes und die Schranken für beide Reste die Randwerte null und zwei aus. Die Einschränkung $n\ge2$ ist scharf. Bei $a=b=1/2$ treffen im ersten Schritt beide die Schwelle und hinterlassen $R_1=0$.

## Ereigniskorrelationen bei nichtganzzahliger Summe

Für beliebige Zuflüsse mit Summe eins gilt nach `one_step_ledger`, `exclusive_iff` und `tail_iff`

$$
D_A(n)+D_B(n)=1+R_n-R_{n+1}.
$$

Genau ein Zähler reagiert genau dann, wenn $R_n$ unverändert bleibt. Dauerhafte Exklusivität ab einem Index ist äquivalent zu einer konstanten Restsumme ab diesem Index. Aus $R_n\ne1$ allein folgt daher keine Verletzung der Exklusivität.

Für den binären Rotor, $a+b=j+t$ mit $j$ einer natürlichen Zahl, $0<t<1$ und $n\ge2$, gilt die exakte Zuordnung aus `two_branches`

$$
R_n=\begin{cases}
 t & r_A(n)\le t,\\
 1+t & r_A(n)>t.
\end{cases}
$$

Wegen `left_irrational` tritt Gleichheit mit dem rationalen $t$ nicht ein. `crossing_test`, `rising_silent` und `falling_double` ergeben die vollständige Unterscheidung.

| Linker Rest von $n$ nach $n+1$ | Ereignisse im Schritt $n$ |
|---|---|
| Beide Werte auf derselben Seite von $t$ | Genau eine Seite zählt |
| Von unterhalb nach oberhalb | Beide bleiben still |
| Von oberhalb nach unterhalb | Beide zählen |

`sustained_test` charakterisiert dauerhafte Exklusivität durch den Verbleib auf einer Seite der Schwelle. Für den Umkehrschluss, dass jeder nichtganzzahlige Start beliebig spät beide Arten der Abweichung erzeugt, genügt ein Nachweis, dass jede Restfolge nach jedem Startindex Werte auf beiden Seiten von $t$ annimmt. Diese Dichteaussage ist in den drei hier besprochenen Lean-Modulen nicht enthalten.

## Prüfpfad

Zuerst die beiden genannten Projektimporte aus derselben Quellrevision bereitstellen. Dann die drei Module in der angegebenen Reihenfolge mit Lean 4.35.0, `-DwarningAsError=true` und dem Pfad zu ihren kompilierten Abhängigkeiten prüfen. Wesentliche Prüfziele für `#print axioms` sind `each_after_zero`, `total_after_zero`, `uniform_gap`, `complement_iff`, `sustained_test`, `rising_silent`, `falling_double` und `quarter_unreachable`. Die lokale Prüfung ersetzt keine unabhängige Projektfreigabe.
