# Wirksame Leitwerte an zwei benachbarten Zentren

## Statement and scope

Prüfstand für [#110](https://github.com/antaris82/CNNA-Research/issues/110) vom 29. Dezember 2026. Als Basis dient `5d140c838db11989cf1b8b238225c976fe35ec9b`, Lean 4.35.0. Der Katalogantrag `1f91a2127cb34fcc04724cb8ab4554310972d50e` trennt zwei Aufgaben. Die Nummern beziehen sich auf diesen Antrag. Die Registrierung, ein Votum und die spätere Integration sind getrennte Schritte.

**CL-392 ist die Frage auf dem primitiven Ω-Baum.** Seine Kanten haben alle Leitwert eins. Sei $v$ ein Kind von $u$ und zugleich Elternknoten der rechten Anschlüsse. Die markierte Region hat $n$ weitere Anschlüsse bei $u$ und $m$ Anschlüsse bei $v$. Die eine Kante $uv$ geht einmal in die Energie ein. Für einen konkreten Baum müssen die Markierungen auf jeder Seite verschieden sein und der Verbindungsindex muss aus der linken Liste ausgeschlossen sein. Die allgemeine Listenalgebra zählt Einträge mit Vielfachheiten. Das Ω-Beispiel beweist die Verschiedenheit ausdrücklich.

**CL-393 ist ein bedingter Vergleichssatz.** Er betrachtet einen Schnitt, über den ein einzelner skalarer Strom fließt. Eine solche Darstellung ist für einen beliebigen reduzierten Graphen gesondert nachzuweisen. Die frühere englische Notiz in diesem Ordner variiert Kantenwerte als Vergleich. Der primitive Baum wird dadurch weder definiert noch verändert. Ihre Skalen- und Auslassaussagen sind keine Lean-Ergebnisse dieses Pakets.

## Reuse and dependencies

Die vier Module des Hauptbeweises beginnen bei `Phase3_0226.CL224JoinedSchur` und `Rootless_Global.G102AdjacentStarOverlap`. In `LocalStar.Rootless.JoinedSchur` identifiziert `primitive` die Summe der beiden markierten Sternenergien mit der Energie zweier Zentren. `solved` und `minimal` liefern die ausgeglichene Lösung und ihre Minimalität. `fixed` bindet die beiden Zentrumspotentiale an `update`. `gain_bounds` gibt die strikten Schranken des Rücklauffaktors. G102 liefert insbesondere `omegaChildStar_parentEdge` und die Kontrolle einer doppelten Kantenzählung. Der einzige weitere direkte Projektimport ist `LocalStar.PolyIdentity` für eine Polynomidentität.

Die vorhandene Clique nach einer Elimination ist in `LocalStar.TwoStarSchur` untersucht. CL-224 behandelt die gekoppelte Lösung und CL-238 die Konflikte lokaler Aktualisierungen. CL-221 betrachtet andere Winkel. Hier werden die gemessenen Spalten der Randform vor und nach der Rückwirkung am selben Paar sowie ihr Verhalten unter wiederholter Aktualisierung abgeleitet. Die Suche begründet keinen Neuheitsanspruch.

Der Vergleich verwendet `TreeAnalysis.Instances` und `LocalStar.PolyIdentity` mit dem konstruktiven Skalar `TreeR QStar`. P169 und `R252RankData` dienen der Abgrenzung zum bisherigen Sektorresultat. Die neuen Hypothesen enthalten weder Rangdaten noch einen Spektralparameter. Die Datei `declarations.tsv` ordnet die vollständigen Deklarationsnamen den Modulen zu.

## Derivation and countercheck

ChatGPT hat die neuen Beweise, den Vergleichsentwurf und die Kontrollen verfasst. Antaris hat den entscheidenden Unterschied zwischen primitiven Kanten und konkurrierender Response präzisiert. Die ältere Vergleichsnotiz steht im selben Ordner bei `90dc325810614d4539d514728204f4ff3517820c`. Es wurde kein unveröffentlichter Beweis eines anderen Autors übernommen.

### Die Antwort an denselben Randanschlüssen

Die Summen der äußeren Randwerte heißen $S_L,S_R$. Für die beiden Zentrumspotentiale $x,y$ folgt aus der lokalen Bilanz

$$
(n+1)x=y+S_L,\qquad (m+1)y=x+S_R.
$$

Mit $D=nm+n+m$ liefert die gemeinsame Minimierung

$$
x=\frac{(m+1)S_L+S_R}{D},\qquad y=\frac{S_L+(n+1)S_R}{D}.
$$

Der nach innen gerichtete Randstrom eines rechten Anschlusses ist sein Potential minus $y$. Bei einer Einheitsanregung rechts und sonst geerdetem Rand ist der Leitwert zwischen zwei verschiedenen rechten Anschlüssen der negative Nebendiagonaleintrag der Randmatrix. Bei festgehaltenem $x=0$ ist er $w_0=1/(m+1)$, nach Freigabe und gemeinsamer Lösung $w_*=(n+1)/D$. Zwischen den Seiten beträgt er $1/D$. Die unterschiedlichen Werte vergleichen zwei verschiedene Randbedingungen. Bei unveränderter Randmenge und vollständiger passiver Elimination bleibt die gemeinsame Lösung fest.

Für zwei rechte Geschwister mit allen übrigen Anschlüssen auf null hat die Randform die Matrix

$$
B(w)=\begin{pmatrix}1-w&-w\\-w&1-w\end{pmatrix}.
$$

Für $m\ge2$ ist $0<w_0<w_*<1/2$. Für die beiden Koordinatenvektoren ist der normierte Eintrag $\cos\theta=-w/(1-w)$. Die Positivität folgt auch direkt aus

$$
B(w)[(a,b),(a,b)]=(1-2w)(a^2+b^2)+w(a-b)^2.
$$

Der Gegenversuch mit $(a,-a)$ liefert denselben Strom bei beiden Randbedingungen. An diesem Kontrast lässt sich die Veränderung des Koeffizienten nicht beobachten. Der Winkel der Randform ist weder der Winkel zwischen zwei geometrischen Baumkanten noch automatisch der Hauptwinkel zweier Sektorprojektoren.

### Die Konkurrenz der Aktualisierungen

Ausgehend von $x=0$ wird zuerst $v$, dann im Wechsel $u$ und $v$ bedingt minimiert. Nach jeder vollständigen Rückkehr zum rechten Zentrum gilt für $S_L=0,S_R=1$

$$
w_{k+1}=w_0+\gamma w_k,\qquad w_*-w_{k+1}=\gamma(w_*-w_k),
\qquad \gamma=\frac{1}{(n+1)(m+1)}.
$$

Für jeden endlichen Rücklauf gilt $0<w_k<w_{k+1}<w_*$. Der Kosinus fällt dabei streng. Der Zwischenwert ist ein Übertragungskoeffizient des angegebenen Aktualisierungsverfahrens. Während des Verfahrens kann die jeweils andere Bilanz noch verletzt sein. Die Startreihenfolge ist eine Wahl. Der Schur-Graph enthält Dreiecke, das Update hat eine Rückkopplung, und die gemessene Folge ist streng monoton. Diese drei Aussagen erlauben keine Folgerung auf eine periodische zeitliche Bahn oder eine physikalische Uhr.

| Bei $n=m=2$ | Elimination von $v$ bei $x=0$ | Beide Zentren ausgeglichen |
| --- | ---: | ---: |
| Gewicht des Geschwisterpaars | $1/3$ | $3/8$ |
| Diagonale der Randform | $2/3$ | $5/8$ |
| Kosinus der Randform | $-1/2$ | $-3/5$ |

Für jeden Basisknoten von Ω auf der Achse null verwendet `OmegaExample.lean` links die Kinder 0 und 1, den gemeinsamen Index 2 und rechts die Kinder 0 und 1 des Kindes 2. Die Eingaben sind tatsächlich definierte Funktionen auf Ω. Im reduzierten Dreieck tragen zwei Querverbindungen je $1/8$ und die Geschwisterverbindung $3/8$. Eine fehlende dritte primitive Kante wird an keiner Stelle hinzugefügt.

### Der Vergleich mit einer einzigen Stromschnittstelle

Seien Außenraum, enger Innenraum und weiter Innenraum linear abgeschlossen. Der enge Innenraum liegt im weiten, außen und innen sind orthogonal. Es gibt Einheitsströme und einen weiteren, zum engen Raum orthogonalen Einheitsstrom. Das symmetrische, nichtnegative Energieprodukt trennt die Vektoren. Die beiden Projektoren landen in den passenden Teilräumen und reproduzieren die Testpaarungen dort. Der Begriff `Closed` bezeichnet nur algebraische Abgeschlossenheit unter den angegebenen Operationen.

Aus dem Rest unter $I-Q$ und seiner Projektion mit $P$ werden die drei Minimalströme $g,f,z$ gewonnen. Ihre Energien seien $A,R_q,R_r$. Für $p=g+f$, $h=f-z$ gilt $Qp=h$ und $Ph=\lambda p$. Der zusätzliche Einheitsstrom liefert $R_q-R_r>0$. Der Kernbeweis geht über alle Testvektoren und ergibt

$$
\lambda(A+R_q)=R_q-R_r,\qquad 0<\lambda<1,
\qquad
[P,Q]x=\frac{\langle h,x\rangle p-\langle p,x\rangle h}{A+R_q}.
$$

Die Beweise zeigen beide Richtungen der Bildgleichheit und Eindeutigkeit der beiden Koordinaten. Jeder Eigenvektor positiver Energie in $\operatorname{im}P$ mit Zwischenwert auf $(0,1)$ liegt auf der Geraden von $p$. Die Vergleichsrechnung mit $R_q=2R_r$ und $A=6R_r$ beziehungsweise $5R_r$ ergibt $8\lambda=1$ beziehungsweise $7\lambda=1$ unter genau diesen Kostenvorgaben. Sie gehört ausschließlich zum Vergleich.

## Primary sources

- Die projektspezifischen Primärquellen sind der native Quellstand der genannten Module und die zugehörigen Definitionen am angegebenen Basiscommit. Geprüft wurden insbesondere die Kantenzählung, die Vorzeichen der Randströme, die bedingte Minimierung und der Unterschied zwischen Randform und Sektorprojektion.
- Florian Dörfler und Francesco Bullo, [Kron Reduction of Graphs with Applications to Electrical Networks](https://arxiv.org/pdf/1102.2950), Manuskript 2011, Definition 3.2, Lemma 3.3 und Satz 3.4, besonders Teil 3 auf S. 15. Die Clique entsteht beim Eliminieren einer zusammenhängenden inneren Komponente eines endlichen gewichteten Graphen. Diese Aussage über den Graphen liefert keine Zeitentwicklung.
- Russell Lyons mit Yuval Peres, [Probability on Trees and Networks](https://www.stat.berkeley.edu/~aldous/206-SNET/Papers/lyons_peres.pdf), Fassung von 2013, Proposition 2.12 und Beweis. Dort wird ein minimaler Einheitsstrom in einem transienten Netzwerk über endliche Ausschöpfungen gewonnen. Der abstrakte Lean-Vergleich setzt die Projektoren voraus und konstruiert daraus Minimierer. Eine konstruktive Existenz dieser Projektoren auf einem beliebigen unendlichen Träger folgt daraus nicht.

## Implementation and build evidence

Die neue Hauptaussage steht in `LocalStar.Rootless.ResponseConductance`, der unabhängige Vergleich in `CNNA.WeightedSectors`. Die folgenden Endpunkte sind für den Review besonders relevant.

| Modul | Prüfpunkte |
| --- | --- |
| EffectiveStar | solve_right, pair_column, joint_return, strict_change |
| ResponseReturn | joint_small, angle_change, response_gap, alternating_change |
| BoundaryPair | solve_left, pair_action, contrast, normalized, propagated, moving_pair, form_positive, cycle_form |
| OmegaExample | distinct, one_edge, measured, exact_example, triangle_example, different_order, repeated |
| CurrentCut | Energy.cauchy, Cut.unitOfBalanced, Cut.minimum |
| CurrentMinima | Cut.unitCurrents |
| CurrentAngle | Cut.Frame.strictDrop, Cut.Frame.angle |
| CurrentRank | Cut.Frame.rankTwo, Cut.oneCurrent |
| CurrentLine | Cut.Frame.onlyLine, Comparison.unitCase, Comparison.changedCase |

Für die Reproduktion aus dem Projektstamm am Basisstand zeigt DRAFT auf diesen unveränderten Ordner. Das Ausgabeverzeichnis muss außerhalb des Prüfstands liegen.

```bash
lake build +TreeAnalysis.Instances:olean +LocalStar.PolyIdentity:olean
lake build +Phase3_0226.CL224JoinedSchur:olean +Rootless_Global.G102AdjacentStarOverlap:olean
lake env python3 -B "$DRAFT/check_native.py" "$OUT"
```

Die beiden gezielten Lake-Builds und der abschließende isolierte Prüflauf endeten mit Status 0. Der Lauf erzeugt temporär neue .olean-Dateien und ein Prüfskript für die Axiome. Jedes der neun Module wurde mit Warnungen als Fehler kompiliert und mit `leanchecker -v` einzeln nachgespielt. 157 Deklarationen einschließlich 115 Theoremen wurden geprüft. Nur `propext` und `Quot.sound` treten auf. Die Logs und das Deklarationsverzeichnis liegen hier bei. Im Entwicklungsverlauf wurden fehlerhafte Umformungsschritte und veraltete Lemmanamen berichtigt. Der finale Lauf prüft die hier abgelegten Bytes.

`check_response.py` setzt ausschließlich Einheitskanten in die ursprüngliche Laplace-Matrix ein. Die exakte rationale Elimination prüft beide Reihenfolgen an 81 Sternpaaren, alle 891 Randspalten sowie 1.458 Rückläufe mit Randströmen. Das Skript ist eine Gegenrechnung desselben Autors. Ein unabhängiges Votum bleibt erforderlich. Die frühere Datei `check_weighted.py` gehört ausschließlich zur Vergleichsnotiz.

## Result and remaining obligations

Die beschriebenen endlichen Response-Sätze und der abstrakte Stromschnittsatz sind isoliert nativ geprüft. Offen sind die unabhängige Prüfung und die kanonische Übernahme. Ein Ressourcenabbruch bei einem lokalen Wiederaufbau des Katalogs betraf den Katalogprozess. Die Prüflogs der Lean-Module betreffen nur die isolierten Module. Für den maßgebenden Veröffentlichungsstatus gilt die separate Warteschlange.

Ein Beweis, dass jeder zyklische Reduktionsgraph die eindimensionale Schnittstelle besitzt, liegt nicht vor. Eine autonome Auswahl der Zentren, eine physikalische Zeit und eine allgemeine Winkeländerung für sämtliche Sektorprojektoren wurden nicht beansprucht. Die frühere asymptotische Rechnung bei frei vorgegebenen Kantenwerten bleibt außerhalb der Ω-Aussage.

## Integration and paper placement

Dieser Stand ist ein unversiegelter Autorenentwurf in der separaten Prüfung zu #110. Der beim Erstellen aktive andere ChatGPT-Claim zu Paper G wurde unangetastet gelassen. Nach kanonischer Registrierung kann ein berechtigter Bearbeiter jeden Auftrag in einem eigenen Claim übernehmen, die passenden Module an die Modulpfade des Projekts anpassen und die Prüfung auf den übernommenen Bytes wiederholen. Bei Übernahme der Beweise ist ChatGPT als Beweisautor mitzuführen. Nur ein unabhängiger Nichtautor kann annehmen. Die mathematische Einordnung für A.2 folgt dem Review. Weder der Importsatz von main noch die Manuskripte, S1-Freigabe oder Tag werden durch diesen Prüfstand geändert.
