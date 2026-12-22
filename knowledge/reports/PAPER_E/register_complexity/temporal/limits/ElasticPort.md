# Vom elastischen Kontakt zur Messbilanz

Paper E, unversiegelte Untersuchung. Die Datei `ElasticPort.lean` verwendet `CNNA.PaperETemporal.ElasticPort`. Sie importiert `Elastic` aus `knowledge/reports/PAPER_H/autonomous_collision/src` und `TwoScales` aus der Zeitstudie in Paper E. Es gibt keine Änderung an den Aufgaben oder der Beweislage von Paper H.

## Ergebnis

Ein einziger frei fortgesetzter Ω-Port liefert eine Folge von Schnittgewichten $X_k$. Zwei aufeinanderfolgende Werte bestimmen sowohl den momentanen Registeranteil $w_A(k)$ als auch die gesamte aufsummierte Abweichung vom halben Zufluss. Für den binären Port gilt für alle $k\geq0$

$$
\begin{aligned}
3\sqrt 7\,\bigl(w_A(k)-\tfrac12\bigr)
 &=8X_{k+1}-X_k-\tfrac72,\\
\tfrac{3\sqrt7}{4}\,\biggl(\sum_{j=0}^k w_A(j)-\tfrac{k+1}{2}\biggr)
 &=X_k+X_{k+1}-\tfrac{25}{16}.
\end{aligned}
$$

Die erste Gleichung benutzt die Differenz zweier unterschiedlich gewichteter Ablesungen. Die zweite benutzt ihre Summe. Für sie ist die Anfangsphase festgelegt. Bei einem anderen Startpunkt wäre auch der Anfangsterm neu zu bestimmen. Die Identitäten erfordern keine Grenzbildung und keine unabhängigen neuen Präparationen für die Phasenbahn.

Die zweite Gleichung liefert einen Test der Zählerbilanz. Man kann den Sollzufluss bis einschließlich $k$ aus den beiden letzten Ablesungen neu berechnen. Bei beschränktem Fehler dieser beiden Werte wächst die dadurch verursachte Unsicherheit des Sollzuflusses nicht mit der Laufzeit. Dies betrifft die Rekonstruktion einer vorgegebenen Bilanz. Die Existenz einer physikalischen Auslesevorrichtung samt Rückwirkung folgt daraus nicht.

## 1. Welcher Stoß trägt welche Aussage?

`hit` beschreibt die in `Elastic.lean` konstruierte nichttriviale Streuabbildung auf dem Positivbereich. Die beiden Richtungsvektoren $r,l$ sind reelle Koordinatenpaare. Die Schreibweise als komplexe Zahlen kürzt die vorhandenen Operationen `r173RotationMul` und `r173RotationInv` ab. Für $D(r)=r_1^2+r_2^2>0$ und $D(l)>0$ wird bei jedem Kontakt $q$ aus dem gegenwärtigen Zustand bestimmt durch

$$
\sqrt{D(r)D(l)}\,q=rl,\qquad
H_q(r)=q\overline r,\qquad
(r',l')=(H_q(r),H_q(l)).
$$

`hit_exists` benutzt `Elastic.scatter_exists`. Die beiden Richtungsnormen bleiben erhalten. `Elastic.scatter_stable` und `Elastic.scatter_unique` ergeben beim nächsten identischen Kontakt wieder dasselbe $q$. Weil $D(q)=1$, folgt $H_q^2=1$. Somit ist jeder zweite Zustand exakt der Ausgangszustand (`hit_twice`).

Für die binäre Phasenbahn gilt $w_A(k)\ne w_A(0)=1/2$ für jedes $k>0$. `unbalanced` benutzt hierzu `observable_lag` für die zweite Komponente der verdoppelten Phase. Folglich kann keine zeitunabhängige Funktion des momentanen Paares bei isolierter Wiederholung des Kontakts die Folge $w_A(k)$ liefern (`no_isolated_orbit`). Bereits $k=2$ widerspricht dem Rücklauf. Die Aussage lässt zusätzliche Gedächtnisvariablen, freien Transport zwischen Kontakten und wechselnde Partner offen.

`matched` ist eine Gegenprobe zur Reichweite dieses Ausschlusses. Bei beliebigen Einheitsvektoren $q,r$ bewirkt ein Partner $l=H_q(r)$ genau den Austausch $(r,l)\mapsto(l,r)$. Dies ist eine Existenzkonstruktion für einen einzelnen Kontakt. Der Partner enthält bereits die gewünschte Ausgangsamplitude. Eine Erzeugung passender Partner aus dem Vorlauf oder eine zwingende Auswahl dieses Zweigs durch Annäherung und Nichtdurchdringung ist damit nicht bewiesen.

Der Gittergang aus CL-297 und die zusätzliche spektrale Bilanz aus CL-298 haben andere Zustände und Übergangsgesetze. Der Beweis über `hit` betrifft die Amplitudenabbildung aus dem Umfeld von CL-296. Er benutzt weder eine Gitterrandregel noch eine spektrale Impulserhaltung. Über mehrere getrennte Begegnungen auf einem Produktgitter trifft er keine Aussage.

## 2. Die tatsächlich wiederholte Ω-Dynamik

Betrachtet wird die normierte benachbarte Karte von `ffFoilAdjacentChart`. Die beiden Spiegelungen sind die vorhandenen Operatoren `omegaHaarCompletion_reflection` am tiefen Schnitt und am Basisschnitt. Mit $\rho$ aus `ffFoilAdjacentCoord` wirken sie auf der Karte nach `first_mix` und `second_mix` als

$$
R_{\rm tief}(z)=H_{\overline\rho}(z),\qquad R_{\rm Basis}(z)=H_1(z).
$$

`two_mirrors` liefert $R_{\rm Basis}R_{\rm tief}(z)=\rho z$. Die Gleichungen gelten auf der benannten Karte für alle zugelassenen Zweigbreiten und Kinder. Sie beschreiben zwei verschiedene geometrisch festgelegte Spiegelungen. Der Beweis identifiziert die Wirkung einer einzelnen Spiegelung mit der Formel `Elastic.mix`. Die Konstruktion physischer Kollisionspartner für die zwei Spiegelungen liegt außerhalb dieses Satzes.

Für den binären Apparat sind $c=-3/4$, $s=\sqrt7/4$, $\rho=c+is$. Die Buchstaben $c,s$ stehen hier für die Koordinaten der Portdrehung. Die tatsächliche Entwicklung ab der einmal gewählten Anfangskoordinate $(1,0)$ erfüllt

$$
z_k=x_k+i y_k=\rho^k,\qquad
x_{k+1}=cx_k-sy_k,\qquad
y_{k+1}=sx_k+cy_k,\qquad
x_k^2+y_k^2=1 .
$$

`state` und `untouched` wenden `ff_foil_adjacent_actual_iterate` auf die vervollständigten Ω-Zustände an. `portRead` misst die quadratische Energie nach Reminimierung am konkreten Schnitt `ffBufferRead apparatus.node apparatus.arity apparatus.out` des Ports. Der andere Schnitt ist `ffRecordForeign apparatus TreeN.one`. `port_trace` benutzt `actual_port` sowie die Verträglichkeit von Reminimierung und Energie mit der Umbasierung. Der Wert hängt daher nicht vom Anker ab. Nach `read` ist $X_k=x_k^2$. Auf dem nächsten Takt entwickelt sich der volle Zustand weiter. Der auf den Basisschnitt reduzierte Zustand wird ausschließlich zur Auswertung verwendet.

## 3. Momentane Gewichte und gespeicherte Anteile

Für die kalibrierte Registerpräparation $(x_k+y_k,x_k-y_k)$ sind $w_A(k)=1/2+x_ky_k$ und $w_B(k)=1-w_A(k)$. Aus dem Quadrat von $x_{k+1}$ folgt

$$
X_{k+1}=(c^2-s^2)X_k+s^2-2cs\bigl(w_A(k)-\tfrac12\bigr).
$$

`orbit_weight`, `weight_iff` und `port_decodes` geben die exakte Identität und Eindeutigkeit. `slope_pos` und `solve` zeigen konstruktiv eindeutige Lösbarkeit der linearen Gleichung auch für beliebige Eingabepaare. Dabei muss ein beliebiges gestörtes Paar kein zulässiges Gewicht in $[0,1]$ ergeben. `recovered_registers` verbindet die so bestimmten Werte mit `RegisterTransfer.calibrated_phase_weight` und `input_binding`. Bei positiver präparierter Quellenergie $E_{\rm in}$ gilt für jeden Speicherhorizont

$$
E_A=E_{\rm in}w_A(k),\qquad E_B=E_{\rm in}(1-w_A(k)).
$$

Der Index $k$ wählt die Phase, der Speicherhorizont die spätere Ablesung eines zu dieser Phase präparierten Laufs. Das ist eine Gleichheit von Gewichten. Die Energie des fortlaufenden isolierten Ports bleibt eins. Eine Kopplung, die daraus laufend neue Register mit positiver Energie füllt und zugleich den Port unverändert lässt, wäre bei additiver Energieerhaltung auf eine weitere Energiequelle angewiesen.

## 4. Die beiden jüngsten Schnittwerte bestimmen die gesamte Bilanz

Mit $v_k=\operatorname{Re}(z_kz_{k+1})$ gilt wegen $\operatorname{Re}(z_k\overline{z_{k+1}})=c$

$$
cv_k=(x_kx_{k+1}+y_ky_{k+1})(x_kx_{k+1}-y_ky_{k+1})
    = X_k+X_{k+1}-1 .
$$

`product` bewahrt die Bindung an den konkreten Ω-Port. Für $j\geq1$ lautet `harmonic_drop` aus der Zeitstudie

$$
v_{j-1}-v_j=\sqrt7\,x_jy_j .
$$

Wegen $x_0 y_0=0$ und $v_0=c$ ergibt Summieren die Aussage `summed` für die Größe `shift`

$$
d_k=\sum_{j=0}^k w_A(j)-\frac{k+1}{2},
\qquad \sqrt7\, d_k = c-v_k .
$$

Elimination von $v_k$ liefert `endpoint`. Der Faktor $g=-c\sqrt7=3\sqrt7/4$ ist strikt positiv (`gain_pos`). Damit gilt `endpoint_iff`

$$
g d=X_k+X_{k+1}-(1+c^2)\quad\Longleftrightarrow\quad d=d_k.
$$

`both_ledgers` bestimmt beide kumulierten Zuflüsse. `run_totals` setzt diese in die beiden Zähler mit Startwert null ein. Mit $N_i,r_i$ nach $k+1$ Kontakten gilt

$$
N_A+r_A=\frac{k+1}{2}+d_k,\qquad
N_B+r_B=\frac{k+1}{2}-d_k .
$$

Bei anderen Anfangsresten kommen diese zu den rechten Seiten hinzu. Die Identität für den Zufluss gilt unverändert. Sie enthält daher keinen Mechanismus, unbekannte Anfangsreste des Detektors zu löschen. Das Herleiten eines physikalisch ausgezeichneten Anfangszustands bleibt eine eigene Aufgabe.

## 5. Fehlerkontrolle und Grenzen

Seien zwei benachbarte Ablesungen durch absolute Fehler $e,f$ beschränkt. `discrepancy` und `endpoint_discrepancy` sind exakte Differenzformeln. Die beidseitigen Ordnungsabschätzungen in `stability` und `endpoint_stability` ergeben

$$
3\sqrt7\,|\Delta w_A(k)|\le e+8f,\qquad
\tfrac{3\sqrt7}{4}\,|\Delta d_k|\le e+f .
$$

Die zweite Schranke gilt gleichmäßig in $k$, sofern die beiden gegenwärtigen Ablesungen selbst gleichmäßig genau sind. Sie gilt für die direkte Rekonstruktion. Das fortlaufende Addieren verrauschter Einzelgewichte ist eine andere Operation. Auch ein Fehler im dynamischen Schritt selbst kann die Beobachtungen mit wachsendem $k$ stärker verfälschen.

Ein ganzzahliger Zählerstand ist gegen einen so beschränkten Fehler sicher, wenn der exakte Summenwert weiter als diese Schranke von jeder betroffenen Schwelle entfernt ist. Die Schranke allein liefert keine einheitliche Mindestdistanz über die unendliche Bahn. Eine frühe Teilablesung im Zwei-Schreib-Protokoll benötigt zusätzlich den entsprechenden Anteil des anlaufenden Einzelgewichts. Die getrennten Voraussetzungen zur Schwellenstabilität sind bei `ContactMargin` und `FiniteLimit` zu prüfen.

## 6. Prüfung

Lean 4.35.0 mit `-j1 -DwarningAsError=true` übersetzte `Elastic`, `TwoScales` und `ElasticPort` unter Verwendung der vorhandenen Abhängigkeiten. `leanchecker -v ElasticPort` lief erfolgreich. Alle 30 öffentlichen Theoreme von `ElasticPort` melden ausschließlich `propext` und `Quot.sound`. Zwei private Polynomidentitäten sind Hilfssätze. Die Polynomvergleiche benutzen `decide +kernel`. Dies ist ein Modultest mit bestehenden Importen, kein vollständiger Neubau des Projekts.

Eine separate exakte Bruchrechnung prüfte die ersten 512 Präfixe. Mit $y=Y\sqrt7$ lautet die rein rationale Fortschreibung $(x,Y)\mapsto((-3x-7Y)/4,(x-3Y)/4)$. Aus $X_0=1$, $X_1=9/16$, $X_2=1/64$ folgen beispielsweise $w_A(0)=1/2$, $w_A(1)=1/2-3\sqrt7/16$ und $d_1=-3\sqrt7/16$. Die Stichprobe prüft Vorzeichen, Skalierung und Indizierung. Der allgemeine Beweis liegt in Lean.
