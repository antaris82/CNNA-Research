# Elastischer Kontakt zweier Anregungen

**Paper H mit Anschlüssen an D2, E und F.** Die Datei `Elastic.lean` leitet den nichttrivialen Ausgang einer eindimensionalen elastischen Begegnung aus zwei Bilanzen und zwei individuell erhaltenen Produkten ab. Sie konstruiert denselben Ausgang mit einer Spiegelung zweier reeller Amplitudenpaare. Für ein ruhendes Ziel liefert der Verlust des Gebers genau die Zunahme der Zielenergie. Der normierte Kontrast der Zielports sinkt. Die physikalische Deutung hängt daran, ob diese Ports die gesuchte Uhr und eine frei bewegte, gebundene Anregung realisieren.

## Voraussetzungen und Messgrößen

Die vier reellen Amplituden sind $r=(A,C)$ in der einen und $l=(B,D)$ in der anderen Transportrichtung. Das erste System besetzt $(A,B)$, das zweite $(C,D)$. Wir verwenden die Gewichte

$$
X=(a,b)=(A^2,B^2),\qquad Y=(c,d)=(C^2,D^2),
\qquad (U,V)=(a+c,b+d).
$$

Die Gesamtgewichte $U,V$ seien strikt positiv. Für den ersten Port lesen wir

$$
E=a+b,\qquad p=a-b,\qquad m=2AB,\qquad
v=p/E,\qquad T=2AB/E.
$$

Dies ist die Summenkonvention von `energy2` und `momentum2`. Die Nullgewichte sind $(E+p)/2,(E-p)/2$. Die Hilfsdefinition `ep` für unhalbierte Nullkomponenten wird im Beweis nicht benötigt. Der Kontrast $2AB$ ist die Differenz der beiden Eingangsmischungen aus `JointStep.plus` und `JointStep.minus`. Bei positiven Amplituden ist er positiv. Für das zweite System gelten die entsprechenden Formeln mit $C,D$. Die Quadratur ergibt $E^2=p^2+m^2$. Schon die Definition der Ablesung führt zu dieser Identität. `spinor` verifiziert das reelle Eigenproblem der Modenstudie für diese aus dem Zustand gebildeten Koeffizienten. Eine feste vorab gegebene spektrale Lücke und die Zugehörigkeit zu einem konkreten räumlichen Band verlangt dieser Satz nicht.

## Was die Bilanzen erzwingen

Zugelassen werden zunächst alle Übergänge $(X,Y)\mapsto(X',Y')$ mit

$$
X'+Y'=X+Y,\qquad a'b'=ab,\qquad c'd'=cd.
$$

Die erste Bedingung erhält beide Richtungssummen, also Energie und gerichtete Differenz. Die letzten beiden erhalten die individuellen Massenquadrate und nehmen Elastizität an. Die Gesamtenergie allein erzwingt keine dieser beiden Einzelbedingungen.

Setze $P=Va$, $Q=Ub$ und analog $P'=Va'$, $Q'=Ub'$. Es folgt $P+Q=UV+ab-cd=P'+Q'$ und $PQ=UVab=P'Q'$. Daher

$$
(P'-P)(P'-Q)=0.
$$

Der direkte Durchgang bleibt immer möglich. Sobald belegt ist, dass $X'\ne X$, folgt in Lean ohne klassische Fallunterscheidung der zweite Ausgang

$$
R(X)=\left(\frac U V b,\frac V U a\right),\qquad
R(Y)=\left(\frac U V d,\frac V U c\right).
$$

`uniquely_reflected` verwendet dazu die negative Kürzungseigenschaft des konstruktiven reellen Trägers. `alternatives` liefert die ausdrückliche Alternative beider Lösungen unter der positiven Trennung $P\mathrel{\#}Q$. `comoving` beweist bei $P=Q$ die Eindeutigkeit. Wir entscheiden nicht für beliebige reelle Eingaben, ob Gleichheit oder positive Trennung vorliegt. Es wird weder LPO noch das Markov-Prinzip verwendet.

Für links einlaufendes $X$ und rechts befindliches $Y$ mit $ad>bc$ ist $v_X>v_Y$ bei positiven Einzelenergien. Die Bedingung $a'd'\le b'c'$ bedeutet, dass die beiden Systeme nach dem Kontakt ohne Durchdringung wieder auseinanderlaufen dürfen. `hard_contact` zeigt unter genau dieser zusätzlichen Bedingung die Äquivalenz mit dem reflektierten Ausgang. Der freie Durchgang würde die Ordnung verletzen. Bei identischen Massen ist der Tausch der Gewichte möglich. Ohne unabhängige Identitätsmarkierung kann er im unbeschrifteten Bild wie freier Durchgang aussehen.

Der Schritt ist umkehrbar. In den skalierten Koordinaten vertauscht er $P,Q$. Eine gemeinsame positive reziproke Umskalierung der Nullkoordinaten beider Systeme lässt $P,Q$ invariant. `reflect_covariant` beweist, dass der reflektierte Ausgang mit dieser Umskalierung verträglich ist, wenn die Spiegelparameter aus den jeweiligen Eingangssummen neu bestimmt werden. `contact_covariant` erhält die Annäherungsbedingung. Diese Kovarianz betrifft das lokale Streugesetz.

## Spiegelung mit einem aus den Eingängen bestimmten Parameter

Die Formel für $R$ bezieht sich auf Quadrate. Ein tatsächlicher Amplitudenlift ist

$$
z=\frac{(AB-CD,\ AD+BC)}{\sqrt{UV}},
\qquad H_z=\begin{pmatrix}z_1&z_2\\z_2&-z_1\end{pmatrix}.
$$

Wegen $(AB-CD)^2+(AD+BC)^2=UV$ ist die Matrix orthogonal. Dieselbe Spiegelung auf beiden Richtungspaaren liefert

$$
r'=H_z r=\sqrt{U/V}\,l,\qquad l'=H_z l=\sqrt{V/U}\,r.
$$

Die Nullgewichte sind genau $R(X),R(Y)$. Die signierten Produkte $A'B'=AB$, $C'D'=CD$ bleiben erhalten. Die aus $r',l'$ neu berechnete Spiegelung ist dieselbe. Damit ist der gesamte zustandsabhängige Kontakt auf diesem Bereich eine Involution. Die Beweise finden sich in `scatter_exists`, `scatter_unique`, `scatter_image`, `scatter_stable`, `mix_involution`, `charges_after` und `clock_products`. Der Existenzsatz für $z$ ist relational formuliert. Die normierte Wurzel wird nativ mit `r84C_sqrtR` behandelt. Das Gesetz benötigt $UV>0$, eine Ausdehnung auf verschwindende Gesamtkanäle ist damit nicht definiert.

Die Linearität gilt bei festem $z$. Da $z$ aus der gesamten Belegung stammt, folgt für den zustandsabhängigen Schritt insgesamt keine lineare Wirkung und keine Erhaltung der Paarung zweier verschiedener Eingaben. Die Erhaltung der Energie jedes einzelnen Zustands genügt für die hier getestete Bilanz.

## Zielarbeit, Rückstoß und gemessene Gangantwort

Sei $A=B$, $a=A^2>0$, $c>d$ und der Geber hinter dem Ziel. Die vertauschte Reihenfolge berücksichtigt `rear_contact`. Für das anfangs ruhende Ziel ist $E_0=2a=m$. Setze $K=E'_X-E_0$. Dann liefern `work_balance`, `scaled_cost`, `scaled_kick` und `recoil`

$$
\begin{aligned}
K&=E_Y-E'_Y, & p'_X&=p_Y-p'_Y,\\
UV K&=a(U-V)^2, & UVp'_X&=a(U-V)(U+V),\\
UVp'_Y&=(c-d)(cd-a^2).
\end{aligned}
$$

Damit sind Arbeit und Zielimpuls strikt positiv. Bei $cd<a^2$ kehrt sich der Geberimpuls um. Für $cd=a^2$ werden die Nullgewichte exakt vertauscht. `port_work` und `inertial_clock` beweisen am selben Zustand

$$
K(E'_X+E_0)=(p'_X)^2,\qquad 0<v',\quad 0<T'<1,
\qquad (v')^2+(T')^2=1,\qquad K T'=E_0(1-T').
$$

Daraus folgt $K=E_0(1/T'-1)$. Die Speisung des Zielports ist hier durch die gleich große Abnahme am Geberport belegt. Die Deutung von $K$ als kinetische Energie setzt die gewählte Ortsbewegung und die Erhaltung des inneren Zustands voraus. Insbesondere bleibt $T'$ eine normierte Kontrastablesung. Ob eine Zahl tatsächlich ablaufender Takte auf der transportierten Anregung genau dieselbe Relation erfüllt, ist eine weitere Prüfung.

### Exaktes Beispiel

Bei $(A,B,C,D)=(7,7,7,1)$ ist $z=(3/5,4/5)$. Es ergibt sich $(A',B',C',D')=(49/5,5,7/5,5)$.

| Größe | Ziel vor Kontakt | Ziel nach Kontakt | Geber vor Kontakt | Geber nach Kontakt |
|---|---:|---:|---:|---:|
| $E$ | 98 | $3026/25$ | 50 | $674/25$ |
| $p$ | 0 | $1776/25$ | 48 | $-576/25$ |
| $m$ | 98 | 98 | 14 | 14 |
| $v$ | 0 | $888/1513$ | $24/25$ | $-288/337$ |
| $T$ | 1 | $1225/1513$ | $7/25$ | $175/337$ |

Der Geber verliert $576/25$ Energieeinheiten und kehrt seine Richtung um. Die Summen sind vor und nach dem Kontakt $E_{\rm ges}=148$ und $p_{\rm ges}=48$.

## Prüfung und Grenzen

Lean 4.35.0 mit Warnungen als Fehler, gezieltes `leanchecker` und Axiomabfragen für 66 öffentliche Sätze liefen erfolgreich. 23 Sätze verwenden nur `Quot.sound`, 43 zusätzlich `propext`. Das ergänzende Programm `tests/elastic.py` prüft 4 096 Eingangsquartette mit positiven ganzzahligen Nullgewichten und dazu sämtliche 262 144 durch die Richtungssummen zugelassenen positiven ganzzahligen Ausgangsbelegungen des ersten Systems. Es prüft außerdem 1 272 Viererbelegungen mit ganzzahliger Normierung und 2 754 Übertragungen auf ein ruhendes Ziel. Dies sind exakte arithmetische Kontrollfälle.

Die Kontaktstudie begründet die Ausgänge in der gewählten elastischen Klasse. Die Herleitung ihres Zustandekommens aus Ω, die Auswahl der Kopplung, die stabile Bindung der beiden Richtungsanteile, die freie Bewegung der markierten Systeme und eine unabhängige mitbewegte Uhr bleiben eigene Beweispflichten.
