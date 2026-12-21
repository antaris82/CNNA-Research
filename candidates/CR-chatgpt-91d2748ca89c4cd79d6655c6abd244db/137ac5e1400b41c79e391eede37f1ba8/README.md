# Zwei zirkulare Anteile aus den bewegten Response-Moden

Paper H · CR-chatgpt-91d2748ca89c4cd79d6655c6abd244db · mathematischer Prüfkandidat

**Die beiden Drehsinne treten auf demselben Energieträger auf.** Die endlichen Drehungen gehören exakt zur erzeugten Response-Algebra. Auf einem dichten, in beiden Zeitrichtungen invarianten Bereich ergibt ihr Grenzwert nach Komplexifizierung eine eindeutige orthogonale Zerlegung. Beide Anteile können dieselbe Zeitphase tragen. Ob die räumliche Drehung tatsächlich mit der physikalischen kleinen Gruppe eines Lichtimpulses übereinstimmt, bleibt offen.

## Die entscheidende Unterscheidung

Eine globale Abbildung, die sämtliche Paarungen erhält und jede ursprüngliche Markierungsebene in sich abbildet, ist $I$ oder $-I$. Das folgt schon aus geeigneten Schnitten überlappender Ebenen und der Dichte der Markierungsmoden. Linearität wird für diese Richtung nicht vorausgesetzt. Auch für die beiden reellen Fälle ist damit die Erzeugung durch einen physikalischen Schleifenvorgang offen.

Der Ausweg besteht darin, dieselbe Drehung auf **zeitlich verschobene Paare von Ausgangsimpulsen** anzuwenden. Sei $F$ einer der beiden reversiblen Zeitschritte, $G=F^{-1}$ und $T_{ij}v$ der um $i-j$ verschobene Impuls mit reellen Komponenten $v$. Verschiedene Verschiebungen sind orthogonal. Für $q=(q_1,q_2)$ mit $q_1^2+q_2^2=1$ rotiert $R_n(q)$ alle Paare der Verschiebungen $-n,\ldots,n$ mit derselben Matrix

$$
\begin{pmatrix}q_1&-q_2\\q_2&q_1\end{pmatrix}.
$$

Auf dem orthogonalen Komplement wirkt die Identität. Für jedes Fenster gilt auf dem gesamten Energieraum das Gruppengesetz. Die Adjungierte realisiert die gespiegelte Drehung. Die Verbindung zu den lokalen Schleifen verwendet die vorhandenen beiden Rahmenzuordnungen. Für jede Markierung existiert ein Paar von Schleifen, dessen Koordinatenpaar sich bei Spiegelung ändert. Eine einzelne kanonische Wahl der Orientierung folgt daraus nicht.

## Drei unterschiedliche Realisierungen

| Klasse | Ergebnis |
|---|---|
| Endlicher Ausdruck der Algebra R181 aus Sektorprojektionen, reellen Skalierungen, Summen, Produkten und Identität | Für jedes feste Fenster gibt es einen exakten, paarungserhaltenden Ausdruck auf dem gesamten Raum. |
| Endliche Produkte von Spiegelungen an Linearkombinationen der vorhandenen B-Markierungsmoden | Bei festem Fenster und beliebigem $k$ gibt es ein invertierbares, exakt paarungserhaltendes Produkt $W$ mit $\|R_n(q)x-Wx\|^2\le 2^{-k}\|x\|^2$ für alle $x$. Für $W^{-1}$ gilt die gleiche Schranke zur gespiegelten Drehung. |
| Native Kontaktblöcke aus den bisherigen Austritts-, Kopplungs- und Umschaltschritten samt Umkehrungen | Ein endlicher Block kann $x$ nur dann exakt nach $Wx$ bringen, wenn $Wx=x$. Auch für Approximationen dieses festen Ziels mit gemeinsam beschränkter Ankerbreite besteht die Schranke. Kontakte mit wachsender Breite und variierenden Zielen bleiben gesondert zu prüfen. |

Der letzte Test betrifft das endliche Spiegelprodukt mit endlich getragenem Änderungsvektor. Die exakten R181-Fenster können räumlich unendliche Träger haben. Ein endliches Zeitfenster hat eine andere Bedeutung als eine endliche Kantenliste.

## Grenzbereich und scharfe Fehler

Für jeden festen Zustand im gemeinsamen Response-Raum werden die Fensterfolgen Cauchy. Die Abweichungen von der Vertauschbarkeit mit $F$ und $G$ verschwinden. Das gilt gleichmäßig über die Einheitsdrehungen bei festem Zustand.

Für alle normierten endlichen Impulsüberlagerungen zugleich beträgt der optimale gleichmäßige quadratische Fehler eines einzelnen endlichen R181-Ausdrucks genau $q_2^2$. Die Skalierung $q_1I$ erreicht ihn und ist im nichtreellen Fall keine Isometrie. Die Schranke folgt aus der endlichen Rangstruktur des schiefen Anteils und der Bessel-Ungleichung. Für Abbildungen mit einer festen endlichen Kantenliste für alle Änderungen erzwingen bereits die verschobenen Einheitsimpulse den Fehler $(1-q_1)^2+q_2^2$. Auf dieser Testfamilie erreicht ihn die Identität.

Der Bereich $D$ besteht aus genau den Zuständen in Joint, für die alle Einheitsdrehungen im gegebenen benannten Energieabschluss Grenzwerte haben. Es genügt, die Vierteldrehung $J$ zu prüfen. $D$ enthält sämtliche endlichen Pulsüberlagerungen und beide Speicherstarts. Er ist dicht in Joint und invariant unter $F,G$ und den Grenzdrehungen. Alle Aussagen benutzen einen eindeutigen Relationsgraphen. Es wird keine globale Auswahlfunktion vorausgesetzt.

## Die beiden Drehsinne

Auf $D$ gilt $J^2=-I$. Die Grenzdrehung wirkt als $q_1I+q_2J$. Für die Komplexifizierung $x+iy$ mit $x,y\in D$ ergeben sich genau die Anteile

$$
x_+=\tfrac12\big[(x+Jy)+i(y-Jx)\big],\qquad
x_-=\tfrac12\big[(x-Jy)+i(y+Jx)\big].
$$

Sie sind hermitesch orthogonal. Die Drehung wirkt mit $q_1+iq_2$ bzw. $q_1-iq_2$. Beide Klassen sind unter Vorwärts- und Rückwärtsschritt invariant. Das Vorzeichen betrifft die räumliche Drehung im gewählten Rahmen. Es legt das Vorzeichen der zeitlichen Frequenz nicht fest.

Für die zwei zirkularen Pakete aus $N\ge1$ Beiträgen mit derselben gewählten Einheitsphase $z$ und beliebigem Vergleichswert $w$ gilt

$$
\frac{\|F x-wx\|^2}{\|x\|^2}
=\frac{1+|w|^2}{N}+\left(1-\frac1N\right)|z-w|^2.
$$

Der Rest bei $w=z$ ist $2/N$. Bei $N=1$ sind alle Einheitsphasen gleich gut. Ab $N=2$ ist $z$ unter den Einheitsphasen eindeutig optimal. Die gerichtete Bewegung unterscheidet damit $z$ und $\bar z$ für ein gegebenes Paket mit nichtreellem $z$, obwohl beide dieselbe positive spektrale Dichte auf den Speicherachsen haben. Das Ergebnis gilt für jede eingesetzte Einheitsphase. Eine ausgezeichnete positive Frequenzhälfte lässt sich daraus allein nicht ablesen.

## Was aus der Speicherenergie wird

Setze $a=\mathrm{cl104A}(b)$, $r=a^2$, $g=r^2$ und $(1+r)t=1$. Für jeden der beiden normierten Speicherstarts $M_d$ ist das Grenzbild $f_d$ konstruiert. Die Paarungen bleiben erhalten. Für beide Varianten ist der quadratische Fensterfehler exakt

$$
\|f_d-R_n(q)M_d\|^2=2(1-q_1)g^n.
$$

Bei der geraden Variante liegt $f_d$ in der ursprünglichen zweidimensionalen Speicherebene. Bei der alternierenden Variante gilt mit deren orthogonaler Projektion $P_B$

$$
\|(I-P_B)f_d\|^2=\frac{4g q_2^2}{(1+g)^2}.
$$

Dies gilt für **jeden** Start. Für die Vierteldrehung ist der Anteil maximal, für die Identität und den gemeinsamen Vorzeichenwechsel verschwindet er. Das ist eine Aufteilung der erhaltenen Norm nach Drehung. Sie beschreibt weder eine zeitliche Dissipationsrate noch den Nachweis einer zweiten Messung.

[Beweiswege, Quellen, Reproduktion und offene Aufgaben](REPORT.md)
