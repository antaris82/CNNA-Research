# Die elastische Begegnung auf dem benannten Ω-Träger

**Vergleichsrechnung.** Die Vektoren und Drehungen verwenden den benannten Ω-Energieträger. Die Adressierung über `OmegaCell` hängt von eingebauten `Int`- und `Nat`-Typen ab. Die Portierung dieser Daten und der zugehörigen Beweise auf die NumberFoundation bleibt offen.

**D2 und H · Anschlüsse an A, B, E und F.** In `OmegaLift.lean` wird die elastische Abbildung auf vier markierten Koordinaten eines vollständigen Ω-Vektors realisiert. Eine harte Grenze folgt gleich mit. Bei den hier gewählten Bilanzen und der Forderung, dass zwei ankommende Anregungen nach dem Kontakt nicht durcheinanderlaufen, scheitert die stetige Fortsetzung auf den ganzen Energieträger. Das gilt für jede Realisierung derselben Bedingungen auf den Auslesungen.

## Ein einziges Wort aus drei Gattern

Die Trägermoden aus `OmegaCell` und `Contact` liefern für ein beliebiges Site und einen beliebigen Ω-Vektor $x$ die beiden geordneten Paare

$$
r=(A,C),\qquad l=(B,D).
$$

$A,B$ gehören zur ersten Markierung, $C,D$ zur zweiten. $r$ liest die rechten, $l$ die linken Kanäle an den Indizes 1 und 2. Die Indizes unterscheiden hier die Markierungen. Eine gemeinsame räumliche Position ist damit noch nicht geometrisch definiert. Setze $U=A^2+C^2$, $V=B^2+D^2$.

Auf dem Bereich $U,V>0$ bestimmt der Eingang die beiden reellen Koeffizienten

$$
z=(c,s)=\frac{(AB-CD,\ AD+BC)}{\sqrt{UV}} .
$$

Die Darstellung `State` enthält zusätzlich zum Ω-Vektor einen Nachweis positiver Richtungsgewichte und einen Faktor $i$ mit $\sqrt{UV}\,i=1$. Dieser Faktor ist eindeutig. `admissible` liefert für jeden Vektor im Bereich die Existenz eines solchen Zustands. `state_ext` beweist, dass zwei Zustände mit demselben Ω-Vektor gleich sind. Der Faktor ist keine weitere frei wählbare Anfangsbedingung. Die konstruktive Definition auf solchen Daten vermeidet eine globale Entscheidung, ob ein reelles Gewicht verschwindet.

1. Drehe beide Amplituden der zweiten Markierung um eine halbe Umdrehung.
2. Drehe das geordnete Paar der rechten Amplituden mit $z$.
3. Drehe das Paar der linken Amplituden mit demselben $z$.

Insgesamt wirkt auf jedes der beiden Richtungspaare die Spiegelung

$$
H_z=\begin{pmatrix}c&s\\s&-c\end{pmatrix}.
$$

Sie vertauscht die normierten Richtungsvektoren, also $r'=\sqrt{U/V}\,l$ und $l'=\sqrt{V/U}\,r$. Der Beweis für die reellen Amplituden verwendet die gleichwertigen Beziehungen ohne Quotienten. Für ein festes Einheits-$z$ erhält das Wort die Paarung beliebiger Ω-Vektoren (`apply_pair`). Auf zweimalige Ausführung folgt auf dem ganzen Vektor die Identität (`involution`). Der Beweis kontrolliert auch den Anteil, der in allen Zellenablesungen unsichtbar ist.

Für den aus dem Eingang ermittelten Koeffizienten liefert `coeff_fixed` die Identität $z(x')=z(x)$. Daher gilt `step_step` für die nichtlineare Abbildung auf `State`. `step_energy` erhält die volle Trägerenergie. `step_local` lässt die übrigen Auslesungen unverändert. Die Abbildung bewahrt $U,V$ und die beiden Produkte $AB,CD$ (`step_allowed`, `step_products`). `step_unique` charakterisiert die **ausgehenden Richtungsenergien** für einen ankommenden Zustand unter den elastischen Bilanzen und der Nichtdurchdringungsbedingung. Die Eindeutigkeit betrifft weder alle Amplitudenvorzeichen noch die gesamte Dynamik.

## Arbeit, Strom und Uhr am selben Vektor

Sei die erste Anregung im betrachteten Sinn in Ruhe, $A=B$ und $A^2>0$. Die zweite habe einen Rechtsüberschuss, $U>V$. Schreibe $E_1=A^2+B^2$, $E_2=C^2+D^2$, mit Strich für die Ausgabe. Dann zeigen `from_rest` und `measured_clock` direkt auf den beiden Zellen des Ω-Trägers

$$
E'_1-E_1=E_2-E'_2>0,\quad
u=\frac{A'^2-B'^2}{E'_1}>0,\quad
t=\frac{(A'+B')^2/2-(A'-B')^2/2}{E'_1}=\frac{E_1}{E'_1}\in(0,1).
$$

$$
u^2+t^2=1,\qquad (E_2-E'_2)t=E_1(1-t).
$$

Das ist ein gemeinsames Rechenergebnis an derselben Präparation. Die erste Energieänderung stimmt mit dem Verlust der zweiten Markierung überein. $u$ ist der normierte Richtungsstrom und $t$ die normierte Differenz zweier Portenergien. Die Aussage über eine bewegte körperliche Uhr erfordert noch den Nachweis, dass die beiden Größen an einer frei transportierten, gebundenen Präparation tatsächlich Ortsgeschwindigkeit und fortlaufenden Uhrgang messen. Das reine dreigliedrige Wort würde bei erneuter Anwendung sofort zurücklaufen. Die Auslösung genau eines Kontakts und seine Beendigung gehören zur Dynamik der Begegnung.

## Warum der einseitige Grenzfall eine echte Sperre ist

Betrachte den Ω-Vektor $x_0$ mit $r=0$ und $l=(1/\sqrt2,1/\sqrt2)$. Für jedes beliebig kleine $d>0$ wähle $q=d/2$ und zwei Eingänge mit demselben $l$ und

$$
r_P=\big(\sqrt{qP},\sqrt{q(1-P)}\big),\qquad P\in\{3/4,7/8\}.
$$

`launch_error` und `edge_split` liefern für beide $\|x_P-x_0\|_\Omega^2=q<d$. Die beiden Markierungen sind bei jedem dieser Eingänge einzeln zeitartig im Sinn positiver Nullgewichte, und die erste nähert sich der zweiten relativ an. Da $P>1/2$, bestimmt die Nichtdurchdringung den reflektierten Zweig. Für $U=q,V=1$ ergibt sich

$$
(B'_P)^2=\frac{V}{U}A_P^2=P.
$$

Die ausgehenden linken Energien der ersten Markierung bleiben um $1/8$ getrennt, obwohl beide vollen Eingangsvektoren gegen denselben Zustand konvergieren. `edge_obstruction` schließt schon die lokale Stabilität dieser einen Auslesung aus. `no_continuous_hard` beweist die Unmöglichkeit einer stetigen Gesamtwirkung unmittelbar in der Ω-Energienorm. Dazu wird das Quadrat einer Koordinatendifferenz durch die Energie des Differenzvektors abgeschätzt. `no_isometric_hard` schließt insbesondere jede globale Paarungserhaltung aus. Die Schlüsse brauchen weder einen LPO-Test noch einen übergangenen Zweig am Grenzpunkt.

Entscheidend ist der Geltungsbereich. Die beiden individuellen Produktinvarianten bleiben für jeden einzelnen Stoß fest, gehen entlang der Gegenbeispielreihen aber gegen null. Eine Klasse mit fester positiver Untergrenze der Produktinvarianten und beschränkter Gesamtenergie kann den Grenzpunkt ausschließen. Zu begründen wäre, ob Ω selbst eine solche Klasse stabilisiert. Weitere mögliche Änderungen betreffen den Kontaktmechanismus, die Zulässigkeit des Durchgangs oder einen zusätzlichen Kanal für innere Anregung. Eine glatte globale Fortsetzung bei unveränderten Voraussetzungen ist ausgeschlossen.

## Scharfe Stabilität innerhalb eines Sektors

**Analytische Ergänzung außerhalb des Lean-Laufs.** Auf jeder Klasse mit $U,V>0$ und $\max(U/V,V/U)\le K^2$, $K\ge1$, ist der angegebene nichtlineare Lift in der Ω-Norm beidseitig $K$-Lipschitz. Die Klasse ist unter dem Stoß invariant. Eine absolute Untergrenze der Energie ist dafür entbehrlich.

Schreibe $r=a e,\ l=b f$ mit Einheitsvektoren $e,f$ und positiven Längen $a,b$. Verwende Tilden für einen zweiten Eingang. Im markierten Viererraum ist die quadrierte Distanz

$$
(a-\tilde a)^2+(b-\tilde b)^2+
a\tilde a\|e-\tilde e\|^2+b\tilde b\|f-\tilde f\|^2.
$$

Der Stoß vertauscht nur $e$ und $f$. Die beiden Winkelgewichte ändern sich also um Faktoren zwischen $1/K^2$ und $K^2$. Der orthogonale Rest jedes Ω-Vektors bleibt unverändert. Damit folgt die behauptete Schranke auch für den vollen Träger. Bei festen Längen mit $a/b=K$ und Variation nur von $f$ ist der obere Faktor $K$ für die Distanz erreicht. Dieselbe Rechnung liefert die untere Schranke bei Variation nur von $e$.

Ist $U+V\le M$ und $UV\ge h>0$, genügt etwa $K=M/\sqrt h$. Die Gegenbeispielreihen liegen schließlich außerhalb jedes solchen beschränkten Verhältnissektors. Der kritische Parameter ist die Unausgeglichenheit der Richtungen. Die kleine absolute Energie allein erklärt das Versagen am einseitigen Rand nicht.
