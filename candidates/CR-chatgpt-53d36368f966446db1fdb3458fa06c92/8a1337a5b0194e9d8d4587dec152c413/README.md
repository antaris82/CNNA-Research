# Zwei Drehcharaktere bei gleicher Zeitphase

**Befund zu 53d36368.** Die gemeinsame Bahn beider Speicherstarts trägt zwei zirkulare Moden. Dieselbe Zeitphase verträgt beide. Man kann die Wirkung echter markierter Schleifen auf beide übertragen, sobald man die Markierungsebene mit den zwei Ausgangskoordinaten identifiziert. Die gespiegelte Identifikation ist ebenso isometrisch und vertauscht die Charaktere. Die tatsächlichen Kontaktwege bei festem Anker können eine nichttriviale markierte Schleife auf ihrer Ebene nicht ausführen.

Der zentrale Vergleich steht in [HelicityTest.lean](HelicityTest.lean), die Grenzen und Quellen im [Prüfbericht](REPORT.md). Die neue Aussage betrifft den bereits konstruierten diskreten Schritt auf dem Ω-Energieträger. Eine Identifikation mit physikalischen Photonenzuständen bleibt offen.

## Vom Überlappungsdefekt zur Bewegung

Wir verwenden die Konstruktion des [Elternversuchs](../../CR-chatgpt-5901637b8ed94da7a1434711531bd455/611702e66c2d4af786901d9906e34d9f/README.md). Aus benachbarten Vorfahrenprofilen entstehen die orthogonalen Differenzmoden $U,W$ derselben Bank. Setze

$$
a=\mathrm{cl104A}(b),\quad r=a^2,\quad \beta^2=1-r,\quad
\kappa=\frac{2a}{1+r},\quad \sigma=\frac{1-r}{1+r},\quad V=\kappa U+\sigma W.
$$

Es gilt $0<r<1$. Das im Code verwendete $t$ erfüllt $(1+r)t=1$ und bezeichnet einen Koeffizienten. Die Zeitvariable ist hier die Anzahl der Schritte. Die neue Bankrichtung kompensiert den alten gemischten Gram-Defekt durch $(1-r^2)(1-\kappa)=\beta^2(1-a)^2$. Das erhält alle verlangten Ausgangsamplituden einschließlich der Verzögerungen. Die Bank selbst ändert sich. Die beiden Gesetze $F_0$ und $F_1$ erzeugen aus $U$ dieselbe erste Ausgabe. Beim ersten bleibt die Richtung erhalten, beim zweiten wechselt sie.

Schreibe $E_n x=F^n(x_1U+x_2W)$. Die Ebenen sind isometrisch und schneiden einander für verschiedene Zeiten nur im Nullvektor. Sie sind nicht orthogonal. Für $j\ge i$ erhält man durch Iteration der in Lean bewiesenen Rekursion

$$
\langle E_i x,E_j y\rangle=\langle x,(rC)^{j-i}y\rangle,\qquad
C_0=I,\qquad C_1=\begin{pmatrix}\kappa&\sigma\\ \sigma&-\kappa\end{pmatrix}.
$$

$C_1$ ist eine Spiegelung. Für eine Folge von Drehungen $q_i$ ergibt sich eine vollständige Bedingung für die Erhaltung **aller** Kreuzpaarungen. Im ersten Fall gilt $q_{i+1}=q_i$, beim Wechsel $q_{i+1}=\overline{q_i}$. Damit ist eine feste nichtreelle Drehung der Bank beim Wechsel ausgeschlossen. Der reine Transport mit $F$ und $F^{-1}$ führt bei Rückkehr zum Ausgangsindex exakt zum Ausgangsvektor. Ein alternierendes Vorzeichen der Orientierung allein erzeugt keine nichttriviale Schleife.

## Was bedeutet eine mitbewegte Markierung?

Drei verschiedene Operationen sind zu trennen.

1. Eine **tatsächliche Markierung** im Sinn von `r173MarkingMember` besitzt endlichen Kantenträger. Alle durch die beiden Speicherstarts erzeugten Vektoren liegen in einem abgeschlossenen festen Haar-Sektor. Dessen einzige endlich getragene Mode ist null. Das beweist einen trivialen Schnitt. Eine Orthogonalität der Räume folgt daraus nicht.
2. Auch außerhalb dieses erzeugten Raums liegt die Änderung durch einen Kontaktblock am festen Anker im selben Sektor. Sind Anfang und Ende markiert, hat die Änderung endlichen Träger und verschwindet. Zwischenzustände dürfen unmarkiert sein. Dies gilt auch für starke Grenzwerte der Endzustände bei festem Start und Anker. Der Anker darf zwischen Blöcken wechseln, wenn alle abgetasteten Zustände markiert sind. Für einen Ankerwechsel innerhalb eines unbeobachteten Blocks liefert der Beweis keine Aussage. Eine verlustfreie orthogonale Rückprojektion rettet die Bewegung nicht. Der Projektionsverlust ist kein Verschwinden der Gesamtenergie.
3. Eine **Identifikation von Koordinaten** überträgt die Drehung einer Markierung auf zwei Impulskanäle. Für jede genuine Schleife gibt es auf endlichen Linearkombinationen der beidseitigen Zeittranslate eine wohldefinierte Isometrie, die mit beiden Zeitrichtungen verträglich ist. Auch die gespiegelte Karte erfüllt diese Tests. Ein konstruktiv bezeugtes Schleifenpaar unterscheidet die beiden Charaktere. Die Kompatibilität der Karten beweist keine Ausführung der Schleife durch die Kontakte.

## Warum zwei Starts wichtig sind

Für einen frischen Zweierimpuls $w$ bezeichne $T_{i-j}w$ die um $i$ nach vorn und um $j$ zurück verschobene Mode. Auf dem nativen Träger gilt exakt

$$
\langle T_{i-j}u,T_{k-l}v\rangle
= \mathbf 1_{l+i=j+k}\,u\cdot v.
$$

Beide Speicherstrahlen lassen sich aus zurücktransportierten Pulszügen rekonstruieren. Der quadratische Restfehler nach $n$ Runden ist $r^{2n}$. Umgekehrt erzeugen ihre beiden unabhängigen frischen Pulse alle Zweierimpulse. So stimmt die beidseitig invariante abgeschlossene Hülle von $U,V$ mit der der Impulse überein. Für $U$ allein und für $V$ allein ist die Hülle jeweils echt kleiner. Ein expliziter Zweipuls-Test verschwindet auf der ganzen einen Hülle und trennt den anderen Start ab. Die beiden Kanäle sind daher keine automatische Folgerung aus einer einzelnen gemessenen Bahn.

## Zeitphase und Drehsinn sind verschiedene Größen

Für $X_+=U+V$ und $X_-=U-V$ verschwinden die gemischten Korrelationen in beiden Zeitrichtungen. Die normierten Autokorrelationen lauten $s_\pm^{|n|}$ mit $s_+=r$ und $s_-=r$ beziehungsweise $-r$. Aus den beidseitigen Summen folgt auf dem gesamten Einheitskreis

$$
d_\pm(z)=\frac{1-r^2}{1+r^2-2s_\pm\operatorname{Re}z}>0,
\qquad d_\pm(\bar z)=d_\pm(z).
$$

Dies ist eine Dichte relativ zum normierten Winkelmaß im klassischen Fourier-Vergleich. Lean beweist Konvergenz und Wert der normierten Korrelationsreihe für jede Einheitsphase. Die unnormierten Gewichtsfaktoren sind $\|X_\pm\|^2=2(1\pm\kappa)$. Die beiden reellen Achsen sind keine zirkularen Polarisationen. Bei der konstanten Regel ist die normierte Matrix skalar. Bei der Wechselregel kommutiert sie mit einer Drehung mit nichtverschwindendem Sinus genau für $\operatorname{Re}z=0$. Auch dort folgt aus der Gleichheit der Dichten keine Drehinvarianz des gesamten Zeitschritts auf der Bank.

Auf den **Ausgangskoordinaten** liefert die Komplexifizierung dagegen für jede Einheitsphase $z$ und beide Drehsinne endliche Pakete aus denselben $N$ aufeinanderfolgenden Zeitstellen. Ihre Anfangsbelegungen sind proportional zu $(1,\mp i)$. Für denselben Übertrag einer Drehung $q$ transformiert sich jeweils das ganze Paket exakt mit $q$ bzw. $\bar q$. Zugleich gilt für jedes $N\ge1$

$$
\frac{\|F x_\pm-z x_\pm\|^2}{\|x_\pm\|^2}=\frac{2}{N}.
$$

Nur die zwei Randterme bleiben übrig. Für jedes positive Fehlerziel reicht gemeinsam dieselbe Länge. Das sind Näherungseigenvektoren der Zeitentwicklung. Sie sind keine exakten monochromatischen Zustände und keine exakt auf einen Halbkreis projizierten Pakete.

### Schärferer Test direkt am Operator

[ScalarMirror.lean](ScalarMirror.lean) prüft alle Filter aus Identität, Addition, komplexer Skalierung, Vorwärts- und Rückwärtsschritt. Die Spiegelung der Portebene vertauscht die beiden Pakete bei unveränderter Zeitphase und ist auf den endlichen Zeittranslaten isometrisch. Sie verträgt sich mit jedem dieser Filter. Für dieselbe Startstelle, Länge und Phase gilt daher exakt

$$
\|P(F,F^{-1})x_+\|^2=\|P(F,F^{-1})x_-\|^2.
$$

Auch wenn eine Folge solcher Filter auf dem gesamten komplexifizierten Träger punktweise stark gegen $D$ konvergiert, gilt $D x_+=0$ genau dann, wenn $D x_-=0$. Diese Implikation ist direkt in Lean bewiesen. Sie behauptet weder die Existenz eines speziellen Halbkreisprojektors noch eine entsprechende Sperre für Operatoren mit getrenntem Zugriff auf die Kanäle. Die räumliche Spiegelung ist von komplexer Konjugation der Zeitphase zu unterscheiden.

## Welche Folgerung trägt physikalisch?

Im klassischen komplexen Hilbertraumvergleich entsprechen die orthogonalen Translate zwei Kopien der bilateralen Verschiebung. Fouriertransformation liefert $L^2(S^1,\mathbb C^2)$ mit Multiplikation durch $z$. Ein vorgegebener Zeitbereich $A$ wirkt dort als $\mathbf 1_A I_2$. Auf jedem Bogen positiven Maßes bleiben beide Komponenten. Auf der Hülle eines einzelnen zyklischen Starts liefert diese Argumentation keine Multiplizität zwei. Dieser Funktionskalkül ist eine externe Interpretation der nativen Gram- und Abschlusssätze.

Beim Photon gehören beide Helizitäten zur positiven Energie. Ein Verfahren, das bei positiver Energie nur eine davon zuließe, bräuchte eine zusätzliche physikalische Begründung. Die einseitige gemischte Messreihe des Elternversuchs widerlegt die Existenz zweier Drehsektoren nicht. Umgekehrt definiert eine Einheitsphase nur eine Frequenz modulo einer vollen Umdrehung pro Schritt. Es fehlen eine ausgezeichnete Zeitrichtung und Skala, die positive masselose Energie-Impuls-Bahn und die aus derselben Dynamik begründete Wirkung der kleinen Gruppe über allen Richtungen. Die vorhandene Lorentz-Vergleichskonstruktion identifiziert die Charaktere bei gewähltem Schirm. Sie liefert keine solche globale Dynamik, keine Ableitung von QED und kein einzelnes Messergebnis.
