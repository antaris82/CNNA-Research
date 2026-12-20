# Kontaktfolge, Holonomie und zirkulare Moden

[Lean-Nachweise und Abhängigkeiten](REPORT.md) · [Prüflauf](build.log) · [Axiome](axioms.log) · [Gegenrechnung](controls.log)

## Was die Quelle selbst verrät

Ein einziges System mit gemeinsamer Speicherbank, zwei Kontaktplätzen und zwei Leitungen trägt die gesamte Rechnung. Die zwei tatsächlich vorhandenen Vorwärtskontakte lassen sich pro Runde in der Folge 1–2 (A) oder 2–1 (B) anwenden. Bei anfangs freien Kontaktplätzen und leerem Zulauf schreibt die Runde aus der Bankamplitude $x_n$ genau

$$
v_n=\beta x_n\begin{cases}(1,a)&A,\\(a,1)&B,\end{cases}
\qquad x_{n+1}=a^2 x_n,\qquad a^2+\beta^2=1.
$$

Hier sind $a=\mathrm{cl104A}(b)$ und $\beta=\mathrm{cl104Beta}(b)$ bei festem endlichem Parameter $b$. Es gilt $0<a^2<1$ und $a>0$. Der Index zählt Anwendungen der Kontaktfolge. Eine physikalische Sekunden- oder Frequenzskala wird dabei nicht festgelegt. Das CL-160-Rückkehrwort kehrt vorher den Transport des ersten Arms um. Der bereits geprüfte Satz `same_state_gap` trennt beide Operationen auf demselben Träger.

Die Energie beider Ausgänge zusammen ist für jede Reihenfolge gleich. Die Differenz der Einzelenergien hat dagegen den Betrag $\beta^4 x_n^2$. Bei positiver Anfangsenergie identifiziert der stärkere Arm die vorangegangene Reihenfolge exakt, auch nachdem der Puls um beliebig viele Plätze weitergewandert ist. Diese Aussage erfordert unterscheidbare Arme.

**Die Vergangenheit ist an den zwei Armen ablesbar. Für die Zukunft lassen sich zwei verschiedene Regeln mit derselben Energiebilanz konstruieren.**

| Regel ab der ersten Emission | Erzwungene Fortsetzung | Fläche benachbarter Emissionen |
|---|---|---|
| Der zuletzt stärkere Arm kommt zuerst | AAAAA… oder BBBBB… | immer null |
| Der zuletzt schwächere Arm kommt zuerst | ABABA… oder BABAB… | wechselndes Vorzeichen |

Jede Regel ist auf den erreichten Zuständen nach der ersten Emission eindeutig und benötigt ab dort weder Uhr noch Liste zukünftiger Entscheidungen. Beide respektieren die Vertauschung der Auslesungen. Beide lassen die erste Entscheidung offen. Ein Auslesewert wird konstruktiv nur bei nachgewiesen striktem Vergleich verwendet.

Die tatsächliche Spiegelung der ersten beiden freien Ausgabemoden fixiert die reine Bankanregung $U$ und vertauscht die vollständigen Zustände $A U$ und $B U$. Ein mit ihr verträglicher deterministischer Schritt kann an $U$ keinen dieser unterschiedlichen Zustände auswählen. Auch beliebig viele vorherige symmetrische Schritte helfen bei leeren Kontaktplätzen und weiterhin angeregter Bank nicht. Die Symmetrie ist eine explizite Prüfannahme. Eine zusätzliche gerichtete Vorgeschichte könnte sie brechen.

## Ein strenger Test für einen gemeinsamen Schritt

Sei $z_n$ der vollständige Zustand des vorgegebenen Laufs ab $U$. Für jede Folge gilt die Äquivalenz

$$
\exists F\quad\big[\forall u,v\;\langle Fu,Fv\rangle=\langle u,v\rangle\ \land\
\forall n\;Fz_n=z_{n+1}\big]
\quad\Longleftrightarrow\quad
\forall n\;d_n=d_0 .
$$

Es wird keine Linearität von $F$ vorausgesetzt. Bei verschiedenen Reihenfolgen an der ersten und einer späteren Stelle fehlt in der Kreuzpaarung der Term

$$
\langle U,z_n\rangle-\langle AU,Bz_n\rangle
=\beta^2(1-a)^2 x_n .
$$

Er ist bei der Einheitsbank für jede endliche Runde ungleich null. Ein zeitunabhängiger Rückkopplungsmechanismus, der zwischen A und B wechselt, kann also einzelne Normen erhalten und zugleich diese Paarung verändern. Der Satz betrifft exakt diese Zustandsfolge auf dem betrachteten Träger. Andere Operationen und größere Zustandsräume sind gesondert zu prüfen.

## Was aus der Drehung folgt

Die beiden offenen Emissionsrichtungen sind durch genau eine Drehung ineinander überführbar. Ihr komplexer Faktor von A nach B ist

$$
q_{AB}=\frac{2a+i\beta^2}{1+a^2},\qquad q_{BA}=\overline{q_{AB}} .
$$

Nur die reellen Paare und ihre Multiplikation werden in Lean benötigt. Das Produkt aller so aus den aufeinanderfolgenden Richtungen berechneten Drehungen hängt ausschließlich von Anfang und Ende ab. Jeder geschlossene Richtungsweg liefert die Identität. Auch die Zuordnung von A und B zu zwei festen geschlossenen Holonomien derselben markierten Ebene scheitert. Diese kommutieren und können die entgegengesetzten Flächen von AB und BA bei gleicher Präparation und gleicher Auslesung nicht reproduzieren.

**Die bereits in Ω konstruierten geschlossenen Markierungswege enthalten mehr Information.** Für jede Markierung existieren zwei wirkliche Schleifen, die gemeinsam die beiden konjugierten Charaktere unterscheiden. Auf der komplexifizierten Ebene ist der Koordinatenwechsel $C_\pm=X\pm iY$ umkehrbar. In diesen Koordinaten wirkt die Drehung durch $q$ und $\bar q$. Eine Spiegelung vertauscht die Zuordnung.

Die explizite Abbildung auf den Lorentz-Quotienten $k^\perp/\langle k\rangle$ erhält das Skalarprodukt. Die Nullscherungen bilden exakt den Kern der Wirkung des Stabilisators des Referenznullvektors auf diesem Quotienten. Bei orientierten Rahmenwechseln multiplizieren sich die Drehfaktoren. Die Vergleiche benötigen Rahmen und eine Nullrichtung. Die Dynamik wählt sie bisher nicht aus. Genau zwei sichtbare Sternachsen im präzisen Sinn von `twoAxes` gibt es genau bei drei Kindern. Größere Sterne erlauben markierungsabhängige Ausschnitte.

## Der stärkere Spektraltest

Für die beiden Rückkopplungsregeln, jede erste Wahl und jeden komplexen Testfaktor $|z|=1$ ergibt die gesamte zeitliche Folge der echten Auslesungen bei Einheitsbank mit $r=a^2$ und $w_A=\beta(1,a),\;w_B=\beta(a,1)$

$$
S_\pm(z)=\lim_{m\to\infty}\sum_{n<m} z^n (v_{n,1}\pm i v_{n,2})
=\frac{C_\pm(w_{d_0})+rz\, C_\pm(w_{d_1})}{1-r^2 z^2}.
$$

Der Nenner ist invertierbar. Die beiden Summanden im Zähler haben Beträge im Verhältnis $1:r$ mit $0<r<1$. Sie können sich somit nie vollständig aufheben. Gerade und ungerade Fenster konvergieren zum selben Wert. **Beide zirkularen Anteile sind für jedes solche $z$ ungleich null.** Diese Aussage gilt für die beiden untersuchten Regeln. Für beliebige A/B-Folgen gilt der schwächere Satz, dass zwei direkt aufeinanderfolgende von null verschiedene orientierte Flächen entgegengesetzte Vorzeichen haben.

Die Gewichte $+1,-1$ stimmen algebraisch mit der Rotationswirkung auf transversale Photonpolarisation überein. Das Modell liefert in diesem Test keine reine Helizität. Die Existenz beider Anteile ist mit allgemeiner Polarisation vereinbar. Für die Photonendeutung fehlen insbesondere die physikalische positive Frequenz, die Impulsdarstellung, die dynamische Erzeugung des Wegs und die Quantisierung.

## Jakitos Energieverlust

Jakito beschreibt eine Koinzidenz zweier Elektronendetektionen. Das gestreute Primärelektron verliert Energie. Ein angeregtes Plasmon kann beim Zerfall ein Elektron-Loch-Paar erzeugen. Das austretende Sekundärelektron und das im Festkörper verbleibende Loch sind von den beiden detektierten Elektronen zu unterscheiden.

Im Einzelstoßmodell der im Prüfbericht angegebenen PMMA-Arbeit gilt mit der dortigen Vorzeichenkonvention

$$
\Delta E=E_0-E_s=E_e+U_{\rm Barriere}-E_b,\qquad E_b\le0 .
$$

Bei positiver Barriere ist $E_e<\Delta E$. Die zwei detektierten Elektronen allein schließen die Energiebilanz also nicht. Im Response-Modell verbleibt nach $n$ Runden die Bankenergie $a^{4n}x_0^2$, während das wachsende Ausgangsfenster die Differenz exakt enthält. Beide Ordnungen bestehen denselben Test. Eine Materialkalibrierung ist ausdrücklich nur eine Vergleichsannahme. Es gibt hier weder eine Herleitung eines Plasmons noch einen Verschränkungsnachweis aus Koinzidenzen.
