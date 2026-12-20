# Haar-Wellenpakete und die beiden transversalen Freiheitsgrade

**Ergebnis der Untersuchung vom 20. Dezember 2026.** Auf einer einzigen nativen Response sind zwei unabhängig präparierbare, verlustfrei verschobene reelle Komponenten nachgewiesen. Auf dem gewählten Lorentz-Träger passen sie isometrisch in den transversalen Quotienten jedes zukünftigen Nullvektors. Der bisherige Ein-Kanal-Rücklauf und die feste, unvorbereitete Quelle erzwingen diese Paarung nicht. Hier ist [der englische Prüfbericht](REPORT.md) mit der Herkunft, den Belegstellen und der Zuordnung zu den Forschungsaufgaben.

## Welche Struktur ist schon da?

Ein Stern mit drei Kindern hat zwei Kontrastfreiheitsgrade. Für die drei normierten Geschwistermoden $V_i$ ist die Summe ihrer Auslesungen null. Mit $V_0$ und $(V_1-V_2)/\sqrt3$ entsteht ein orthonormaler Rahmen der gesamten sichtbaren Ebene. Der zyklische Kinderwechsel $C$ besitzt auf ihr keine reelle invariante Gerade. Die Kombination

$$
J=\frac{C-C^2}{\sqrt3}
$$

wirkt als $(x,y)\mapsto(-y,x)$. Vertauscht man die Orientierung, kehrt sich das Vorzeichen von $J$ um. Die Struktur zeichnet also keine einzelne Polarisationsachse aus. Der bereits integrierte Transfer von CL-218 erhält das Skalarprodukt beider Komponenten und führt sie in eine zum Ausgangsraum orthogonale Ebene.

Die Wahl eines ternären Sterns ist wesentlich. Die vorhandenen Paarleitungen benutzen vier verschiedene Arme und eine zusätzliche gemeinsame Bank. Die neue Abbildung überträgt die zwei Koordinaten zwischen diesen Strukturen. Sie beweist weder die Identität der Sterne noch eine von Ω vorgegebene Auswahl genau dieser Sichtbreite.

## Zwei Kanäle aus einem Zustand

Man muss zwei native Operationen unterscheiden.

| Operation | Was mit den alten Ausgängen geschieht |
|---|---|
| Rückkehrwort aus CL-160 | Links bleiben ältere Einträge fest. Rechts wandert ein Signal weiter. |
| Bereits vorhandene Vorwärtsfolge beider CL-104-Kontakte | Beide Ausgänge wandern synchron. Auch die zwei Zuläufe werden jeweils um einen Platz versetzt. |

Der Einheitszustand auf $X_{j+2}$ unterscheidet die Operationen direkt. Daher darf die zweite Komponente der Vorwärtsfolge nicht stillschweigend dem Rückkehrwort zugeschrieben werden.

Für die Vorwärtsfolge liefert **PairedRadiation** die beiden Auslesungen eines einzigen Zustands $z$. Auf jedem freien Platz $j$ gelten

$$
R_{j+1}(Tz)=R_j(z),\qquad L_j(Tz)=L_{j+1}(z),\qquad R_j,L_j\in K^2.
$$

Mit der zuvor geprüften Feldkonvention folgen die Dualitätsdrehung im freien Teil und die Nullfeldbedingungen bei leerem Zulauf. Die inverse Präparation eines Zielpaares beginnt mit völlig leeren **freien** Ausgängen. Dabei dürfen die beiden Kontaktplätze besetzt sein.

## Der schärfste Quellentest

Für die feste Kontaktreihenfolge, beide Kontaktplätze und beide Eingangsleitern anfangs leer, gilt für jedes neu emittierte Paar

$$
v_n=(x_n,a x_n).
$$

Jede Determinante zweier solcher Paare verschwindet. Die Quelle regt in dieser Präparation nur eine feste Gerade an. Ein nichtverschwindender Ausgang lässt sich bei denselben Leerheitsbedingungen nicht um eine Vierteldrehung drehen, indem man nur den Anfangszustand der Bank variiert.

Für eine Einheitsanregung der gemeinsamen Bank geben die Reihenfolgen $A$ und $B$ die Paare $(\beta,a\beta)$ und $(a\beta,\beta)$. Nach jeder Runde verbleibt die Bankamplitude $a^2$ mal der vorherigen Amplitude. Nach zwei Runden liegen die zwei zeitversetzten Werte gemeinsam in demselben Zustand. Bei der Konvention älterer Puls zuerst gilt

$$
\det(v_1,v_2)=
\begin{cases}
0 & AA,\\
+a^2\beta^4 & AB,\\
-a^2\beta^4 & BA.
\end{cases}
$$

Die Gesamtenergie ist bei beiden Wechseln eins. Die orientierte Fläche ist ein Unterscheidungsmerkmal der Reihenfolge. Ihre beiden Vorzeichen geben noch keine Photonhelizitäten an. Die Wechsel sind vorgegeben. Ein solcher Pulszug hat zwei unabhängige zeitliche Richtungen, obwohl nur eine Startamplitude variiert wurde.

## Der eigentliche Haar-Test

Schreibe $W_j(v)$ für das normtreue Einsetzen eines Amplitudenpaares am Platz $j$. Dann sind

$$
H_j(v)=\frac{W_j(v)-W_{j+1}(v)}{\sqrt2},
\qquad
M_j(v)=\frac{W_j(v)+W_{j+1}(v)}{\sqrt2}
$$

ein Haar-Detail und sein Mittelwert. Das Detail hat exakt zwei entgegengesetzte Werte und sonst verschwindende Ausgangsauslesungen. Detail und Mittelwert sind orthogonal und besitzen einzeln das Skalarprodukt der eingegebenen Paare. Beide verschieben sich um einen Platz pro Runde. Disjunkte Detailpakete sind orthogonal. Damit ist eine Stufe der Haar-Zerlegung nachgewiesen. Eine vollständige orthonormale Wavelet-Basis aller physikalischen Moden ist offen.

## Wie weit reicht Lorentz-Verträglichkeit?

Für die bereits markierte Signatur $(+,-,-,-)$ gilt über dem nativen Skalarkörper $K$ für jeden Nullvektor mit $k^0>0$

$$
\mathcal S_k=k^\perp/\langle k\rangle\simeq K^2,
\qquad
\langle[x],[y]\rangle=-\eta(x,y).
$$

Die Abbildung $[x]\mapsto[\Lambda x]$ ist repräsentantenunabhängig, linear, umkehrbar, skalarprodukterhaltend und verträglich mit der Komposition. Die Existenz des Vergleichsrahmens wird durch explizite Spiegelungen bewiesen. Eine globale stetige Wahl der Achsen wird nicht vorausgesetzt oder bewiesen.

Die Zuordnung der vier lokalen Achsen ist entscheidend. Im Rohrahmen aus zwei Nachbarplätzen gehört das Detail nur bei einer speziellen Beziehung der Komponenten zu $k^\perp$. Im Haar-Rahmen aus den zwei Mittelwertachsen und den zwei Detailachsen gilt hingegen für **jedes** $v$

$$
[H_j(v)]_{\rm Rahmen}=(0,0,v_1,v_2).
$$

Das Detail ist damit selbst ein transversaler Vertreter für die Referenzrichtung $k=(1,1,0,0)$. Bei einem axialen Boost bleibt dieser Vertreter unverändert, während die Nullrichtung skaliert wird. Dies betrifft den Vertreter der Polarisation. Ein Doppler-Gesetz für die gemessene Frequenz oder die physikalische Feldamplitude folgt daraus nicht.

Für die auf das Fenster komprimierte Lorentz-Abbildung $\mathcal B_j$ gilt auf dem gesamten Träger

$$
T\mathcal B_j(\Lambda)=\mathcal B_{j+1}(\Lambda)T.
$$

Dabei ist $\mathcal B_j(I)$ die Projektion auf den jeweiligen Viererraum. Die Gleichung wechselt den Rahmen mit dem Puls. Für die überlappenden **Rohrahmen** ist eine einzige Abbildung, die auf jedem dieser Räume dieselbe Vierteldrehung oder denselben nichttrivialen axialen Boost ausführt, widerlegt. Ein gemeinsamer Platz müsste gleichzeitig longitudinal und transversal transformieren. Dieser Gegenbeweis hat genau diesen Geltungsbereich. Die globale Verklebung der Haar-Rahmen bleibt zu prüfen.

## Photon und Quantisierung

Die Fachliteratur zeigt, wie man bereits quantisierte elektromagnetische Felder in Wavelets ausdrücken kann. [Havukainen, Abschnitt III](https://arxiv.org/pdf/quant-ph/0006083#page=6) führt Polarisationsvektoren und bosonische Operatoren vor dem Basiswechsel ein. Für CNNA verläuft der geforderte Nachweis in der anderen Richtung. [Caban und Rembieliński](https://doi.org/10.1103/PhysRevA.68.042107) untersuchen die Wigner-Wirkung auf Einphotonenzustände. Den dafür benötigten Zustandsraum liefert eine reelle Ebene allein nicht.

Der Unterschied zwischen Transport und Erzeugung bleibt bestehen. Ein Zeitschritt auf der Leiter zählt die Verzögerung eines Pulses. Im CL-191-Modell erfordert die bosonische Leiter bei festem Kommutator andere Gewichte. Offen bleiben die Auswahl der positiven Frequenz, die physikalische Norm, der Helizitätsnachweis und die Kopplung an geladene Quantenfelder.

Die [ursprüngliche Einzelkanalprüfung](EINZELKANAL.md) enthält den Vergleich mit Maxwell und Akustik, die Energiebilanz und die vier verschiedenen zeitlichen Grenzaussagen. Die neuen Tests verwenden die dortigen fünf Lean-Module unverändert.

