# Welche Wellenstruktur trägt CL-160?

Die fünf ursprünglichen Module sind im gemeinsamen [Prüfbericht](REPORT.md) neu geprüft und in die Untersuchung am selben Träger eingebunden. Die Ergebnisse dieses Textes betreffen das Rückkehrwort. Die Folgestudie prüft zusätzlich die Vorwärtsfolge.

## Der entscheidende Unterschied

Die Quelle sendet mit der Zeit kleinere Signale aus. Jedes bereits abgegebene Signal läuft dagegen mit unveränderter Amplitude die Ausgangsfolge hinauf. Die genaue Aussage verlangt zwei Indizes. $n$ zählt Anwendungen des Rückkehrworts $T$ und $j$ bezeichnet einen Platz auf der Leiter. Eine physikalische Sekunde oder Länge ist damit nicht definiert.

Das Ergebnis folgt aus der vollständigen Operation $T$ und den CL-104-Leiterrelationen. Die vier Aussagen über die zeitlichen Energiegrenzwerte allein bestimmen keine Wellengleichung. Als Gegenprobe kann man die Emissionen in ein Summenregister buchen, das nur den bisherigen Gesamtwert kennt. Die vier Aussagen über Quelle und Buchung blieben dabei bestehen, während räumlicher Transport in diesem vereinfachten Beobachtungsmodell überhaupt nicht definiert wäre.

## 1. Welche beiden Auslesungen?

Mit $u$ als Bank, $r=X_1$ als rückgeführter Amplitude, $v=Y_0$ als rechtem Kontaktplatz und $f=Y_1$ als frischem Ausgang gelten in jeder Runde

$$
d=au-\beta r,\quad r'=\beta u+ar,\quad
u'=ad-\beta v,\quad f'=\beta d+av,\qquad a^2+\beta^2=1.
$$

Der vorbereitete Zustand aus NativeSourceRecordBirthDraft entsteht nach drei gezielten Kontakten aus leeren Ausgangsbereichen. Unter $T$ liefert er

$$
r'=a^2\ne0,\qquad f'=0,\qquad f''=-\beta^2a^2\ne0.
$$

Das geschützte ältere Phasenmerkmal bleibt dabei ungleich null. **readout_obstruction** schließt für diese Auslesung jede Gleichung $A r'=D f'$ mit $A\ne0$ aus. Damit scheitert die Interpretation dieser beiden Zahlen als gleichzeitig am selben Ort ausgelesene, fest skalierte $E_y$ und $B_z$ einer einzelnen laufenden, linear polarisierten Vakuumwelle entlang $x$. Eine Überlagerung gegenläufiger Wellen oder ein Nahfeld muss diese Bedingung nicht erfüllen. Für die älteren Plätze $X_2,X_3,\dots$ widerlegt **old_not_travelling** zusätzlich die allgemeine Transportgleichung des freien Ausgangs. Schon der Einheitszustand auf $X_2$ liefert den Widerspruch.

## 2. Der freie Teil des rechten Kanals

Die andere Paarung besteht aus $R_j=Y_{j+1}$ und $L_j=W_j$, jeweils als Auslesung am Zustand. Für beliebige Zustände beweisen **shift_out** und **shift_in**

$$
R_{j+1}^{n+1}=R_j^n,\qquad L_j^{n+1}=L_{j+1}^n.
$$

Der Schritt von $Y_0$ zu $Y_1$ gehört zum Kontakt. Hier wäre eine freie Verschiebung falsch. Die Verwendung desselben Index für beide Folgen ist eine Wahl der Zuordnung. Insbesondere macht sie zwei Plätze noch nicht zu einem physikalischen Ort.

Für $e=R+L$ und $m=R-L$ beweisen **characteristic**, **coupled** und **wave** die beiden gekoppelten Gleichungen und ihre Folgen für $j\ge1$.

$$
\begin{aligned}
2e_j^{n+1}&=(e+m)_{j-1}^n+(e-m)_{j+1}^n,\\
2m_j^{n+1}&=(e+m)_{j-1}^n-(e-m)_{j+1}^n,\\
w_j^{n+2}+w_j^n&=w_{j-1}^{n+1}+w_{j+1}^{n+1}\qquad(w=e,m).
\end{aligned}
$$

Die Koordinaten haben einen bedingten Eindeutigkeitssatz. Fordert man für orts- und zeitunabhängige reelle lineare Auslesungen $e=xR+yL$, $m=uR+vL$ genau diese Laufrichtungen von $e+m$ und $e-m$ für alle nativen Zustände, dann und nur dann gilt $u=x$, $v=-y$. Dies zeigt **linear_iff** mit nativen Testzuständen. Erst die Normierung der elektrischen Auslesung beider Einheitspulse auf eins legt $x=y=1$ fest. Die Wahl der Maxwell-Charakteristiken als Vergleichskriterium enthält bereits physikalische Struktur.

Im eindimensionalen Vakuumvergleich mit einer festgelegten Polarisation schreibt man $e=E_y$, $m=cB_z$. Dann lauten die Maxwell-Gleichungen $\partial_t e=-c\,\partial_x m$ und $\partial_t m=-c\,\partial_x e$. Die Kombinationen $e\pm m$ laufen mit $\pm c$. Bei $\Delta x=c\Delta t$ erhält man durch Abtastung genau die obigen inneren Aktualisierungen. Diese Rechnung geht von der Maxwell-Gleichung zu den Abtastwerten. Ein glattes Feld, der Wert von $c$ und eine Raumzeitabbildung werden dadurch aus CNNA nicht gewonnen.

Die akustische Gegenprobe funktioniert ebenso exakt. Druck $p$ und mit der Impedanz multiplizierte Teilchengeschwindigkeit $Z_0v_x$ erfüllen dieselbe Summen- und Differenzdarstellung. Die beiden Beschreibungen stellen verschiedene physikalische Anforderungen an die Transformation der Felder und die Kopplung an Materie.

## 3. Energie, Fluss und Verzögerung

Setze $\rho_j=R_j^2+L_j^2$ und $J_j=R_j^2-L_{j+1}^2$. **field_energy**, **continuity** und **finite_balance** ergeben

$$
e_j^2+m_j^2=2\rho_j,\quad e_jm_j=R_j^2-L_j^2,\quad
\rho_j^{n+1}-\rho_j^n=J_{j-1}^n-J_j^n \quad(j\ge1).
$$

Für $C=u^2+r^2+v^2$ und $P_j=C+\sum_{i=0}^j\rho_i$ gilt sogar $P_j^{n+1}+J_j^n=P_j^n$. Das Fenster erfasst nur die benannten Komponenten. Der Fluss durch einen Schnitt entnimmt den beiden benachbarten Plätzen jeweils den auf den Schnitt zulaufenden Anteil. Allgemein ist er deshalb vom Produkt am selben Platz verschieden. Bei leerem rechten Zulauf stimmen beide überein. Alle Energien sind hier quadratische CNNA-Größen ohne SI-Kalibrierung.

**flight** beweist ohne Leerheitsannahme $R_j^{j+1+n}=f^{n+1}$. Bei leerem rechten Kontakt und leerer Eingangsleiter gilt zusätzlich

$$
J_j^{j+1+n}=\rho_j^{j+1+n}=(f^{n+1})^2,\qquad
\sum_{n=0}^{N-1}J_j^{j+1+n}\longrightarrow u_0^2+r_0^2.
$$

**all_cuts** zählt ab Runde $j+1$, sodass ein zuvor belegter Ausgang den Grenzwert nicht verfälscht. **fixed_fades** liegt für jedes feste $j$ schließlich unter jeder positiven Schwelle. Bei positiver aktiver Anfangsenergie gibt es nach **moving_pulse** ein $n\in\{0,1\}$, für das dieselbe positive Dichte an allen Plätzen zeitversetzt auftritt. **no_uniform_fading** widerlegt deshalb das Verschwinden gleichmäßig in $j$. Die Resultate gelten bei festem endlichem Aritätsparameter. Eine geometrische Verdünnung im dreidimensionalen Raum wurde nicht untersucht.

## 4. Polarisation und Dualität

Das freie Maxwell-Feld erlaubt die Vierteldrehung $(\mathbf E,c\mathbf B)\mapsto(c\mathbf B,-\mathbf E)$. Auf den zwei reellen Amplituden $R,L$ erzwingt die Erhaltung beider Transportrichtungen bei jeder orts- und zeitunabhängigen punktweisen linearen Abbildung eine Diagonalmatrix. Deren Quadrat kann nicht $-I$ sein. **shift_maps** und **no_local_duality** gelten für diesen präzisen Ansatz. Andere Träger, ortsübergreifende Operatoren und einzelne ausgewählte Lösungen sind nicht ausgeschlossen. Auch eine einzelne lineare Polarisation des echten freien Maxwell-Feldes ist unter dieser Drehung für sich genommen nicht abgeschlossen.

Mit zwei zusätzlich gepaarten Zuständen $z,w$ an denselben Indizes definiert die Vergleichskonstruktion

$$
\mathbf E_\perp=(R_y+L_y,R_z+L_z),\quad
c\mathbf B_\perp=(-R_z+L_z,R_y-L_y).
$$

**turn_fields**, **turn_twice** und **turn_transport** realisieren die Vierteldrehung auf den vier Abtastwerten, ihr Quadrat und ihre Verträglichkeit mit dem freien Transport. **clean_null** zeigt für zwei leere Zuläufe die beiden Nullfeldbedingungen $\mathbf E\cdot\mathbf B=0$, $|\mathbf E|^2=c^2|\mathbf B|^2$ und den entsprechend gerichteten normierten Energiefluss. Dies ist ein konstruktiver Vergleich mit zwei Kopien. Die zweite transportierte Polarisation und die Identifikation eines gemeinsamen transversalen Rahmens sind zusätzliche Eingaben. Es gibt hier keinen Satz über eine Dualität der Quellenkopplung.

Der getrennte Kontinuumsteil enthält bereits [einen transversalen Quotienten der Dimension zwei](https://github.com/antaris82/CNNA-Research/blob/97af2eb22f8747c642c64c283330e19fda537bbd/CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Kinematics/Task15Final.lean#L144-L155), [Drehgewichte](https://github.com/antaris82/CNNA-Research/blob/97af2eb22f8747c642c64c283330e19fda537bbd/CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Dynamics/NullSectorTask10/Identification.lean#L23-L46) und [ein Gegenbeispiel zur Herleitung von $d\star F=0$ allein aus $F=dA$](https://github.com/antaris82/CNNA-Research/blob/97af2eb22f8747c642c64c283330e19fda537bbd/CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Kinematics/Task15Maxwell.lean#L142-L149). Diese Dateien wurden als Quelltext geprüft. Sie sind keine Importe dieses Nachweises. Eine Zuordnung der zwei Kopien zu dem dortigen Quotienten, die Transport und Rahmenwechsel erhält, fehlt.

## 5. Der spezifische QED-Test

Auf dem freien Ausgang gilt $T Y_{j+1}=Y_{j+2}$ für alle $j\ge0$. Im [Einmodenmodell CL-191](https://github.com/antaris82/CNNA-Research/blob/97af2eb22f8747c642c64c283330e19fda537bbd/knowledge/reports/PAPER_G/dynamics/gain/GGainDraft.lean#L142-L147) erzwingt der skalare Kommutator $[a,a^\dagger]=rI$ die Gewichte $w_j^2=(j+1)r$. **no_creator_match** schließt sogar ein beliebig angepasstes Kontaktgewicht $w_0$ als Reparatur aus. Übereinstimmung auf dem freien Rest würde $w_1=w_2=1$ erfordern. Die Differenz ihrer Quadrate erzwingt $r=0$, im Widerspruch zu $w_1^2=2r$. **prefix_separate** stellt die vorhandene funktionierende Präfixgewichtung mit $r=1$ dem abweichenden Transport gegenüber.

Ein Platzindex zählt hier Verzögerung. Eine Photonenzahl zählt Besetzungen einer quantisierten Mode. Der Test betrifft ausschließlich die Gleichsetzung der Operatoren im genannten Modell. Er verbietet weder die Quantisierung eines Wellengleichungssystems noch eine andere Darstellung. Zur QED fehlen unter anderem die Konstruktion physikalischer Photonenmoden und ihrer Quantisierung sowie eine lokale $U(1)$-verträgliche Kopplung an geladene Quantenfelder. Die freie elektromagnetische Dualität ist von dieser Eichsymmetrie zu unterscheiden.

## Physikalische Vergleichsquellen

- [MIT 8.03, Vakuumgleichungen, ebene Wellen und Poynting-Vektor, S. 6](https://ocw.mit.edu/courses/8-03sc-physics-iii-vibrations-and-waves-fall-2016/ed647a1afd8b0e910d66870560597db3_MIT8_03SCF16_PracticeFinalExam2.pdf#page=6)
- [Princeton, gegenläufige elektromagnetische Wellen, Gleichungen 34–40 in Gauß-Einheiten](https://kirkmcd.princeton.edu/examples/destructive.pdf#page=5)
- [MIT 6.551J, Akustik, Gleichungen 2.8–2.9](https://ocw.mit.edu/courses/6-551j-acoustics-of-speech-and-hearing-fall-2004/1149b68a00a45f7c67d4a5c24ed08b51_lec_2_2004.pdf#page=5)
- [Bliokh, Bekshaev und Nori, Dual electromagnetism, Gleichung 1.2](https://arxiv.org/abs/1208.4523)
- [Berkeley 129A, QED, Photonenoperatoren und Polarisationen](https://hitoshi.berkeley.edu/129A/QED.pdf#page=3)
- [David Tong, The Standard Model, Abschnitt 3, Gleichung 3.1](https://www.damtp.cam.ac.uk/user/tong/sm/standardmodel3.pdf#page=1)

