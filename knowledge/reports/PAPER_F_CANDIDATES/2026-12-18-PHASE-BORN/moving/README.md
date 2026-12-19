# Paper E/F · Zeitabhängiger Komplementraum und wechselwirkende Ausgänge

**18.12.2026 · CL-155 bis CL-158 · offene Kandidaten.** Fortsetzung von [CL-150 bis CL-154](../feedback/README.md). Gesucht ist ein Mechanismus, durch den die erste Response den Zugriff der zweiten auf gemeinsame Freiheitsgrade verändert. Drei Aspekte sind zu trennen. Die zeitliche Entwicklung des zugänglichen Raums, die Interferenz zweier tatsächlich gekoppelter Ausgangsanteile und die Wirkung eines bereits geschützten Eintrags auf jede spätere Response.

## CL-155 · Alle Geschwister und verborgene Kollektivmode

Die beiden Quellen von Dot, [FullMarkingDraft.lean](FullMarkingDraft.lean) und [MarkedFamilyDraft.lean](MarkedFamilyDraft.lean), sind unverändert aus dem Paket vom 18.12.2026 übernommen. Dessen ursprüngliche [mathematische Prosa](DOT_ORIGINAL_REPORT.md) ist beigefügt. Für eine markierte Familie $L$ von Geschwistern entsteht aus den tatsächlichen Projektionen $P_i$ und sichtbaren Moden $e_i$ der Vektor

$$
g_L=\sum_{i\in L}P_i e_i.
$$

Bei vollständiger Markierung gilt $Qg_L=0$, aber $E(g_L)=(P-1)/P^2>0$. Jede der $P$ markierten Komponenten trägt genau $1/P$ der Gesamtenergie. Das vollständige Wort wirkt auf seiner Richtung durch die Parität der Arität, auch als feste lineare Ablesung auf beliebigen Gesamtzuständen. Die minimale invariante lineare Hülle für beliebige Markierung wird durch die sichtbaren und projizierten Moden erzeugt. Die Dimensionsrechnung in der Originalprosa ist eine analytische Folgerung. Die Lean-Aussage arbeitet direkt mit Erzeugern. Damit genügt auch die vollständige Markierung einer endlichen Geschwisterfamilie für sich allein nicht, um eine einzelne Antwort ausgezeichnet zu machen. Die darin sichtbare Parität ist eine diskrete Zustandsphase ohne daraus abgeleiteten kontinuierlichen Zeitparameter.

## CL-156 · Strikt wachsender Raum tatsächlicher zeitlicher Ablesungen

[NativeFutureComplementDraft.lean](NativeFutureComplementDraft.lean) verwendet den tatsächlichen invertierbaren [CL-104-Operator](../../../../../PHASE_III/Phase3_0212/CL104Outlet.lean) $F$, seinen normierten Speicher $u$, seinen ersten ausgehenden Slot $v_1$ und die Koeffizienten $a=\mathrm{cl104A}(b),\ \beta=\mathrm{cl104Beta}(b)$ mit $a^2+\beta^2=1$. Der Index $j=0$ bezeichnet die Auslese nach dem ersten Schritt. Es werden keine neu postulierten Detektorachsen benötigt. Aus der Inversen und der Paarungserhaltung folgen

$$
e_j=F^{-(j+1)}v_1,\qquad
r_j(x)=\langle v_1,F^{j+1}x\rangle=\langle e_j,x\rangle,
\qquad \langle e_i,e_j\rangle=\delta_{ij}.
$$

Damit ist die Menge der Eingänge, deren erste $n$ frische Emissionen null sind,

$$
D_n=\{x: \forall j<n,\ r_j(x)=0\}.
$$

Der Satz `strict_filter` beweist $D_{n+1}\subsetneq D_n$ für jedes endliche $n$. Der tatsächliche Zeuge ist $e_n$, dessen erste $n$ Ablesungen verschwinden, aber dessen nächste Ablesung eins ist. Dies ist ein konstruktiver Nachweis einer mit der Dauer anwachsenden Familie zugänglicher Richtungen. Die Familie hängt nur vom Operator ab. Ihre Veränderung setzt auch keinen tatsächlichen Treffer voraus.

Die aus diesen Ablesungen hergeleitete endliche Zerlegung ist

$$
p_n(x)=\sum_{j<n}r_j(x)e_j,\qquad d_n(x)=x-p_n(x).
$$

Die Sätze `seen_early`, `seen_late`, `residual_early`, `residual_late` und `seen_orthogonal` zeigen, dass $d_n$ alle ersten $n$ Antworten auslöscht, während jede Antwort ab Takt $n$ genau die alte Amplitude behält. Die Orthogonalität liefert ohne Messpostulat

$$
E(x)=E(p_n(x))+E(d_n(x)),\qquad
E(p_{n+1}(x))-E(p_n(x))=r_n(x)^2.
$$

Dies ist eine ausgeführte mathematische Zerlegung und keine Behauptung, dass der CL-104-Schritt den Eingang zusätzlich projiziert. Insbesondere erlaubt `edit_one`, durch Hinzufügen von $t e_j$ genau die $j$-te künftige frische Antwort um $t$ zu ändern und alle anderen unverändert zu lassen. Die Anzahl zeitlich unterscheidbarer Response-Richtungen wächst somit. Ein universeller gegenseitiger Ausschluss der Antworten folgt aus dieser Orthogonalität nicht.

## CL-157 · Minimaler quadratischer Energieaufwand für Auslöschung

Ein kohärenter Gegenzustand $y$, der die ersten $n$ Emissionen von $x$ durch Überlagerung $x-y$ unterdrückt, muss in den ersten $n$ Ablesungen mit $x$ übereinstimmen. Daraus folgt $y-p_n(x)\in D_n$ und aus Pythagoras

$$
E(y)=E(p_n(x))+E(y-p_n(x))\ge E(p_n(x)).
$$

Die untere Schranke wird mit $y=p_n(x)$ exakt erreicht. Für den normierten nativen Speicher $u$ beweisen wir zusätzlich aus der vorhandenen Rückwärtsrekonstruktion von CL-104

$$
r_j(u)=\beta a^j,\quad p_n(u)=\mathrm{cl104Recon}(n),\quad
d_n(u)=a^n F^{-n}u.
$$

Der Satz `minimum_bank_cancellation` ergibt daher als exakten Mindestwert

$$
\boxed{C_n=\min_{y:\,u-y\in D_n} E(y)=1-a^{2n}}.
$$

Diese Energie bezieht sich auf den subtrahierten kohärenten Vektor $y$ im Eingangsraum. Die Energie von $u-y$ ist wegen Interferenz nicht die Summe der beiden Einzelenergien. Wir interpretieren die Schranke weder als unteilbare Ressource noch als Arbeit eines physisch unabhängigen Detektors. Ein dafür notwendiger Kopplungsmechanismus müsste diesen Gegenzustand bereitstellen.

[NativeCancellationTimeDraft.lean](NativeCancellationTimeDraft.lean) bindet den Mindestwert an die bereits formalisierten geometrischen Outlet-Massen und Zeitgrenzen aus [NativeOutletLimitDraft.lean](../NativeOutletLimitDraft.lean). Es gilt

$$
C_n=\sum_{j<n}\beta^2(a^2)^j.
$$

Die drei nativen Grenz- bzw. Schrankenresultate sind damit direkt auf das Minimum übertragen.

- Bei zunehmender Arität $P$ und $n=P$ geht $C_n$ gegen null.
- Bei $n=P^2$ gilt für jede genügend große Arität bereits $C_n\ge 15/16$. Das ist die vorhandene native konservative Schranke am kritischen Zeitfenster.
- Bei fester Arität und $n\to\infty$ geht $C_n$ gegen eins.

Alle drei Aussagen vergleichen wohldefinierte Folgen von Präparationen mit festen Ablesefenstern. Keine stochastischen Ablesezeiten, Schwellen oder Born-Ereignisse werden eingeführt. Aus der gemeinsamen Skala mit CL-95 folgt auch hier keine Gleichverteilung der relativen Phase.

## CL-158 · Transportierte Kontakte und ihre tatsächliche Wechselwirkung

[NativeDelayedContactDraft.lean](NativeDelayedContactDraft.lean) testet eine durch den Transport versetzte Kopplung zwischen zwei verschiedenen Ausgabe-Armen. Dazu werden die vorhandenen nativen Moden $X_j,Y_j$ eines gepaarten lateralen Standorts benutzt. Der dritte, von beiden Aus- und Eingängen getrennte Speicher ist $u$. $L_A,L_B$ sind die tatsächlichen lateralen Transporte. $C_j$ besteht aus genau zwei vorhandenen `ffFoilCellReflect`-Reflexionen und dreht das Paar $(X_j,Y_0)$ mit den bereits formalisierten CL-104-Koeffizienten $(a,\beta)$.

Der Satz `shifted_contact` liefert die volle Operatorkovarianz

$$
L_A C_j=C_{j+1}L_A.
$$

Der nächste Kontakt an der weitertransportierten Mode ist somit eine aus denselben primitiven Reflexionen hergeleitete Transportform der ersten Kopplung. Der Rücktransport ist im nativen Bestand vorhanden. Dies zeigt, dass eine Kontaktfamilie aus einer gemeinsamen Transportbahn entsteht. Die Existenz und das Ausführen des ersten Kontakts bleiben Modellentscheidungen.

Wir untersuchen ein unverändert wiederholtes Wort $T=L_B C_1 F_A$. $F_A$ ist der erste CL-104-Ausgang. Die Wahl der Reihenfolge und der Ausgangsarme wird offengelegt. Kein Schritt fragt einen Klick oder eine Schwelle ab. Jede Runde erhält alle Paarungen auf dem tatsächlichen Haar-Raum. Für den beliebigen Eingang $z$ sei $u_z=\langle u,z\rangle$, $x_0=\langle X_0,z\rangle$, $y_0=\langle Y_0,z\rangle$ und $f=\beta u_z+a x_0$. Dann liefern `round_reads` und `round_bank`

$$
\begin{aligned}
\langle X_1,Tz\rangle &= af-\beta y_0,\\
\langle Y_1,Tz\rangle &= \beta f+ay_0,\\
\langle u,Tz\rangle &= a u_z-\beta x_0.
\end{aligned}
$$

Beide ersten Gleichungen verwenden denselben gerade transportierten Anteil $f$. Dessen relative Phase zum zweiten Eingangsanteil kann den zweiten Ausgang vollständig unterdrücken oder verstärken. Für $z=a u-\beta^2Y_0$ ergeben sich exakt $(X_1,Y_1)=(\beta,0)$ bei verbleibender Bankamplitude $a^2$. Bei Vorzeichenwechsel der Bankpräparation bleibt die Eingangsenergie gleich, aber der zweite Ausgang hat die Amplitude $-2a\beta^2\ne0$. Der zweite Arm wird hier auch direkt präpariert. Damit ist eine relative Phase zwischen zwei tatsächlich vorhandenen Amplituden untersucht, ohne Exklusivität zu unterstellen.

Beide Einlassleitern bleiben für diese Präparation leer (`inlet_advance`, `prep_clean`, `new_ready`). `both_forever` beweist für jede der folgenden Runden $n\ge0$, jeweils nach dem ersten als exklusiv präparierten Ergebnis,

$$
d_n=a^n a^2,\quad
\langle X_1,T^{n+2}z\rangle=a\beta d_n,\quad
\langle Y_1,T^{n+2}z\rangle=\beta^2 d_n.
$$

Für die nativen Koeffizienten sind beide Ausdrücke von null verschieden. Für jede dieser Runden stehen ihre quadratischen Energien im Verhältnis $a^2:\beta^2$. Das ist eine deterministische Aufteilung auf gleichzeitig aktive Ausgänge. Die Form einer normierten Energiegewichtung allein erzwingt keine exklusiven Einzelereignisse.

Schließlich wird die wichtige Gegenprobe der bereits gespeicherten Response erneut durchgeführt. `old_independent` und `stored_no_feedback` zeigen für beliebige Gesamtzustände und jede Veränderung einer alten Ausgangsmode mit Alter mindestens eins, dass sämtliche späteren frischen Auslesewerte in beiden Armen exakt gleich bleiben. Der alte Eintrag wandert einen Slot weiter und passiert damit die Kopplung bei Alter eins. Das gemeinsame Kontaktwort wirkt weiter. Die Rückwirkung liegt hier bei der noch am Kontakt beteiligten Amplitude. Ein bereits weitertransportierter Eintrag sperrt auch in diesem wechselwirkenden Modell keine zukünftige Response.

## Schlussfolgerung und nächste Prüfung

Aus dem offenen Transport folgen ein strikt wachsender zeitlicher Ableseraum, eine exakte Auslöschungsenergie und eine verschiebbare reale Kopplung. Der konkrete Test mit zwei Ausgängen zeigt eine phasenabhängige Interferenz und deren Wiederkehr über beliebig viele Runden. Sie entsteht ohne zusätzliche Schaltentscheidung. Der wichtige Unterschied zwischen transienter Auslöschung und dauerhaft geschützter Antwort ist mathematisch präzisiert. Für eine direkte Rückwirkung der geschützten Einträge müsste die native Dynamik einen neuen Kontakt mit dem bereits weitertransportierten Anteil erzeugen oder den noch verfügbaren Eingang auf andere Weise verändern. Ob eine solche Kopplung aus dem vorhandenen Ω-Aufbau zwingend folgt, bleibt offen. Ebenso offen bleiben autonome Ereignisexklusivität und ihre Born-Verteilung.

## Reproduktion

Alle fünf neuen Entwürfe mit zusammen 88 Theoremen einschließlich privater Hilfssätze wurden mit Lean 4.35.0 warnungsfrei gebaut und mit `leanchecker` geprüft. Die 332 Deklarationen liegen innerhalb von `propext` und `Quot.sound`. Der native Abhängigkeitsabschluss umfasst 1.170 Quelldateien. Alle fünf neuen Entwürfe haben isolierte native Imports. Die sechs weiteren Entwürfe aus dem übergeordneten Verzeichnis werden als Voraussetzungen neu kompiliert. Der Replay verwendet vorhandene native Buildprodukte des integrierten Bestands. [Status](replay/status.json), [Axiome](replay/axioms.json), [Prüftreiber](replay/replay.py) und [exakte Kontrollen](replay/transport_controls.py). Der Prüfcode benutzt Leans Meta-Schnittstelle ausschließlich zur Axiomkontrolle. Mathlib wird weder importiert noch gebaut. Ein vollständiger Projektneubau wird durch diesen Lauf nicht behauptet.

Im Repository-Stamm mit Lean 4.35.0 die integrierten Voraussetzungen bei Bedarf mit den nativen Lake-Zielen bauen. Anschließend den Replay in ein neues Verzeichnis schreiben.

```bash
d=knowledge/reports/PAPER_F_CANDIDATES/2026-12-18-PHASE-BORN/moving
lake env python3 -B "$d/replay/replay.py" "$(mktemp -d)/run"
```

Die exakten Python-Gegenrechnungen prüfen die Kreisidentitäten, die Energieerhaltung bei der konkreten Kopplung, die Wiederkehr und die geometrische Auslöschungsenergie. Sie ersetzen keine Lean-Sätze. Die Dot-Entwürfe sind per SHA-256 mit dem Lieferpaket abgeglichen. Der Katalogvorschlag bleibt offen und unreserviert. Unabhängige Übernahme, Integration und Paper-Freigabe stehen aus.


Continuation: [Closed return and the retention budget (CL-159–162)](../loop/README.md) changes the open route itself, thereby allowing feedback with exact loss of retained energy.
