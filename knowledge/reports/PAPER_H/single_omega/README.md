# Welche Aussagen über eine Messung überstehen die Reduktion desselben Ω-Zustands?

**ChatGPT, 22. Dezember 2026. Unversiegelte Forschung zu B, D2, E, F und H.** Quellabgleich auf [7b829b5c](https://github.com/antaris82/CNNA-Research/tree/7b829b5c7146d2162c44ccaa4504653cb8e5cd3a). Die Vorarbeiten auf c388dead sind im verwendeten Quellgraphen unverändert. Neu hinzugekommen ist Dots eigener Kandidat zu CL-295. Er wird hier weder bewertet noch verändert.

**Hauptergebnis.** Für dasselbe Anfangsobjekt, denselben Sechsarmort und dasselbe autonome Wort ist ein strikter terminaler Plusvorsprung genau dann vorhanden, wenn eine endliche, auf allen hinreichend feinen Eingangsreduktionen gleichmäßig abgesicherte Mehrheit zustande kommt. Das beweist [StableMargin.fixed_word](StableMargin.lean). Es gibt einen gemeinsamen endlichen Zeitpunkt. Wann der erste Treffer erfolgt, ist eine andere Frage. Ein symmetrisches Wort mit positivem Ausstoß widerlegt die allgemeine Behauptung, eine solche Mehrheit müsse immer entstehen.

**Grenze der Identifikation.** Die geometrische Verfeinerung und der Wechsel der Kopplung haben verschiedene Konsequenzen. Für die erste gelten exakte lokale Invarianz und eine zeitlich gleichmäßige Fehlerschranke. Für den zweiten beweisen die Abschnitte 2a und 2b eine Starrheitsaussage am ersten Puls und die scharfe Fehlerschranke für eine gemeinsame Zeitkurve.

## 1. Was bei der Verfeinerung fest bleibt

[PrimitiveOmegaCore](../../../../GlobalOmega/Primitive/Rootless_F0_A0/PrimitiveOmegaCore.lean) beschreibt die abzählbaren Kindindizes und die unbeschränkte Rückgratrichtung. Der Pin $p$ dient der Darstellung. $X$ ist ein einzelnes Element der benannten Energievervollständigung bei $p$. $W(X)$ bezeichnet das Normquadrat. Eine geometrische Umgebung allein legt noch keinen Zustand fest. Ist $X$ gegeben, stammen die kommenden Koordinaten aber bereits aus ihm.

Vier Parameter müssen getrennt werden.

| Größe | Im Code | Rolle |
|---|---|---|
| Anker $e$ | `OmegaHaarAnchorIndex`, `omegaHaarCompletion_reminimize` | Wurzel des Sektors und reduzierte Arität, geordnet durch Erreichbarkeit und Breite. Die Stufe ist selbst eine Vervollständigung. |
| Ort $c$ | [SixArm.Site](../relational_motion/src/SixArm.lean) | Position, lokale Arität und sechs verschiedene Arme. |
| $b,u$ | [SixArm.step](../relational_motion/src/SixArm.lean), [CL104Outlet](../../../../PHASE_III/Phase3_0212/CL104Outlet.lean) | Kopplung aus dem Nachbarvergleich und unitäre Drehkoordinate. Für einen Versuch konstant. Der Code setzt $b$ und die Ortsarität nicht gleich. |
| $L,n$ | [JointReduction.cut](JointReduction.lean), [SixArm.score](../relational_motion/src/OmegaTransfer.lean) | Behaltene Eingangsplätze und Zahl der seit dem Start neu geschriebenen Plätze. Beides sind native TreeN-Indizes. |

Ein **Anker** allein beendet den Baum nicht in endlicher Tiefe. Die benannte Stufe in [G526](../../../../Interfaces/LocalGlobalBridge/Rootless_Global/G526HaarDirectedStages.lean) ist ein abgeschlossener Sektor. Eine geometrisch endliche Kantenliste und ein endlicher Auszug aus dem Zulauf sind verschiedene zusätzliche Operationen. Die Nachweise unten nennen jeweils die verwendete Operation. [ArityCofinality](../../../../PHASE_III/Phase3_0130/ArityCofinality.lean) und [MonotoneDiagonal](../../../../PHASE_III/Phase3_0130/MonotoneDiagonal.lean) liefern den Ankerbezug.

## 2. Zwei exakte Resultate für ein festes Wort

**Abschneiden innerhalb der Bahn.** Setze $a_c$ gleich dem Anker aus Knoten und Arität des gewählten Ortes. [CR19b74WordParity](../../../../PHASE_III/Phase3_0212/CR19b74WordParity.lean) beweist mit `cl104_buffer_mode_cut_fixed`, dass alle hier verwendeten Puffermoden schon in diesem Sektor liegen. Selbstadjungiertheit und die Absorption geschachtelter Projektionen geben für *jedes* $e\ge a_c$

$$
\operatorname{read}_c(P_e X)=\operatorname{read}_c X.
$$

Das umfasst Bank, gesamten Zulauf und altes Band. Mit [SixArmBridge.read_step](../relational_motion/src/SixArmBridge.lean) folgt für $Y_0=P_{e_0}X$ und $Y_{j+1}=P_{e_{j+1}}U Y_j$ bei $e_j\ge a_c$ für alle $j$

$$
\operatorname{read}_c(Y_n)=\operatorname{read}_c(U^n X).
$$

Die Schnitte dürfen wechseln und müssen untereinander nicht geschachtelt sein. [EnclosingCut](EnclosingCut.lean) enthält die Beweise bis zu `repeated_score`. Für einen festen Ort erreicht eine kofinale Ankerfolge die Überdeckung ab einer Stufe für alle Zeiten zugleich. Der kleinere Auslassschnitt aus `cl104_step_not_commute_cut` blendet gerade andere Arme aus. Aus Nichtvertauschbarkeit an diesem Auslass folgt keine Nichtvertauschbarkeit jeder Auslese. Die Gleichheit der Auslese impliziert auch keine Gleichheit der Gesamtvektoren.

**Positiver symmetrischer Ausstoß.** `EnclosingCut.symmetric_autonomous` verwendet dieselbe Quelle `SixArm.prepare p c r173RotationOne` für alle Zeiten, ein festes $b$ und die Einheitsdrehung der Bank. Der Rest des Schritts enthält die reale Auslasskopplung und die Verschiebung. Für jedes $n>0$ bleibt $0<S_+(n)=S_-(n)$ auch bei wiederholten überdeckenden Schnitten. Kein nichtnegativer Rest erlaubt dann die geschützte strikte Mehrheit. Dies nutzt unmittelbar [CL288OmegaTerminalDecision](../../../../PHASE_III/Phase3_0261/CL288OmegaTerminalDecision.lean). Das Gegenbeispiel betrifft die zugelassene Klasse. Eine Auswahl eines speziellen Wortes könnte die Symmetrie ausschließen und müsste dazu gesondert begründet werden.

## 2a. Welche Kopplungen können denselben ersten Puls darstellen?

**[ReadRigidity.common_tick_iff](ReadRigidity.lean)** prüft die stärkere Lesart, nach der auch der Kopplungsindex $b$ bei festgehaltenem Ort bloß die Auflösung eines einzigen Schritts beschreibt. Der Test benötigt nur die beiden quadratischen Gewichte des *neu geschriebenen* ersten Paares. Es wird keine Übereinstimmung der Amplituden vorausgesetzt.

Seien $X,Y$ zwei feste Ω-Zustände, etwa $Y=UX$ für eine beliebige gemeinsame Entwicklung. Halte den Ort $c$ einschließlich seiner Moden und beide Ausleseachsen fest. Auf einer Menge von mindestens drei verschiedenen Kopplungsindizes $b$ mögen $e_b$ und $f_b$ den Ort überdecken. Selbst die Drehung $u_b$ darf mit $b$ variieren. Verglichen werden die beiden ersten Ausgabewerte von

$$
\operatorname{step}_{c,b,u_b}(P_{e_b}X)
\quad\text{und}\quad P_{f_b}Y.
$$

Exakte Gleichheit beider Gewichte für alle diese $b$ gilt **genau dann**, wenn die Bank von $X$, das erste Eingangspaar von $X$ und das ausgelesene erste Bandpaar von $Y$ alle null sind. Das alte Band von $X$, spätere Eingänge und sonstige Ω-Moden dürfen besetzt sein. Der Satz behauptet keine globale Nullenergie. Bereits ein einziger nichtverschwindender Anfangsbankvektor verbietet diese Lesart. Für ein festes $b$ bleibt die exakte Verträglichkeit aus Abschnitt 2 erhalten.

**Grenzbeweis für eine unbeschränkte Indexmenge.** Die überdeckenden Projektionen verschwinden aus den drei lokalen Auslesungen nach `complete_read`. Aus `SixArm.read_fresh` und `JointStep.collision` folgt auf jeder der beiden unnormierten Diagonalachsen für die erste Amplitude $\beta_b x+a_b w$. Dabei sind $x,w$ die entsprechenden Achsenkomponenten von Bank und Eingang. Die Bank dreht sich erst nach der Auskopplung. Das doppelte quadratische Gewicht $v$ müsste über die unbeschränkte Indexmenge konstant sein. Setze

$$
t_b=\beta_b^2,\quad d=v-w^2,\quad h=x^2+w^2,
\quad r=2d(x^2-w^2)+4x^2w^2 .
$$

Aus $a_b^2+\beta_b^2=1$ ergibt sich durch Ausmultiplizieren

$$
d^2=t_b(r-t_b h^2).
$$

Es gilt $t_b>0$ und $t_b\to0$ nach `cl104_beta_ne_zero` und `FixedOmega.uniform_gain` für ein einziges Zeitfenster der Länge eins. Also ist $d^2=0$. Kürzen des von null verschiedenen Faktors $t_b$ liefert $r=t_b h^2$. Noch einmal folgt im Grenzwert $r=0$ und damit bereits an jedem ausgewählten Index $h^2=0$. Also verschwinden $x,w,v$. Beide Achsen zusammen bestimmen die beiden Komponenten des Paares. Umgekehrt folgt die Nullausgabe direkt aus der Kollisionsformel.

**Drei Kopplungen genügen.** [BandLock.survival_injective](../autonomous_collision/src/BandLock.lean) aus der bisherigen Kollisionsstudie liefert die Injektivität von $a_b^2$. Wegen $t_b=1-a_b^2$ sind damit auch die $t_b$ für verschiedene Indizes verschieden. Vergleicht man die obige Gleichung für $i,j$ und kürzt $t_i-t_j$, erhält man

$$
r=(t_i+t_j)h^2 .
$$

Für $i,k$ gilt dieselbe Gleichung mit $k$ anstelle von $j$. Bei $j\ne k$ folgt $h^2=0$, also $x=w=v=0$. Das ist der endliche Beweis in `three_square`. Die beiden Achsen zusammen liefern `common_tick_iff`. Der vorherige Grenzbeweis in `fixed_square` ist eine zweite Herleitung für unbeschränkte Indexmengen. Er kommt ohne die Injektivität aus.

**Zwei Kopplungen reichen im Allgemeinen nicht.** Für $i\ne j$ setze $x=a_j-a_i$, $w=\beta_i-\beta_j$. Dann ist $x\ne0$ nach `BandLock.amplitude_injective`. Ausmultiplizieren liefert $\beta_i x+a_i w=\beta_j x+a_j w$. Genau diese skalare Identität beweist `two_can_match`. Für beide Diagonalachsen wähle die Bank $(x,0)$ und das erste Eingangspaar $(w,0)$ im selben Koordinatenrahmen. Die endliche Realisierbarkeit folgt aus [SixArmBudget.omega_prefix_realization](../terminal_energy/SixArmBudget.lean) mit Länge eins. Das Gewichtspaar stimmt für beide Kopplungen überein. Das sagt nichts über die weiteren Pulse aus.

**Reichweite.** Für mindestens drei verschiedene Kopplungsindizes an derselben Stelle und im selben Schritt genügt eine nichtverschwindende Bank oder ein nichtverschwindendes erstes Eingangspaar, um die exakte Übereinstimmung mit einem gemeinsamen ersten Gewichtspaar auszuschließen. Die zeitlich gleichmäßige Approximation aus Abschnitt 3 vergleicht jeweils *dieselbe* Kopplung auf beiden Seiten. Bei mitbewegten Orten, unterschiedlichen Zeitabbildungen oder nur asymptotischer Übereinstimmung ist der endliche Ausschluss nicht anwendbar. Auch ein Grenzwert von Gewichten kann positiv sein, obwohl kein einziger Wert für alle großen $b$ exakt gleich ist.

## 2b. Wie gut könnte eine einzige Zeitkurve alle Kopplungen annähern?

Der vorangehende Test verlangt exakte Übereinstimmung. [OneHistory.sharp](OneHistory.lean) quantifiziert den Fehler schon für die **Summe** der beiden bis zum Schritt $n$ neu gespeicherten Gewichte. Wir verwenden die in [SixArm](../relational_motion/src/SixArm.lean) konstruierte Präparation mit beliebigem festem Einheitsvektor $v$ in der Bank und leerem Zulauf. Für jeden überdeckenden Anker und jede Zulauflänge einschließlich null bleibt die Auslesung dieser Präparation exakt erhalten. Die verwendeten Drehungen dürfen mit $b$ variieren. Die Bilanz [SixArm.joint_ledger](../relational_motion/src/OmegaTransfer.lean) ergibt bei Schritt $n$

$$
S_b(n)=S_{+,b}(n)+S_{-,b}(n)=1-r_b^n,\qquad r_b=a_b^2 .
$$

Nach [CL160NativeOutletLimit](../../../../PHASE_III/Phase3_0250/CL160NativeOutletLimit.lean), insbesondere `iterated_mass_limits_differ`, ist $S_b(n)\to0$ bei festem $n$ und $b\to\infty$, aber $S_b(n)\to1$ bei festem $b$ und $n\to\infty$.

Gelte nun für irgendeine gemeinsame Zeitkurve $f$, alle $b$ aus einer unbeschränkten Menge und alle $n$

$$
|S_b(n)-f(n)|\le d.
$$

Der erste Grenzwert erzwingt $f(n)\le d$ für jeden einzelnen Schritt. Also ist $S_b(n)\le2d$. Der zweite Grenzwert liefert $1\le2d$. Da alle Ausgaben zwischen null und eins liegen, erreicht die konstante Vergleichsfunktion $f(n)=1/2$ genau diese Fehlergrenze. Sie ist nur ein mathematischer Vergleich. Die Herleitung setzt keine Realisierbarkeit dieser Funktion durch einen Detektor voraus. Verlangt man $f(n)\to1$, folgt sogar $1\le d$ aus der ersten Schranke.

Damit scheitert die **zeitlich gleichmäßige** Annäherung an eine einzige feste Gesamtanzeige auf derselben Schrittachse, selbst nach beliebig feiner Eingangsreduktion. Eine mit $b$ geänderte Zeitzuordnung oder ein mitbewegter Messort wird dadurch nicht ausgeschlossen. Für die geometrische Verfeinerung bei *gleicher* Kopplung gilt die positive Aussage in Abschnitt 3. Die Fehlergrenze $1/2$ hier und die Schranke für eine einzelne Zeitmarke in [Born.md](Born.md) betreffen verschiedene Vergleiche.

## 3. Gemeinsame Verfeinerung der Anker und der endlichen Zulauftiefe

Die zweite Reduktion wird zu Beginn des Versuchs ausgeführt. Es ist die aus [SixArmBudget](../terminal_energy/SixArmBudget.lean) stammende orthogonale Rekonstruktion aus der Bank und den ersten $L$ ankommenden Paaren von $P_eX$. Wir schreiben $Y=C_{e,L,c}X$. Sie ist endlich in den behaltenen Koordinaten. Das alte Band wird dabei ausgeblendet. Die betrachteten Scores summieren genau die **neuen** Ausgaben. Für eine Auswertung des ganzen alten Bandes wäre das Weglassen unzulässig.

[FixedOmega.single_source](FixedOmega.lean) hebt die Namensschranke aus [GenesisLateralTailModulus](../../../../PHASE_III/Phase3_0172/GenesisLateralTailModulus.lean) und [SixArmDecision](../terminal_energy/SixArmDecision.lean) auf den Quotienten. Für jedes $k$ wird *vor* der Wahl des Ortes und der Startzeit eine Tiefe $M$ gefunden. Alle endlichen Intervalle ab $M$ tragen zusammen höchstens $2^{-k}$ je Intervall. Auch der unendliche Rest ist so kontrolliert. Für direkte Zuläufe dieses Schritts verschiebt die Uhr nur den Anfang des Intervalls.

Die maßgebliche Fehlerrechnung ist [JointReduction.visible_error](JointReduction.lean). Für den Zustand $X-Y$ ist die sichtbare Energie von Bank und Zulauf bis $L+n$ höchstens

$$
W(X-P_eX)+\sum_{j=L}^{L+n-1}\|w_j^{(c)}(X)\|^2.
$$

Im Kopf ist der Fehler die Auslese des Projektionsrests, im Schwanz ist es die ursprüngliche Eingabe. [ReadBudget](ReadBudget.lean) verwendet die exakte orthogonale Bilanz aus [StreamSynthesis](../terminal_energy/StreamSynthesis.lean). [ReducedScores](ReducedScores.lean) und [TruncatedScores](TruncatedScores.lean) übertragen dies über das wirkliche Wort auf die Scores. Ist $r$ eine obere Schranke für den Score des Differenzzustands, dann gilt für $t>0$

$$
S_\sigma(Y,n)\le S_\sigma(X,n)+t W(X)+(1+1/t)\,r.
$$

Für die umgekehrte Richtung ist $W(Y)\le W(X)$. Die skalare Ungleichung folgt durch quadratische Ergänzung. Die Wahl von $t$ und der beiden Reduktionsschranken erfolgt vor der Wahl von Ort, Kopplung, Drehung, Ausleseachse und Zeit. Damit lautet `JointReduction.joint_uniform`

$$
\forall X,k\;\exists a,M\;\forall e\ge a,\ L\ge M,\ c,b,u,n,\sigma:
\quad |S_\sigma(C_{e,L,c}X,n)-S_\sigma(X,n)|\le 2^{-k},
$$

wobei $u$ eine Einheitsdrehung ist. Beide Seiten verwenden dasselbe Wort innerhalb des Vergleichs. Der Satz verlangt **keine** Relation zwischen $n$ und $L$. Er umfasst weder eine beliebige Maske des bereits geschriebenen Bandes noch ein Abschneiden nach jedem Schritt auf endliche Eingangsplätze.

[JointReduction.joint_limits](JointReduction.lean) beweist die Äquivalenz der Grenzwertaussagen für jede kofinale Ankerfolge und unabhängig gegen unendlich gehende Länge $L$. Selbst die Parameter des Vergleichswortes und die Beobachtungszeiten dürfen als Folgen vorgegeben sein. Die Äquivalenz transportiert einen existierenden Grenzwert. Das bloße Zulassen verschiedener Wörter begründet keine globale Identität dieser Wörter.

## 4. Endlicher Entscheid, Schutz und Gewicht

Für ein festes Wort seien $l_j,r_j$ die beiden neu gespeicherten Gewichte, $T$ die aus dem Zustand gewonnene Energie von Bank und gesamtem Eingang. [SixArmDecision.omega_complete_decision](../terminal_energy/SixArmDecision.lean) liefert $l_j\to v$, $r_j\to w$, $T=v+w$, verschwindenden Rest und ein Kriterium für das Feuern. [StableMargin](StableMargin.lean) verwendet den bereits realisierten Rest und die Persistenz aus [RealProtectedDecision](../terminal_energy/RealProtectedDecision.lean).

Eine Plusmehrheit ist ab $n$ geschützt genau dann, wenn für ein $k$ und **alle** $j$

$$
l_j+r_j+2^{-k}\le 2l_n.
$$

Die Richtung zur strikten Mehrheit verwendet den Limes der linken Seite. Ein positiver Abstand wird um höchstens vier einzelne Scorefehler geschmälert. Bei Einzelfehler $2^{-(k+3)}$ bleibt mindestens der halbe Abstand. Die gemeinsame obere Schranke zweier Anker liefert auch die Rückrichtung. Für das feste Wort folgt exakt

$$
w<v\ \Longleftrightarrow\
\exists n,k,a,M\;\forall e\ge a,\ L\ge M,\ j:
\quad l_j(Y)+r_j(Y)+2^{-k}\le 2l_n(Y).
$$

`robust_iff` gilt sogar für einen vorgegebenen Zeitpunkt $n$. Die formale Aussage ist auf Plus orientiert. Der Abstand ist wesentlich. Ein für jede Stufe separat positives Vorzeichen darf im Limes verschwinden. Der Satz liefert einen gemeinsamen endlichen Zeitpunkt, keine effektive universelle Suche nach der allerersten strikten Ungleichung. Eine Erhebung dieser Mehrheitsregel zur physikalischen Detektorregel wäre eine weitere Modellbehauptung.

## 5. Mitbewegte Wörter und die frühere Optimierung

* [JointReduction.joint_contrast und joint_adjacent](JointReduction.lean) verbinden [AdjacentOmega](../terminal_energy/AdjacentOmega.lean) mit der gemeinsamen Reduktion. Fester Ort, Anfangsbank $(1,0)$, zunächst leerer Zulauf und lange Beobachtungsfenster im Sinn von `LongWindow` ergeben beim nativen Rotor Grenzkontrast null und beim orientierten Nachbarvergleich $2/5$. Der zweite Fall besitzt für alle genügend großen Indizes eine bleibende Plusmehrheit ab dem jeweiligen Beobachtungszeitpunkt. Die beiden Drehungen sind ausdrücklich verschiedene Wörter.
* [FixedOmega.all_times](FixedOmega.lean) beschränkt für dieselbe Quelle die quadratische Abweichung der Bank ab *jeder* Neustartzeit $j$ von der freien Fortsetzung ihrer tatsächlichen Bank zu $j$. Bei $b\to\infty$ wird diese Abweichung gleichmäßig in $j,n,c,u$ beliebig klein. Das gilt für die direkte Schiebeuhr und die native Kopplung bei einheitlichem Wort pro Versuch.
* [FixedOmega.geometric_collapse](FixedOmega.lean) benötigt keine vorherige Konvergenzannahme für das Budget $I_b$. Bei exakt geometrischem Rest $r_b^m I_b$ verschwindet das Budget zwingend. Für festes $m$ geht die Kopfsumme wegen der nativen Fenstergrenze und $I_b\le W(X)$ gegen null. Der gemeinsame Tiefenmodul kontrolliert den Rest. Das schließt die [frühere optimierte Familie](../selection_bounds/Terminal.md) mit Grenzbudget $1/8$ aus, sofern man ihre dort analytisch hergeleitete geometrische Identität für die direkten Eingänge fordert. Es ist keine allgemeine Preisformel.
* [FixedDark](FixedDark.lean) beweist $r_b^2\|z\|^2\le\mathrm{cost}_b(z)$ für die native Dunkelheitskostenform. [FixedBoth.either_bank_vanishes](FixedBoth.lean) überträgt den Beweis durch eine Vierteldrehung auf beide Achsen. Hält eine feste Quelle für wachsende Kopplungsindizes jeweils eine Achse über alle Pulse exakt dunkel, geht die Anfangsenergie der ausgelesenen Bank gegen null. Selbst die Wahl der dunklen Achse darf wechseln. Der konstruktive Ausschluss allein extrahiert keinen ersten positiven Puls.
* Die [analytische Schranke $2/5$ für den Ausgleich](../selection_bounds/Preparation.md) setzt die Referenzbank, den orientierten Nachbarvergleich und die dortige Grenzbildung voraus. Im identifizierten Rahmen ist die zusätzliche vorzeichenbehaftete Zulaufenergie betragsmäßig durch die Zulaufenergie beschränkt. Der gemeinsame Tiefenmodul macht diese Abschätzung für die direkten Eingänge anwendbar. [NeighborBalance](../born_reduction/NeighborBalance.lean) beweist inzwischen die scharfe Schranke, die Gleichheitsbedingung und die Erreichbarkeit mit einem festen Ω-Zustand für den genannten Vergleich.

## 6. Wie weit das Ergebnis für den gesamten Zustand trägt

Die [bewegte Gedächtnisgleichung](memory/Zuordnung.md) ist eine eigene Studie für Ω-Sektorreflexionen. Sie trennt den Anfangsrest von allen späteren Rückwirkungen. Bei kofinalen Ein- und Ausgangsankern ist starke Konvergenz der vollen Vektoren nach $Y$ äquivalent zur starken Konvergenz der reduzierten Vektoren nach $Y$ zusammen mit $W(Y)=W(X)$. Das betrifft die dort definierten Reflexionswörter.

Der [Transport auf dem Rückgrat](diagonal/README.md) verwendet einen festen Schritt und endliche Kantenlisten. Für eine feste Einheit ist die gelesene Energie exakt $\mathbf{1}_{t\le m}$. Zwei kofinale Folgen geben eins und null. Für alle festen Zustände ist der Abstand zur vollen bewegten Bahn bei einmaliger Endprojektion genau dann asymptotisch null, wenn $m_i-t_i\to+\infty$. Bei wiederholten Projektionen muss der kleinste Vorsprung über alle Zwischenschritte gegen unendlich gehen. Das ist eine Aussage über diese Kantenlisten. Die im Beweis verwendete Stufe $m$ darf nicht pauschal durch eine beliebige Arität oder Zulauflänge ersetzt werden.

[Born.md](Born.md) trennt die bereits vorhandenen quadratischen Projektionsgewichte, ihre Kalibrierung, die Zählbilanz und die logischen Voraussetzungen des ersten Ereignisses. Die neuen Aussagen über starke Konvergenz der zurückgezogenen Effekte und über Zählabweichungen sind analytisch. Eine einzelne boolesche Anzeige und eine Verteilung über wiederholte Versuche sind verschiedene Prüfziele.

## 7. Prüfbarkeit und offene Bindungen

[Prüfprotokoll und Reproduktion](checks/README.md) · [frühere Rechnungen](../selection_bounds/README.md) · [Zuordnung im Katalog](../../../catalogue_events/chatgpt/9a1f622a6801400580ad17ad3df027d2.json)

Die zehn Katalogverweise ändern nur Wiederverwendung und Belegumfang. CL-288 bleibt geschlossen. Kein neuer Kandidat wurde durch seinen Autor angenommen. Für CL-277 ist die allgemeine Fortschrittsbehauptung im geprüften Modell widerlegt, die physikalische Einzelmarke bleibt offen. CL-283–286 erhalten die oben ausgewiesenen direkten Belege. Die übrigen Verweise betreffen die begrenzten Vergleichsrechnungen, keine vollständigen Erledigungen. Offen bleibt insbesondere die Identifikation eines einzigen physikalischen Entwicklungsworts für die verschiedenen Phasenvergleiche und die Ableitung einer lokalisierten Einzelregistrierung samt Verteilung über Versuche aus dem zugrunde gelegten Prozess.
