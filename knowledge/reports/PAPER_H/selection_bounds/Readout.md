# Gemeinsame Auslesung und unendliche Transportfenster

Analytische Fortsetzung der ChatGPT-Studien auf c163b19e. CL-287, CL-290 und CL-291. Die am Ende festgehaltene Rechnung zu CL-295 stammt aus der Prüfung vor Dots Reservierung und dient nur der Übergabe an Dot.

## CL-287. Beide Wege am selben Zeitpunkt

Wähle an einer Seitenstelle mit zwölf Kindern zwei disjunkte Sechsergruppen. Die Gruppen 0 bis 5 und 6 bis 11 erfüllen jeweils die Ungleichheiten von [SixArm.Site](../relational_motion/src/SixArm.lean). Die arithmetische Breite der Kopplung ist ein eigener Parameter. Verwende Bankdrehungen $z,\bar z$ und die gleiche Kopplung $(a,\beta)$ mit $r=a^2$. Der Bankstart sei auf jeder Gruppe $(1,0)/\sqrt2$ bei leerem Ein- und Ausgang. Der Satz cross_read aus [CL160NativeO6Concurrent](../../../../PHASE_III/Phase3_0250/CL160NativeO6Concurrent.lean) lässt die fremden Armkoordinaten unberührt. Für die Bankrotation gilt das entsprechende Orthogonalitätslemma aus [G639](../../../../Interfaces/LocalGlobalBridge/Rootless_Global/G639HaarAmbientRotation.lean). Deshalb führt die Komposition der beiden Wörter beide Rekursionen auf einem Ω-Träger aus. Es genügt die Unabhängigkeit der Auslesungen.

Nach $N$ Schritten steht der Puls $j<N$ auf Platz $N-1-j$, siehe [protected_pulse](../relational_motion/src/JointStep.lean). Der aktive Rest ist ebenfalls vorhanden. Die Gewichte beider Wege zusammen sind

$$
w_j=(1-r)r^j\ (j<N),\qquad w_N=r^N.
$$

Paare am Endzeitpunkt die entsprechenden Plätze, einschließlich der Bank bei $j=N$. Drehe jeweils die erste Zweierkoordinate um die Testphase $q$ und mische die korrespondierenden reellen Komponenten der beiden Wege in zwei weiteren Ebenendrehungen um $\pi/4$. Das sind drei Ebenendrehungen je erfasstem Platz. Aus den Summen und Differenzen der beiden Wegamplituden folgen für eine gemeinsame Maske $A$ mit $m=\sum_{j\in A}w_j>0$

$$
K_A=\sum_{j\in A}w_j z^{2j},\qquad
E_\pm(q)=\frac{m\pm\operatorname{Re}(qK_A)}2,\qquad V_A=|K_A|/m .
$$

Die Phase wird zwischen gleich präparierten Versuchen variiert. Bei voller Maske ist $K=H_N+(rz^2)^N$, $H_N=(1-r)\sum_{j<N}(rz^2)^j$. Das realisiert den Überlapp aus [MirrorOverlap](../relational_motion/src/MirrorOverlap.lean) durch eine gemeinsame Endauslesung. Aus $|K-K_A|\le1-m$ und $|K_A|\le m$ folgt $|V_A-|K||\le2(1-m)$.

### Fehler für die gesamte Präparation

Sei der Fehler in der anfänglichen Energienorm $\delta<\sqrt m$, einschließlich beliebiger weiterer Moden. Isometrie und Projektion begrenzen den Fehler im beobachteten Unterraum durch $\delta$. Für ideale und gestörte normierte Projektionen $u,v$ ist der Winkel $\alpha$ höchstens $\arcsin(\delta/\sqrt m)$. Denn der Abstand des idealen Vektors von der Geraden durch den gestörten ist höchstens $\delta$ und das Skalarprodukt ist positiv. Bei $\delta\ge\sqrt m$ könnte die erfasste Energie ganz verschwinden.

Für jede Phase $q$ zerlegen die beiden orthogonalen Ausgänge den beobachteten Raum. Schreibe ihre Normen für $u$ als $\cos f,\sin f$ mit $0\le f\le\pi/2$, entsprechend $f'$ für $v$. Cauchy in den beiden Räumen gibt $\cos\alpha\le\cos(f-f')$. Daher $|f-f'|\le\alpha$. Minimiere beide Winkel über denselben Phasenkreis. Die maximale normierte Differenz ist jeweils der Kosinus des doppelten Minimalwinkels und nichtnegativ, weil eine Phasenänderung um $\pi$ die Ausgänge vertauscht. Somit

$$
|V'-V_A|\le
\sin\left(\min\{2\arcsin(\delta/\sqrt m),\pi/2\}\right)
\le 2\delta/\sqrt m.
$$

Das benutzt weder identische Fehler auf beiden Wegen noch einen ungestörten Nenner. Für den nativen Rotor folgt mit [MomentGap](../relational_motion/src/MomentGap.lean)

$$
|V'-r^N|\le 2\delta/\sqrt m+2(1-m)
+(1+r^N)\sqrt{(1-r)/(1+3r)}.
$$

### Welche Vergleichsabbildung ist ausgezeichnet?

Eine ebenfalls reell isometrische Zuordnung konjugiert die zweite Wegkoordinate vor dem Vergleich. Sie fixiert den Start und respektiert die Alterszuordnung. Jetzt stimmen die Wegvektoren pro Platz überein und die ideale Sichtbarkeit beträgt für jede nichtleere Maske eins. Die Vorzeichenänderung der zweiten Komponente lässt sich durch den entgegengesetzten Mischwinkel realisieren. Mit identischer Orientierung gilt dagegen schon bei $N=1$ und voller Maske $|K|^2=1-4r(1-r)(\operatorname{Im}z)^2<1$ für $0<r<1$, $\operatorname{Im}z\ne0$. Beide Ergebnisse sind sogar bei kleinen Störungen trennbar, falls $4\arcsin(\delta/\sqrt m)<\arccos(V_A)$. Eine Vergleichsabbildung, die Start und vollständige Schritte ineinander überführt, identifiziert die Wege per Induktion stets exakt. Die schwächeren Bedingungen legen die Orientierung also nicht fest.

## CL-291. Ein autonomes Wort mit kontrollierter Umkehrung

Die Adressierung aus [TreeCellCoordinates](../relational_motion/src/TreeCellCoordinates.lean) nennt die Tiefe $2j$ für $j\ge0$ und $-2j-1$ sonst. Sie zählt jede Puffermode der beiden Arme genau einmal. Verwende $R_j,L_j$ aus [OmegaCellTreeN](../relational_motion/src/OmegaCellTreeN.lean) und einen festen Rahmen. Schreibe $T_m(x)$ für die Summe der quadrierten Auslesungen beider Arme über $|j|>m$. Sie hat einen Modul aus dem Namen von $x$.

Dazu liegen für $|j|>m$ alle betreffenden Moden mindestens in Tiefe $2m+1$. Projiziere auf die beiden tiefen Armabschnitte. Der Nachweis von [named_inlet_tail](../terminal_energy/SixArmDecision.lean) gilt mit den zwei verschiedenen Bankkindern $k,l$ statt der Zulaufkinder, weil ff_tail_named_two_arms und die Frontinklusion beliebige verschiedene Kinder zulassen. Jede endliche Teilsumme wird durch die Projektionsenergie beschränkt. Mit $2m+1$ mindestens ffTailNamedModulus zur Genauigkeit $h$ folgt $T_m(x)\le 2^{-h}$, zunächst für alle endlichen Teilsummen. Daraus folgen ein benannter Grenzwert der Energie und die starke Konvergenz der orthogonalen Teilsummen. Siehe auch das zweiseitige Fehlerargument in [GenesisLateralWindow](../../../../PHASE_III/Phase3_0172/GenesisLateralWindow.lean).

Bezeichne die Projektion auf alle Zellmoden mit $P$, die auf $|j|\le m$ mit $P_m$. Auf $(I-P)x$ wirkt jedes Gatter identisch. Definiere auf den Zellkoordinaten zwei unendliche Schichten.

1. Drehe unabhängig jedes Paar $(R_j,L_j)$ um die erste feste Einheitsdrehung aus firstTurn.
2. Drehe unabhängig jedes Paar $(R_j,L_{j-1})$ um die zweite aus lastTurn.

In beiden Schichten wird jede Koordinate genau einmal benutzt. Sie erhalten zuerst auf endlichen Profilen und dann durch den obigen Modul auf dem gesamten benannten Zellraum die Paarung. Die endlichen Koeffizientensummen haben simultane Vertreter aus demselben Namen von $x$ und den beiden festen Drehungen. Ihre Differenzenergien sind die jeweiligen endlichen Restsummen. Der Grenzübergang erfordert keine Wahl beliebiger Repräsentanten. Die umgekehrte Reihenfolge mit inversen Drehungen liefert eine echte Umkehrung auf allen Koordinaten und dem unveränderten Rest. Damit entsteht ein einziges, vom Beobachtungsfenster unabhängiges Wort $W$.

Für die Vorwärts- und Rückrichtung gilt, wenn $w\ge m+n+1$,

$$
\|W_w^{\,\pm n}x-W^{\pm n}x\|^2\le4T_m(x).
$$

Auf $P_m x$ stimmen die Vektoren exakt überein. Pro Schritt vergrößert sich der Radius um höchstens eins, und der zusätzliche Platz deckt beide Endpunkte der Randgatter auch bei umgekehrter Schichtreihenfolge. Der orthogonale Rest ist fest. Auf $(P-P_m)x$ sind beide Bilder isometrisch, die Dreiecksungleichung gibt den Faktor vier im Quadrat. Für $h$ Bit quadrierte Genauigkeit genügt also die Eingangstiefe zu $h+2$. Der Beweis kontrolliert die wirklichen Vektoren und beide Inversen. Eine physikalisch ausgezeichnete Wahl der Paarung und der Nachbarschaft folgt daraus nicht. Eine native Lean-Umsetzung der unendlichen Schichten bleibt aus.

## CL-290. Ein Bereich kann den Ballistikeinwand nicht durch Umbenennung beseitigen

Die frühere [Flugrechnung](../relational_motion/analysis/flight.md) berechnet die Varianz für die Positionen $\pm(j+n)$. Es genügt eine wesentlich schwächere Voraussetzung. Trage feste Energien $A,B>0$ in zwei disjunkten markierten Gruppen mit endlichen zweiten Momenten. Seien $\mu_+(n),\mu_-(n)$ die mittleren Positionen für irgendeine gemeinsame regionale Auswertung. Dann ist mit $E=A+B$

$$
\sigma_n^2=\frac A E\sigma_{+,n}^2+\frac B E\sigma_{-,n}^2+
\frac{AB}{E^2}(\mu_+(n)-\mu_-(n))^2.
$$

Das folgt durch Zentrieren zuerst um den jeweiligen Gruppenmittelwert. Schon eine Trennung der beiden Mittelwerte um mindestens $cn-C$ für $c>0$ erzwingt ab $cn\ge C$ die Schranke $\sigma_n\ge\sqrt{AB}(cn-C)/E$. Jede Umbenennung mit Fehler $o(n)$ je Mittelwert lässt die asymptotische lineare Untergrenze unverändert. Es genügen auch zwei Teilgruppen mit positiven Energieuntergrenzen und beschränkter Gesamtenergie, indem man in der paarweisen Varianzformel nur deren Kreuzterme behält. Dies schließt eine beschränkt breite Gesamtstruktur in dieser Klasse aus. Eine andere Zuordnung mit gemeinsam wandernden Gruppen oder eine Bindung wird damit nicht ausgeschlossen.

## Vorarbeit für Dot zu CL-295

Vor der Reservierung b6b7a576 wurde an [ContactTreeN](../terminal_energy/ContactTreeN.lean) folgende Rechnung festgehalten. Sie ist kein eigener Versuch unter Dots Claim. Bei der Dreierschritt-Verdrahtung wandern die zwei rechten Markierkomponenten gemeinsam und entsprechend die linken. Auf der rechten Bahn mit Anfangsindex $i$ lautet die Folge der Drehparameter $R_i L_{i+2j}$. Dies ergibt sich aus trigger am laufenden Zentrum $i+j$. Die linke Formel ist $L_iR_{i-2j}$. Die einzelnen Markiernormen bleiben daher auf ihren Bahnen erhalten. Die exakten Vergleichstests prüfen die Formeln durch direkte synchrone Fortschreibung. Die vorliegende Rechnung identifiziert keine geometrisch ausgezeichnete Nachbarschaft und keine Auswahl einer bestimmten Begegnung. Weiterarbeit und Prüfung von CL-295 liegen bei Dot.
