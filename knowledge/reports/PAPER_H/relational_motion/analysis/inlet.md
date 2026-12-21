# Was die Änderung eines lokalen Drehtakts kostet

Die Belege stehen in InletMotion.lean unter CNNA.InletMotion. Der Träger ist die benannte Ω-Energievervollständigung mit den beiden Quellkoordinaten $x$, dem ankommenden Paar $w$ und dem neu gespeicherten Paar $y$. $D(x)=\|x\|^2$ bezeichnet die quadratische Norm. Für die operative Breite $P=b+2$ und $a=\mathrm{cl104A}(b)>0$, $\beta=\mathrm{cl104Beta}(b)\ne0$ gilt $a^2+\beta^2=1$. Eine feste Einheitsdrehung $U$ liefert

$$x'=U(ax-\beta w),\qquad y=\beta x+aw.$$

**Formal.** Der Abstand vom freien Folgewert erfüllt $D(aUx-x')=\beta^2D(w)$ (effort). Für einen gewünschten Folgewert $x'=Vx$ mit einer zweiten Einheitsdrehung $V$ ergibt native_cost direkt auf Ω

$$
\beta^2 D(w)=\left[(1-a)^2+aD(U-V)\right]D(x).
$$

Der erste Summand beschreibt den Mindestzulauf zum Erhalt der aktiven Norm im ursprünglichen Drehtakt. Der zweite erfasst die zusätzliche Phasenänderung. native_steer und steering_turn zeigen Erreichbarkeit ohne Division für $x=\beta t$ und $w=at-\bar U Vt$. Dieses einzelne Eingangspaket wird vorab präpariert. Bei $U=a+i\beta$ und $V=1$ gilt sogar $D(w)=D(x)$ zwingend (native_stationary). Für jeden Anfangswert genügt der um einen Viertelkreis gedrehte Eingang $w=ix$ (hold_first). Bei normerhaltender Zielbewegung ergibt die Ein-Schritt-Bilanz $D(y)=D(w)$. Der Zulauf ist hier Durchsatz.

**Gegenprobe.** Bei $x=\beta$ auf der reellen Achse ergeben die gleich energiereichen Eingänge $w=2a$ und $w=-2a$ die Folgezustände $-aU\beta$ und $3aU\beta$. Der Eingang $w=a$ leert die aktive Quelle (same_energy_kicks). Das Minuszeichen kehrt die Phase um eine halbe Drehung. Daraus folgt keine Umkehr einer räumlichen Geschwindigkeit. Nach dem Ende des Pakets gilt $x_{1+n}=a^nU^n x_1$ (after_release). Die Vorbereitung verändert die Amplitude und Phase. Der folgende freie Takt bleibt gleich. Ein abgegebener Eintrag wandert in jedem Schritt genau eine Registerstelle weiter (free_transfer). Die Geschwindigkeit in diesem Index ist durch die Verschiebung vorgegeben.

**Analytische Folgerung.** Wenn $V=Ue^{i\delta}$, dann beträgt die Mehrzufuhr gegenüber Gleichlauf bei fester Breite

$$
\Delta B=\frac{4a}{\beta^2}D(x)\sin^2(\delta/2)
=\frac{a}{\beta^2}D(x)\,\delta^2+O(\delta^4).
$$

Mit dem natürlichen Sehnenmaß $h=|1-U|$ für $U=a+i\beta$ gilt $\beta^2=h^2(1-h^2/4)$. Für $\delta=\nu h$ und feste $\nu$ geht $\Delta B$ gegen $D(x)\nu^2$. Der verbleibende Mindestzulauf $(1-a)D(x)/(1+a)$ verschwindet. Diese pro Schritt quadratische Abhängigkeit ist ein Maß des Aufwands, eine fremde relative Drehung zu halten. Bei einem dauernden Versatz über $N$ Schritte der gleichen aktiven Norm addiert sich der Aufwand zu $N\Delta B$. Bei begrenzter Gesamtzufuhr bleibt im Grenzübergang kein dauerhafter Versatz dieser Größenordnung. Die Bilanz belegt weder eine gespeicherte kinetische Energie noch Trägheitsmasse oder Zeitdilatation. Dafür fehlen ein abgeleiteter Ortsbegriff und eine freie Bahn mit verändertem Bewegungsgesetz nach Ende des Zulaufs.

Die Kontrolle inlet.py vergleicht 180 rationale Fälle. Davon verwenden 36 die exakten nativen Koeffizienten von $P=5$. Die übrigen Fälle dienen dem algebraischen Vergleich mit rational parametrisierten Einheitsdrehungen.
