# Welche Übertragung passt zur Uhr?

**CL-298 mit CL-299 · Paper H, D2 und F.** Die kinetische Interpretation lässt sich im selben positiven Streuband schärfer testen als durch einen Vergleich der Endgeschwindigkeiten. Bezeichne mit $\alpha=\arcsin m=\arccos a$ die Ruhephase des Ziels bei $k=0$. Das Vorzeichen der freien Phasenkrümmung ist dabei entscheidend. Die nachfolgenden Identitäten sind analytische Folgerungen aus der [Dispersion](bands.md) und der [positiven Anzeige](additive.md).

## Phasenarbeit auf einem Bandabschnitt

Solange die Zielmode nach der Begegnung $|k|<\pi/2$ erfüllt, gilt $0<\omega<\pi/2$. Für die in den freien Abschnitten der Schaltung ablesbare **modale** Rate $T=m/\sin\omega$ folgt

$$
K_\omega=\omega_{1,\mathrm{ein}}-\omega_{1,\mathrm{aus}}
=\omega_{2,\mathrm{aus}}-\alpha
=\arcsin(m/T)-\alpha .
$$

Die erste Gleichheit zwischen Verlust und Zunahme benutzt die Erhaltung der Gesamtphase auf dem festgelegten positiven Zweig. Für $0<|v|<a$ ist $K_\omega>0$. Setze $u=|v|$ und benutze $T^2+u^2=1$. Dann

$$
\frac{dK_\omega}{du}=\frac{m u}{(1-u^2)\sqrt{a^2-u^2}},\qquad
\frac{d k}{dv}=\frac{m}{(1-v^2)\sqrt{a^2-v^2}} .
$$

Die zweite Formel folgt durch Differenzieren von $v=a\sin k/\sin\omega$ und $\partial_k\omega=v$. Damit ist der Phasenzuwachs das Integral von $u$ gegen das lokale Maß der Änderung der Wellenzahl. Dieses Maß ist bei Ruhe $m/a$ und wächst mit $u$ im unteren Abschnitt. Bei kleinem $u$ folgt $K_\omega=(m/2a)u^2+O_a(u^4)$. Das Trägheitsmaß aus der [freien Vergleichsrechnung](../../relational_motion/analysis/dispersion.md) erhält hier eine endliche, tatsächlich vom Partner abgegebene Phasendifferenz.

Davon zu unterscheiden ist der spektrale Zuwachs des Ziels $K_E=m(1/T-1)$. Auf diesem Abschnitt gilt mit $\omega=\alpha+K_\omega$

$$
(1-a)K_\omega\le K_\omega-K_E
=\int_{\alpha}^{\omega}(1-\cos t)\,dt
\le (1-\cos\omega)K_\omega .
$$

Bei der zentralen Mode $P_1=16,P_2=8,\ k_1=0{,}5,k_2=0$ beträgt der Phasenverlust des Gebers rund $0{,}284224$, der spektrale Gewinn des Ziels rund $0{,}232036$ und der spektrale Verlust des Gebers rund $0{,}259909$. Die Norm des gemeinsamen Zustands bleibt konstant. Keine der drei Differenzen ist dadurch als physikalische Arbeit in einer vorgegebenen Einheit ausgewiesen.

## Scharfe Grenze der Umkehrung

Für $0<k<\pi/2$ haben die beiden positiven Moden $k$ und $\pi-k$ dieselben Werte von $E,p,v,T$. Die zweite Frequenz ist aber $\pi-\omega$, und $dv/dk$ wechselt sein Vorzeichen. Am Umkehrpunkt $k=\pi/2$ gilt $|v|=a$ und $dv/dk=0$. Auch im ruhenden Fall unterscheiden sich $k=0$ und $k=\pi$ durch ihre zeitliche Phase. Wer nur den normierten Richtungsstrom und die positive Gangrate kennt, kann daher die abgegebene Phase oder das Vorzeichen der Krümmung nicht bandweit rekonstruieren. Die Orientierung von $\cos\omega$ ist eine zusätzliche messbare Angabe. Diese Gegenprobe betrifft die Invertierbarkeit der Einzelablesungen. Sie behauptet nicht, dass beide Ausgänge zu demselben vollständigen Streueingang möglich sind.

Das Argument verwendet freie asymptotische Einzelmoden. Bei einem ausgedehnten Paket sind die spektralen Werte vor der Mittelung zu berechnen. Die Gangrate des mittleren Stroms und der mittlere Gang können verschieden sein. Eine zeitliche Verschiebung der Eingangslage erhält die spektrale Verteilung im untersuchten Einkanalstoß. Das ist eine andere Operation als die Übertragung von Phase durch die Begegnung. Ein universelles Kraftgesetz würde zusätzlich eine begründete Wahl des Impulses, der Zeitskala und des Gebers erfordern.
