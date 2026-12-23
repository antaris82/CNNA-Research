# Die Einlassuhr am tatsächlich entladenden Kontakt

Die vier Module `Res17Time`, `Res17Cayley`, `Res17Frame` und `Res17Delay` verwenden den Namespace `CNNA.Res17Time`. Grundlage sind `LiveLedger` und `ClockInlet`. Alle Aussagen über den Verlauf gelten für den nichtlinearen Schritt `Radiative.step`. Die Wahl dieses Schritts, der Kopplungsfunktion und der markierten Moden bleibt Modellvoraussetzung.

## Zwei bevorstehende Kontakte

Für jeden vollständigen Zustand $x$, jede zulässige Position und jeden Rundenindex $n$ sei $z_n$ der Zustand nach $n$ Schritten. Schreibe $I_n$ für seinen Slot, $u$ für den erhaltenen Pilotwert und $a=I_{n+1}$, $d=I_{n+2}$. Die beiden ersten Moden des Einlasses in $z_n$ haben genau die Koeffizienten $a,d$. Die Ablesungen aus [Geometry.md](Geometry.md) liefern nach `next_pair`, `clock_read`, `drive_read` und `interval_read`

$$
H_n=a^2+d^2,\quad Q_{2,n}=d^2,\quad (A_n,D_n)=(2a^2,2d^2),\quad
\Delta_n=A_nD_n=(2ad)^2 .
$$

$H_n$ ist der Hamiltonwert auf dem Oszillatorgraphen. $Q_{2,n}$ ist das erste Moment auf den ersten beiden Stufen. Das Intervall $\Delta_n$ vom Ursprung bleibt bei jedem Boost aus `ResponseCone` invariant. Die beiden nächsten Steuerwerte sind $ua,ud$. Ihr Produktsignal erfüllt $[2(ua)(ud)]^2=u^4\Delta_n$, auch bei $u=0$.

Mit $S_n$ für `Radiative.stock` einschließlich des geladenen Reservoirs und $Y_n$ für die frische Abstrahlamplitude beweist `balance`

$$
S_{n+3}+Y_{n+3}^2+Y_{n+2}^2=S_{n+1}+H_n.
$$

Der Indexversatz entsteht, weil der Eingang zuerst den Slot erreicht. Der Oszillatorwert bilanziert genau die nächsten beiden Einträge in die Kammer. Ihn nochmals als Energie des Schalters anzusetzen würde dieselben Anteile doppelt zählen.

## Schaltgesetz und Vorzeichen

Seien $L,G$ die orthonormalen Moden der geladenen Reserve und der Arbeitsbank. Setze $J=\texttt{r175SimpleAction}(L,G)$, also $Jx=\langle x,G\rangle L-\langle x,L\rangle G$. Für jeden Zustand $z$ ist $y$ genau dann der Kontaktzustand vor der linearen Rücklaufrunde, wenn

$$
y-z=-u I(z)\,J(y+z).
$$

Hier ist $u$ der Pilotwert von $z$. Die negative Orientierung folgt aus der vorgegebenen Reihenfolge $L,G$. `ambient_midpoint`, `contact_iff` und `timed_contact` beweisen die Gleichung und Eindeutigkeit auf der gesamten Vervollständigung. Für vorgegebenes $u I$ ist es ein linearer Cayley-Schritt. Welche Schrittweite gilt, hängt vom Zustand ab. Die Gleichung leitet die Wahl des Produktgesetzes $u I$ oder eine allgemeine unitäre Kopplung nicht her.

## Viererrahmen und Rest

Die Quaternionablesung im markierten Einlassrahmen besteht exakt aus den vier nächsten Slotamplituden. Für deren zurückgeschriebenen Rahmenanteil $w_n$ und den übrigen Zustand $e_n=z_n-w_n$ gelten nach `four_reads`, `frame_ledger` und `signed_correction`

$$
E(w_n)=H_n+H_{n+2}=N_{\mathrm{Zorn}}(\iota(q_n)),\qquad
E(x)=E(w_n)+E(e_n),
$$

$$
\sigma(w_n)=2a^2-E(w_n),\qquad
\sigma(z_n)=\sigma(w_n)-E(e_n).
$$

$\iota$ bezeichnet die Quaternioneneinbettung in die spaltoktonionische Zorn-Algebra. $\sigma$ ist die Form aus der Achsenspiegelung. Auf dem Rahmen hat sie Signatur $(+---)$. Ihr Wert auf dem ganzen Zustand enthält den vollständigen orthogonalen Rest, auch den Detektor und spätere Einlaufmoden. $\sigma$ und $\Delta_n$ sind verschiedene Größen. Keine der beiden Formeln identifiziert Raumzeitorte.

## Zeitliche Gegenprobe

Ein Puls der Amplitude $t$ treffe bei gleicher Ladung $r$ und gleichem Pilotwert $u$ einen Schritt früher oder später ein. Für die Plätze 0 und 1 beweist `exchange_loaded`, dass der zweite geladene Zustand genau die eindeutige Lösung des Einheitsschritts für den Einlassgenerator $[N_k,B_{12}]$ von `ClockGeometry.turn_from_cut` ist, für jeden Schnitt $k\ge 2$. Dieser Generator und $J$ wirken auf verschiedenen Ebenen. `spin_delay` weist auf den beiden Viererablesungen dieselbe Änderung als Linksmultiplikation mit der gelifteten Quaternioneneinheit $(0,1,0,0)$ und mit ihrem Zorn-Bild nach. Dabei wechselt $\sigma(w)$ von $t^2$ auf $-t^2$. Dies betrifft den Präparationsvergleich, keine Spininterpretation des Signals.

Für beliebige Plätze $j,j+1$ liefert die Beobachtung in Runde $j$ in beiden Fällen $H_j=t^2$ und $\Delta_j=0$. Das Stufenmoment ist einmal null, einmal $t^2$. Bei $ut=1$ ist in Runde $j+2$ die erste Reserve leer, die zweite trägt weiterhin die Amplitude $r$. Ab der jeweils erfolgten Entladung bleibt die geladene Mode leer. Für $r\ne0$ schließt `no_scalar_clock` somit jede Rekonstruktion dieser Reserveamplitude aus $H_j,\Delta_j$ allein aus, selbst bei bekanntem $j,r,u,t$ und fest gewähltem Boost.

Natürliche Einheit ist hier eine Anwendung von `Radiative.step` bei normiertem O6-Stufenabstand. Die absoluten Einheiten einer Laborzeit, einer Frequenz oder einer Energie folgen daraus nicht. Eine Nanosekunde kommt in keiner Voraussetzung vor.

## Wie lange kann der Rest unsichtbar bleiben?

`hidden_delay` gilt für jeden vorgegebenen Horizont $m$, bei $r\ne0$ und $ut=1$. Zwei Zustände mit identischer Ladung, identischem Pilotwert und einem Puls $t$ auf Platz $m+4$ bzw. $m+5$ haben in jeder Runde gleiches Gesamtgewicht. Ihre vollständigen Viererablesungen verschwinden beide von Runde $0$ bis einschließlich $m$. In Runde $m+1$ trägt die vierte Koordinate im ersten Fall $t$, im zweiten null. In Runde $m+6$ hat die geladene Mode den Wert null bzw. $r$.

`no_prefix_decoder` schließt daher für jedes $m$ jede Funktion aus, die bei beliebiger Pulsposition die Reserveamplitude in Runde $m+6$ aus der Gesamtenergie und der gesamten Folge der Viererablesungen bis einschließlich $m$ berechnet. Die unbekannte Pulsposition variiert mit dem Horizont. Es ist kein einzelnes Zustandspaar konstruiert, das für alle Zeiten ununterscheidbar bleibt. Auch die Stärke einer Störung bei festgehaltenem Anfangszustand wird damit nicht abgeschätzt.
