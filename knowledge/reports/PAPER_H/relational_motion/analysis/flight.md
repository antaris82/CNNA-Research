# Was sich auf den beiden Ausgängen bewegt

## Aussagegrenze und Anschluss an Ω

Im Modul `FreeFlight.lean` arbeiten wir mit dem benannten Ω-Energieträger aus dem Projektstand `6e926761` und dem ergänzenden Sechsarm-Entwurf. Der Operator ist eine feste Komposition der beiden Auslässe von `PHASE_III/Phase3_0212/CL104Outlet.lean` und der Umgebungsrotation aus `Interfaces/LocalGlobalBridge/Rootless_Global/G639HaarAmbientRotation.lean`. Entscheidend sind `SixArm.retained`, `SixArm.path`, `SixArm.scores` und `SixArm.native_two_forever`. Die erste dieser Aussagen verschiebt bereits gespeicherte Amplituden um genau ein Alter. Die dritte identifiziert zwei orthogonale Projektionsenergien.

Fixiere endlich viele verschiedene Altersplätze $j$ zu Beginn einer Beobachtung. Die Lean-Formeln gelten auch für Listen mit Wiederholungen, dann zählen sie mit Vielfachheiten. Bei physikalischer Bilanz sind Doppelzählungen auszuschließen. Verfolgt werden dieselben Einträge, keine später neu hinzukommenden. Mit $f_j,g_j$ als Plus- und Minusenergie beweisen `translated` und `transported`, dass beide Werte nach $n$ Schritten am Platz $j+n$ erhalten sind. Dies gilt für beliebigen weiteren Zulauf im betrachteten Vorwärtsschritt. Die Geschwindigkeit des Vorschubs ist Teil der gewählten Verschaltung.

**Welche Position?** Beide orthogonalen Auslesepakete am selben Altersplatz lassen sich mit $+(j+n)$ und $-(j+n)$ vergleichen. Diese Vorzeichen sind eine räumliche Interpretation der beiden Kanäle. Das Alter ist im Modell zunächst eine Bandkoordinate. Eine physikalische Distanz, die Entstehung der Achsen, gegenläufiger räumlicher Transport und eine Umrechnung in Sekunden oder Meter bleiben zu begründen. Zur Gegenkontrolle erhält man bei positivem Vorzeichen für beide Kanäle eine ganz andere Schwerpunktbewegung.

## Freier Transport und Ablesezeiten

Setze $A=\sum f_j$, $B=\sum g_j$, $E=A+B$, $J=A-B$, $M=\sum j(f_j-g_j)$, $H=\sum j(f_j+g_j)$ und $Q=\sum j^2(f_j+g_j)$. Die Sätze `band_values`, `drift`, `spread` und `drift_current` ergeben bei gemeinsamem Takt

$$
E_n=E,\qquad J_n=J,\qquad M_n=M+nJ,\qquad Q_n=Q+2nH+n^2E.
$$

Für $E>0$ ist die normierte Drift $v=J/E$ konstant. In Lean stehen die Gleichungen ohne Division. Unter gemeinsamer Ablesung bei beliebigen Schrittzahlen $n_k$ beträgt jede Änderung von $M$ genau $(n_{k+1}-n_k)J$. Eine Beschleunigung bezogen auf den Ableseindex $k$ kann allein von der zweiten Differenz der Zählfolge stammen. In der vorzeichenlosen Lesung gilt hingegen $H_n=H+nE$ und dieselbe Bewegung ergibt immer Drift eins (`unsigned_drift`).

Noch deutlicher ist `asynchronous` für einen Vergleich der beiden Kanäle bei verschiedenen Schrittzahlen $m,n$.

$$
M_{m,n}=M+mA-nB.
$$

Für $A=B>0$ gilt $J=0$ und $M_{m,n}/E=M/E+(m-n)/2$. Zwei verschieden laufende Uhren können damit eine Drift anzeigen, obwohl der gemeinsam bestimmte Strom exakt null ist. Ein solcher Vergleich wird aus zwei Zuständen gebildet. Ohne Synchronisationsregel ist er keine gleichzeitige Position. Die Interaktion der Kanäle wurde nicht verändert. Für eine tatsächliche Zeitdilatation müsste der Vergleich gleich definierter lokaler Uhrereignisse aus der Dynamik folgen.

## Das Problem der Breite

Das unnormierte Streuungsmaß $W_n=EQ_n-M_n^2$ entspricht bei positiver Energie der Varianz mal $E^2$. Für die vorzeichenbehaftete Ablesung gilt

$$
W_n=W_0+2n(EH-MJ)+n^2(E^2-J^2),\qquad E^2-J^2=4AB.
$$

Da $EH-MJ=2(A\sum jg_j+B\sum jf_j)\ge0$, folgt $W_n\ge W_0+4ABn^2$. Die Sätze heißen `cone`, `width_growth` und `ballistic_lower`. Mit der normierten Breite $\sigma_n$ bedeutet das

$$
\sigma_n^2\ge\sigma_0^2+(1-v^2)n^2.
$$

Für die nach zwei Schritten markierten ersten beiden Abgaben einer normierten Quelle mit leerem Zulauf und nativem Rotor beweist `native_spreading_coefficient` tatsächlich $4AB>0$. Der zeitartig aussehende Ausdruck $E^2-J^2$ ist hier zugleich der Koeffizient des quadratischen Auseinanderlaufens. Bei exakt einem besetzten Kanal bleibt die Breite konstant, die Drift hat Betrag eins. Bei zwei besetzten Kanälen gibt es in diesem Vergleich keine frei mitbewegte, beschränkt breite Gesamtstruktur. Ein ruhender Schwerpunkt ist zum Beispiel mit zwei auseinanderlaufenden Pulsen verträglich. Ob eine andere Ω-Kopplung eine Bindung hervorbringt, bleibt offen.

## Zusatzenergie und Trägheit

Die Hinzunahme eines weiteren, zuvor nicht gezählten und orthogonalen Pakets mit Energien $u,v_-$ ändert die Bilanz gemäß `marked_response` und `load_invariant`. Ein Energieeintrag in denselben besetzten Modus würde Interferenzterme verlangen. Die Formeln vergleichen Energiebestände. Die dynamische Erzeugung eines vorgegebenen Zusatzpakets ist eine eigene Aufgabe.

$$
E'=E+u+v_-,\qquad J'=J+u-v_-,\qquad
\frac{J'}{E'}-\frac JE=\frac{2(Bu-Av_-)}{EE'}.
$$

Für $A=B$ und eine feste Gesamtzufuhr $\delta$ liefern die Aufteilungen $(\delta,0)$, $(\delta/2,\delta/2)$ und $(0,\delta)$ die drei Driften $+\delta/(E+\delta)$, null und $-\delta/(E+\delta)$. Bei gleicher gerichteter Zufuhr reagiert ein größeres Anfangsbudget schwächer. Das ist eine trägheitsähnliche Eigenschaft der gewichteten Drift. Die freie Weiterbewegung und die Erhaltung des Stroms folgen für die gemeinsam verfolgten Komponenten. Die Herleitung einer Kraft oder einer trägen Masse aus der Bewegung einer gebundenen Struktur steht aus.

**Analytischer Zusatz.** Definiere zu Vergleichszwecken $D=E^2-J^2$. Es gilt

$$
D'-D=4(Bu+Av_-+uv_-).
$$

Sind beide Anfangskanäle besetzt, ändert jede positive orthogonal hinzugefügte Energie auch $D$. Interpretiert man versuchsweise $\sqrt D$ als Ruheenergie, dann wäre bei einseitiger Zufuhr aus dem Schwerpunktstillstand $D'=E^2+2E\delta$. Der als Bewegungsenergie deutbare Anteil betrüge

$$
E'-\sqrt{D'}=\frac{\delta^2}{E+\delta+\sqrt{E^2+2E\delta}}
\sim\frac{\delta^2}{2E}\qquad(\delta/E\to0).
$$

Damit ist die gesamte zugeführte Energie schon innerhalb dieser Vergleichsidentifikation nicht generell kinetisch. Für eine Änderung der Drift bei festem positivem $D$ muss eine Zunahme auf einer Seite mit einer Abnahme auf der anderen Seite einhergehen. Eine reziproke Umskalierung beider Energien wäre algebraisch geeignet. Ihre physikalische Realisierung und eine geeignete Richtung der Ablesung sind zusätzliche Beweispflichten.

## Kontrolle

28 öffentliche Sätze in `FreeFlight.lean` wurden mit Lean 4.35.0 kompiliert und mit `leanchecker` geprüft. Vier verwenden nur `Quot.sound`, alle weiteren höchstens `propext` und `Quot.sound`. Die Gegenrechnung `tests/flight.py` verwendet rationale Zahlen und prüft 19 683 Prädikate an 729 endlichen Paketen. Sie prüft die Momentenformeln, den asynchronen Vergleich und die Lastantwort. Die Projektionsidentifikation am Ω-Träger ist Aufgabe der Lean-Beweise.
