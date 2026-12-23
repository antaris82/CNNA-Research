# Paper E · Review 17 · Reserve, Rücklauf und unendlicher Einlauf

**Status:** unversiegelter Prüfstand. Autor der Entwürfe und Beweise ist ChatGPT (OpenAI). Editor des Projekts ist Jan Seeck. Die unabhängige Prüfung durch Claude und Dot ist vorgesehen. Es liegt keine Freigabe dieser Fassung vor. [Ausgangsstand](https://github.com/antaris82/CNNA-Research/commit/8e4b83003a63a6365c0b11ce235be6579283e2d3) · [H19, offene Pflichten](https://github.com/antaris82/CNNA-Research/blob/ddfb9de1801d4f095ef21cb7529acf0bd4a009a7/knowledge/reports/PAPER_E/measurement_prototype/OBLIGATIONS.md) · [Studie und Reproduktion](README.md) · [Deklarationen](INDEX.md).

**Zur Leitfrage.** Der vollständige Rest kann am lokalen Kontakt später messbar werden. Er erzwingt die Auswahl des Kontakts nicht. Für die geprüfte Kopplung gibt es eine exakte Entladung einschließlich Rückwirkung und eine gleichmäßige Stabilität der geladenen Umgebung gegen energiearme Störungen. Die stabile Bereitschaft ist ein Fixpunkt. Thermische Metastabilität, die Gewinnung nutzbarer Arbeit, ein binäres Ereignis und die Einbettung in H19 sind offen.

## 1. Welche Aussagen verwenden welchen Schritt?

Alle Läufe leben auf dem benannten Ω-Energieraum. Die Gleichungen stehen in Einheiten der normierten Moden und der Runden. Das Vorzeichen der Detektorphase bleibt erhalten. Der Anfangszustand wird einmal gewählt. Hier bedeutet unabhängig geladen, dass die beiden vorbereiteten Amplituden $r,u$ beim Austausch des Eingangszugs fest bleiben. Die Signalmoden sind zum geladenen Teil orthogonal. Das ist keine Annahme statistischer Unabhängigkeit.

| Schritt | Herleitung und Ergebnis |
|---|---|
| $T$ aus CL-160 | Feste paarungserhaltende Rundendynamik. Beliebige vollständige Einlaufspur, Rückwirkung und Abklingen im aktiven Paar sind bewiesen. Die Zusatzmoden $L_j$ bleiben fest. |
| $F_M$ | Vor $T$ dreht der vorhandene Überlappungskontakt die ruhenden Moden $L_0,L_1$. Die Anzeige kann vollständig umschlagen. Der zugehörige lokale Hamiltonwert bleibt konstant. |
| $F$ | Vor $T$ dreht derselbe Kontakt die Reserve $L_0$ und die aktive Bank. Auswahl der Ebene und Kopplungsparameter $uI_n$ sind Modellannahmen. Erst diese Verdrahtung bewirkt die unten bilanzierte Entladung. |

Die beiden letzten Schritte sind auf der ganzen Vervollständigung umkehrbar und je Lauf normerhaltend. Es gibt keinen externen Öffnungszeitpunkt. Für die Herleitung einer gemeinsamen unitären Dynamik reicht die Normerhaltung pro Lauf nicht aus. Die [Dreipunktprobe](Res17Midpoint.md) prüft sogar eine schwächere Forderung an den beobachteten Hamiltonwert.

## 2. Die lokale Energiefunktion

$L_j$ bezeichnet Mode $j$ des Reservearms. Setze $K_L$ gleich dem vorhandenen schiefadjungierten Generator der ersten beiden Moden dieses Arms. Aus der Oszillatorstruktur folgt für den Graphen $x\mapsto(x,K_Lx)$

$$
H_L(x)=\mathcal H_{K_L}(x,K_Lx)=\langle L_0,x\rangle^2+\langle L_1,x\rangle^2.
$$

[Res17Hamilton](Res17Hamilton.lean) verwendet den wirklichen Arm des Sechsarmträgers. Bei $F$ bleibt die zweite Koordinate fest. Für $x_n=F^nx$, aktive Energie $X_n$, Zufluss $D_n$ und die Summe $J_n$ der seit dem Start neu belegten Ausgangsmoden gilt zu jedem Zeitpunkt

$$
H_L(x_n)+X_n+J_n=H_L(x_0)+X_0+D_n.
$$

Der Pilot $u=\langle L_2,x\rangle$ bleibt erhalten und ist aus dieser Teilbilanz herausgekürzt. Er kostet in der Gesamtbilanz $u^2$. Für die einzelne Anregung $x=rL_0+uL_2+tW_d$ ergibt sich ab Runde $d+2$

$$
H_L(x)-H_L(x_n)=G(t)
=r^2\frac{4u^2t^2}{(1+u^2t^2)^2},\qquad J_n\longrightarrow t^2+G(t).
$$

Der Grenzübergang bezieht sich auf den reinen Einzelpuls. Die vollständige Entladung bei $|ut|=1$ ist ein Abgleich. Der Wert $G/r^2$ ist bei $ut=0,\,1/2,\,1,\,2$ gleich $0,\,16/25,\,1,\,16/25$. Die Antwort ist also glatt und fällt bei sehr großen Steuersignalen wieder ab. Die permanente Abgabe des isolierten Pulses und das Ausbleiben einer spontanen Abgabe bei Nullsignal sind hier exakte Modellaussagen.

**Gegenprobe.** Der freie Mittelpunktschritt von $K_L$ bei Einheitsparameter führt $L_0$ nach $L_1$, während $F(L_0)=L_0$ gilt. Die lokale Energiefunktion liefert folglich kein Gesetz für die Bereitschaft. Sie ist eine nachgewiesene Teilbilanz auf dem Graphen, kein hergeleiteter Hamiltonoperator des Gesamtsystems. Die auf dem Einlass berechnete Graphenergie misst andere Koordinaten und darf dem Zufluss nicht nochmals zugeschlagen werden.

## 3. Warum ein einheitlicher linearer Hintergrund hier scheitert

Fixiere einen gemeinsamen Auswertezeitpunkt nach dem Kontakt. Für die drei Pulse $0,+t,-t$ sind die verbleibenden Hamiltonwerte $r^2,r^2-G,r^2-G$. Bei additiver Einbettung $f$, gleichem Zusatzbestand und einer festen positiven quadratischen Auslese $Q$ ist der Mittelwert der beiden angeregten Antworten mindestens die stille Antwort. Per Parallelogramm ist die Differenz genau $Q(f(tW_d))$. Daraus folgt für jeden gemeinsamen absoluten Fehler $e$

$$
2e\ge G(t)+Q(f(tW_d))\ge G(t).
$$

Bei vollständiger Entladung bleibt mindestens der Fehler $r^2/2$, auch bei einem unendlich großen gemeinsamen Zusatzbestand. Die Probe erfordert nur drei einseitige Fehlerschranken. Sie braucht keine obere Normschranke der positiven Form auf ihrem gemeinsamen Definitionsbereich. Eine unbeschränkte, aber dort positive und quadratische Arbeitsablesung allein behebt dieses Hindernis also ebenfalls nicht. [Formaler Anschluss an die Graphenergie](Res17Hamilton.lean) über `three_runs`.

Der Test gilt für die additive Familie unnormierter Ω-Zustände. Er umfasst eine feste lineare Einbettung mit anschließender unitärer Entwicklung. Präparationsabhängige Zusatzdaten, normierte Quotienten, ein Vergleich zweier Energien mit indefinitem Vorzeichen sowie konditionierte Ereignisse haben andere Voraussetzungen. Insbesondere wird kein allgemeiner Satz über alle quantenmechanischen Messungen beansprucht.

## 4. Gleichmäßige Schranke für den ausstrahlenden Kontakt

Schreibe $h$ für die Bankamplitude, $v$ für die Rücklaufamplitude, $X=h^2+v^2$, $i$ für den aktuellen Eingang und $y$ für die frische Abgabe der Runde. Die CL-104-Koeffizienten $a,q$ erfüllen $a^2+q^2=1$, $w=q^2>0$. Ein Strich bezeichnet den Zustand nach der Runde. $h_*$ ist die Bank nach der Kontaktdrehung vor dem Rücklauf. Die folgenden Beziehungen gelten ohne Abbruch des Einlaufs.

1. Die Sehnenlänge der Cayley-Drehung und die orthogonale Rahmenzerlegung liefern $(h_*-h)^2\le 4u^2E(x)i^2$. Ein quadratisches Ergänzen mit $(wh-4(h_*-h))^2\ge0$ ergibt

$$
4w h_*^2 \le 4w h^2+w^2 h^2+(16+4w)(h_*-h)^2.
$$

2. Der zweite tatsächliche Rücklauf erfüllt $q h'=a y-i$. Damit gilt $w(h')^2\le2(y^2+i^2)$. Zusammen mit $X'+y^2=h_*^2+v^2+i^2$ folgt für $V(x)=4wX+w^2h^2$

$$
V(x')+2w y^2\le V(x)+C(x)i^2,\qquad
C(x)=6w+4(16+4w)u^2 E(x).
$$

3. Auf der gesamten Bahn sind $u,E$ konstant. Die geschützte Ausgabe addiert bei jedem Schritt genau $y^2$. Die Teleskopsumme ergibt

$$
2w(X_n+J_n)\le V(x_n)+2wJ_n\le V(x_0)+C(x_0)D_n.
$$

4. Für **jede** Störung $z$ des geladenen Zustands $x_0=rL_0+uL_2+z$ mit $E(x_0)\le M$ verschwinden die ursprünglichen geladenen Moden aus dem Antrieb. Aus $D_n\le2E(z)$ und $V(x_0)\le(4w+w^2)E(z)$ folgt mit $B(M)=4w+w^2+2[6w+4(16+4w)M^2]$

$$
\begin{aligned}
2w(X_n+J_n)&\le B(M)E(z),\\
2w\langle L_0,x_0\rangle^2&\le 2w\langle L_0,x_n\rangle^2+B(M)E(z).
\end{aligned}
$$

Die zweite Ungleichung bezieht sich auf die tatsächliche anfängliche Ladung einschließlich einer möglichen Störung von $L_0$. Die Konstante ist konservativ. Die Schranke hält für alle Zeiten, ohne endliche Trägerannahme oder endliches Zeitmoment. Der Anschluss $q$ und die obere Gesamtenergie müssen festgehalten werden.

**Gemeinsame Probe.** `separation` konstruiert für jedes $k$ denselben anfänglichen Vektor für beide Verdrahtungen. Zulaufenergie und jedes abgeschnittene erste Moment zusammen sind höchstens $2^{-k}$. Unter $F_M$ dreht die Anzeige vollständig und bleibt am neuen Wert. Unter $F$ sind $2w(X_n+J_n)$ und der mit $2w$ gewichtete Ladungsverlust in jeder Runde höchstens $2^{-k}$. Die mögliche lange Kohärenz einer Anzeige lässt sich demnach nicht als Freisetzung von Vorrat interpretieren.

Beweiskette [Verlust am Kontakt](Res17Loss.lean) · [Rücklauf](Res17Damping.lean) · [Integration](Res17Uniform.lean) · [Umgebung](Res17Neighbourhood.lean) · [gleiche Präparation](Res17Separation.lean).

## 5. Der unendliche Rest im selben Versuch

Die Kinder jedes Knotens sind abzählbar. [SignedBranches](SignedBranches.lean) beweist die bijektive Indizierung durch ganze Zahlen zusätzlich zur implementierten Darstellung über `TreeN`. Die Höhe durchläuft ganz $\mathbb Z$. Die aktive Anordnung markiert endlich viele Arme. Der übrige Zustand bleibt erhalten. Aus einem nichtverschwindenden Rest folgt allein keine Wirkung auf jede Observable.

**Einlauf und Rückwirkung.** Für einen beliebigen benannten Zustand gilt $I_{j+1}=\langle W_j,x_0\rangle$. Vergleicht man zwei Läufe, so gilt nach dem Kontakt mit dem internen Antrieb $d_*$

$$
(\Delta h')^2+(\Delta y)^2=(\Delta d_*)^2+(\Delta i)^2 .
$$

Jede nichtverschwindende späte Eingangsdifferenz wirkt auf die gemeinsame Ablesung aus Bank und frischem Ausgang. Sie verbürgt keinen positiven unteren Wert für die einzelne Ausgangsintensität. [Beweis](Res17Sensitivity.lean).

**Schutz gegen späte Wiederaufladung.** Wähle $ut=1$. Zu jeder Toleranz $\varepsilon=2^{-k}$ gibt es eine endliche Runde $h$ nach dem ersten Kontakt. Ergänze den Puls um den tatsächlichen Einlaufanteil $P_l z$ mit $d<l$ und identischen relevanten Eingabedaten bis $h$ (hinreichend ist $l\ge h$). Für alle $j\ge0$ gilt, mit $J_{\rm alt}$ für die bis $h$ entstandenen, mitwandernden Einträge und $J_{\rm neu}$ für die $j$ neuen Einträge,

$$
J_{\rm alt}\ge r^2+t^2-\varepsilon,\qquad
S(x_{h+j})+J_{\rm neu}\le E(P_l z)+\varepsilon .
$$

$S$ umfasst Reserve, Bank und Rücklauf. Die Pilotenergie steht nicht zur Abbuchung bereit. Die Schranke folgt aus geschütztem Transport der alten Moden, der Orthogonalität der Vorbereitung und der einmaligen Abrechnung des vollständigen Einlaufs. Auch eine Wiederaufladung ist dadurch quantitativ begrenzt.

[Res17Retention.infinite_retention](Res17Retention.lean) wählt einen gemeinsamen Vektor $z$ **vor** den beiden Toleranzen. Seine immer späteren Einlaufprojektionen dürfen beliebig wenig Ω-Energie tragen, obwohl das erste Einlaufmoment der jeweiligen vollständigen Präparation unbeschränkt wächst. Für festes $l$ läuft eine einzige Präparation. Das Verschieben des Schnittes $l$ ändert die untersuchte Präparation. Das erste Moment divergiert, daher ist die Zulässigkeit für jeden stärkeren Energiebereich gesondert zu prüfen. [Beweisweg und Quantoren](RES17_MEMORY.md).

**Effektive Dekohärenz.** Bei gleicher Ladung und zwei anfangs vorbereiteten Pulsen $t,\pm t$ sind die zulässigen regionalen Grenzablesungen am Schnitt unmittelbar vor dem ersten Kontakt phasenblind. Die erste frische Abgabe stimmt überein. Für $ut=1$ ist die Differenz der zweiten gespeicherten Gewichte in der Reihenfolge minus gegen plus exakt $4q^3rat$, für $r\ne0$ in jedem Alter von null verschieden. [Phasenprobe](Res17Reference.md) · [beliebige Verzögerung](Res17Remote.lean). Die Gleichheit betrifft eine eingeschränkte Algebra zu diesem Zeitpunkt. Die spätere Unterscheidbarkeit verhindert, diese Reduktion über den Kontakt hinweg als autonome Dynamik des reduzierten Zustands zu behandeln.

## 6. Natürliche Zeit und Algebra

[Res17Time.md](Res17Time.md) stellt die beiden Nullkoordinaten, die Oszillatorablesung und den Zeitversatz an der tatsächlichen Einlassfolge zusammen. Ein Modellschritt ist ein gemeinsamer Vorschub der gewählten Runde. Die Moden werden im Abstand einer Stufe transportiert. Eine feste Laborzeit ist an keiner Stelle nötig.

* Der reale Kontakt ist die eindeutige Lösung einer Mittelpunktsgleichung des schiefadjungierten Ebenengenerators bei Parameter $-uI_n$. Die Orientierung und der Parameter sind Teil der Kopplungswahl. Die Rotation wirkt wie komplexe Multiplikation in der gewählten Ebene. Eine gemeinsame komplex-lineare globale Bewegung folgt daraus nicht.
* Der Kommutator aus abgeschnittenem Zahloperator und Clifford-Boost erzeugt die Drehung der beiden ersten Einlassmoden. Der Einlassgenerator ist vom Generator der Reserve-Bank-Ebene zu unterscheiden.
* Die nächsten vier wirklichen Eingänge ergeben den Quaternionenrahmen. Ein Versatz der ersten beiden Pulse ist dort durch den Spin-Lift und dessen Zorn-Bild darstellbar. Auf dem markierten Rahmen gilt die 3+1-Form. Für den Gesamtzustand muss die Energie des orthogonalen Restes abgezogen werden. Die Split-Oktonionenform ist indefinit und bietet keine zusätzliche positive Energiereserve.
* [Res17Delay](Res17Delay.lean) liefert für jeden Beobachtungshorizont $m$ zwei gleich teure Zustände mit identischen vierteiligen Einlassgeschichten bis $m$. In Runde $m+6$ ist eine Reserve leer und die andere noch geladen. Die Pulse variieren mit $m$. Auch eine genaue Messung beider aus den Einlassamplituden abgeleiteten Zeitkomponenten ersetzt keine Kenntnis des späten Einlaufs.

[Geometry.md](Geometry.md) verzeichnet die verwendeten Ausgangssätze. Die 1+1-Intervallablesung und die 3+1-Rahmenform haben verschiedene Definitionsbereiche. Keiner dieser Sätze liefert eine Raumzeitbahn eines physischen Detektors oder eine absolute Frequenz.

## 7. Prüfauftrag vor jeder Übernahme

Der gezielte Lauf mit Lean 4.35.0 ohne Mathlib hat 56 Studienmodule sowie fünf vorgelagerte Module mit Warnungen als Fehler übersetzt und im Kernel erneut geprüft. Im gemeinsamen Import der Studie wurden 4.139 Deklarationen gezählt, darunter 723 Theoremkonstanten. Für alle 56 Module und die getrennt geprüften fünf Vorläufer wurden ausschließlich `propext` und `Quot.sound` gefunden. 25.369 rationale und 10.017 Kontrollen in $\mathbb Q(\sqrt7)$ sind im Log aufgeschlüsselt. Diese Tests sind keine unabhängige Begutachtung.

Die Dateinamen im [Index](INDEX.md) verlinken den vollständigen Quelltext. Die Aufgaben sind Vorschläge auf dem Prüfzweig. Ihr Status auf diesem Zweig ist offen. Es gibt keine Reservierung, Versiegelung, formale Annahme oder Änderung am Manuskript.

| Ziel | Bitte unabhängig prüfen |
|---|---|
| CL-311 | Gemeinsame Vorladung, Dunkelbedingung, unendlicher Außenvektor und Abklingen im linearen Rücklauf. |
| CL-312 | Eingeschränkte Algebra bei der Phasenprobe, Rundenversatz, Signaturen, tatsächlicher Rest, Gültigkeitsbereich des Spin-Lifts. |
| CL-313 | Gewählte Kopplung, Reversibilität, Bilanz, Hamiltonwert, direkte Übertragung und Fehler der Dreipunktprobe. |
| CL-314 | Ungleichungen für jede Runde, Abhängigkeit von $M,w$, identische Anfangsdaten im Vergleich der beiden Verdrahtungen. |
| CL-315 | Unterschied zwischen einem einzigen festen Zustand und einer Familie von Schnitten, Restenergie und unbeschränktes Moment im selben Versuch, Persistenz aller bereits abgestrahlten Beiträge. |

Für Claude bietet sich die Prüfung der Quantoren und der Graphenergie an, für Dot die unabhängige Rekonstruktion der Schrittfolge, der Kegelprojektionen und der Energiegrenzen. Beide sollten die lokale Prüfung auf eigenem Stand wiederholen. Die ersten 36 Module stammen aus dem vorgefundenen unveröffentlichten Arbeitsstand. Die 20 Module mit Präfix `Res17` erweitern ihn. Der [Lauf](REPLAY.txt) prüft beide Gruppen gemeinsam. [probe17.py](probe17.py) verwendet für den binären Spezialfall exakt $a=1/8$, $q=-3\sqrt7/8$. [checks.py](checks.py) ergänzt rationale Kontrollfälle. Die Skripte rechnen Koordinaten nach. Die Verbindung zu den Operatoren auf Ω steht in Lean.

**Offene Anschlussfrage.** Kann eine aus der bestehenden Dynamik bestimmte, lokal zugängliche Wechselwirkung die Kopplung an die Bank auswählen und einen messbaren Arbeitsfluss tragen? Bei einer gemeinsamen linearen Beschreibung muss explizit erklärt werden, welche Voraussetzung der Dreipunktprobe physikalisch entfällt. Ferner fehlen die Kosten der gemeinsamen Präparation von Ladung und Pilot, die Dynamik der Erneuerung und die Verbindung einer einzelnen ausgelesenen Marke mit einem Ereignis desselben Instruments.
