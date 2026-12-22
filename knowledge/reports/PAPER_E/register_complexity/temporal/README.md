# Paper E · Zeitliche Ereigniskorrelationen am binären Registerapparat

Diese unversiegelte Studie ergänzt CL-300. Sie lässt die dort geprüften zehn Module unverändert. Die Zeitfrage zerfällt in vier mathematisch verschiedene Beobachtungen.

| Index oder Größe | Herkunft | Aussage |
|---|---|---|
| $n$ und $j$ | Runde und Speicherposition in einer einzigen Präparation | Zwei Schreibvorgänge mit exaktem Altersabstand eins |
| $k$ | Position auf der binären Portbahn | Festgelegte Serie von Präparationen mit je zwei Kontakten |
| $D_{i,2}(k),D_{i,3}(k)$ | Anwendung der vorhandenen Zählregel auf die zwei Zuflüsse | Zuwachs früh oder spät und A oder B nach dem Anlauf |
| $h$ und Ortsmarken | Dauer und Ortskalibrierung der Messung | Bedingte Aussagen über Zeitintervalle und Kausaltypen |

Der Schritt von einer Präparation zur nächsten ist ein Protokoll. Die Speicherfortschreibung einer einzelnen Präparation liefert keine unbegrenzte Folge neuer Zuflüsse.

## 1. Was am tatsächlichen Operator hängt

Wir verwenden `apparatus` mit binärer Stelle, $f=1$, $c=-3/4$, $G=2c^2(1+c^4)=3033/2048$. Der Anker $p$ ist beliebig. Der native Port benutzt die vorhandene komplexe Struktur `ffFoilAdjacentJ`. `Realization.actual_port` kombiniert `port_native_chart_rebase` und `port_native_rotor` aus dem vorangehenden Modul `existing_complex/ExistingComplex.lean`. Der $k$-fach iterierte vollständige Antwortoperator der beiden Portprojektionen realisiert in dieser Karte

$$
z_k=x_k+i y_k=(-3/4+i\sqrt7/4)^k.
$$

Der komplexe Ausdruck ist eine Schreibweise für die bereits realisierte Drehung. Im Code liegen die Koordinaten in einem reellen Paar. Die Aussage erfordert keine Kommutation eines neuen globalen $J$ mit beiden Registern. Der Antwortoperator am Port und die geschützte Schreiboperation am vollständigen Apparat sind verschiedene Operatoren.

Wir setzen die gewonnenen Koordinaten als $a_k=x_k+y_k$, $b_k=x_k-y_k$ in `ffDRPSourceOnly` ein. Die Abbildung in diese Quellenfamilie gehört zur Kalibrierung. Ihre Normenergie ist $2G>0$. Für jeden Speicherhorizont nach vollständiger Abgabe gelten

$$
E_A=Ga_k^2,\quad E_B=Gb_k^2,\qquad
w_A=\frac12+x_ky_k,\quad w_B=\frac12-x_ky_k.
$$

Die einzigen möglichen neuen, vorzeichenbehafteten Zeilen sind $(c^3a_k,-c^3b_k)$ beim Schreiben mit Index 2 und $(-ca_k,cb_k)$ bei Index 3. Früh und spät bezeichnen die beiden Übergänge von Runde 2 nach 3 bzw. 3 nach 4. In der Norm gilt der Faktor zwei vor dem Quadrat einer Zeile. Aus `weighted_writes`, `splitQ_exact` und `input_binding` folgen für jeden Kanal, ohne Division durch ein möglicherweise dunkles Register,

$$
\frac{2 F_i(2)^2}{2G}=\frac{81}{337}\,w_i(k),\qquad
\frac{2 F_i(3)^2}{2G}=\frac{256}{337}\,w_i(k).
$$

Die Zahlen sind $c^4/(1+c^4)$ und $1/(1+c^4)$. Das Verhältnis ist durch die tatsächliche Dynamik bestimmt. [CausalRead.md](CausalRead.md) enthält den Beweisweg über die geschützten Einträge und die Aussage für beliebige Eingänge.

## 2. Wie weit reicht die Ableitung der Zählerzustände?

Pro Seite verwenden wir unverändert `countStep` aus `Phase3_0261.CL288NativeBinaryPhaseCounter`. Bei einem Zufluss $w$ zählt die Seite genau dann, wenn $r+w\ge1$. Der neue Rest ist $r+w-D$. Die Abbildung von normiertem Zeilenzufluss auf diesen Zähler und das Behalten des Restes zwischen den Präparationen sind ausdrücklich Voraussetzungen. `blank_to_empty` bindet die leere Anfangsbilanz an jede endliche Ablesung der anfangs leeren Register. Ein zusätzliches internes Guthaben oder ein physikalisches Rücksetzgesetz lässt sich daraus allein nicht bestimmen.

`fineRun` startet beidseits mit leerer Bilanz und verarbeitet beide Zuflüsse einzeln, stets mit dem zuvor berechneten Rest. `fine_history` beweist für jeden Horizont Gleichheit mit der Blockauswertung einschließlich des gesamten quadratischen Restpaares jedes Zählers. Hierfür sind $r<1$, $0\le w\le1$ und die Nichtnegativität der späten Abgabe wichtig. Der Beweis berücksichtigt Gleichheit an der Schwelle.

* Block $0$ gibt beidseits $1/2$. Es gibt keinen Zuwachs und die Reste werden $(1/2,1/2)$.
* Ab Block $1$ entsteht an genau einer der vier Stellen ein Zuwachs. Der Gesamtstand nach $N+1$ Präparationen beträgt $N$. Dazu wird kein Kennzeichen des späteren Kanals vorgegeben.
* An jeder inneren Teilzeit ist die Restsumme entweder $81/337$ oder $418/337$. An jeder positiven Blockgrenze ist sie eins. Das aufgelöste Ergebnis steht in [CausalSubstep.md](CausalSubstep.md).
* Die früher benutzten Viertelreste sind im ganzen Verlauf unerreichbar. Der Ausschluss einer späteren Doppelschwelle folgt aus dem exakten irrationalen Anteil der Präfixsumme und dem nativen Ausschluss einer positiven Rückkehr. [Seed.md](Seed.md) dokumentiert die Verallgemeinerung auf rationale Anfangsreste.

Es bleiben bei einer einzelnen festgehaltenen Präparation beide Register positiv möglich. Eine Wiederholung der gleichen symmetrischen Gewichte aus demselben Leerzustand kann die neue Aussage nicht ersetzen. Setzt man die Zähler vor jedem Block wieder auf null, liefert jeder echte Split $0<w_i<1$ zwei stille Zähler. Die fortlaufende Übertragung des Restes hat somit beobachtbare Konsequenzen.

## 3. Zwei Zeitpunkte machen eine zuvor verlorene Größe zugänglich

Hier steht $T_k$ für die Summe von `ModeClock.compareRate` auf den beiden **vorzeichenbehafteten** Zeilen einer Präparation, $D_k=E_A-E_B$ für den Energiekontrast. Die Größe $D_k$ ist in diesem Abschnitt kein binärer Impuls. `PacketTime.no_rate_decoder` schließt jede Rekonstruktion des Vorzeichens von $T$ aus der vollständigen quadratischen Geschichte eines einzelnen, beliebig präparierten Apparats aus. Die Eingänge $(a,b)$ und $(a,-b)$ führen zur selben Intensitätsgeschichte bei entgegengesetztem $T$.

Für die kalibrierte Bahn ergibt `PhaseRead.clock_quadratures` genau

$$
D_k=2G\,\Im z_{2k},\qquad T_k=-G\,\Re z_{2k}.
$$

Damit sind der normierte Kontrast und die normierte Zeitantwort die beiden Komponenten des doppelten Phasenwinkels. Seien $C_\ell+i S_\ell=z_{2\ell}$. Für beliebige Speicherhorizonte der beiden Läufe gilt

$$
D_{k+\ell}=C_\ell D_k-2 S_\ell T_k .
$$

Für **jeden positiven ganzzahligen Abstand** $\ell$ ist $2S_\ell\ne0$ durch `observable_lag`. `two_time_recovery` zeigt, dass die Gleichung für einen vorgelegten Wert genau dann erfüllt ist, wenn dieser die Zeitantwort $T_k$ ist. Der Satz formuliert Eindeutigkeit multiplikativ, ohne eine Totaldivision auf konstruktiven reellen Zahlen zu benötigen. Für $\ell=1$ folgt aus `TwoScales.one_lag`

$$
\boxed{8D_{k+1}-D_k=6\sqrt7\,T_k.}
$$

Bei $k=0$ ist $D_0=0$ und $T_0=-G$. Der nächste Kontrast beträgt $-3\sqrt7 G/4$. Die zweite Auslesung liefert gerade die zuvor fehlende Vorzeicheninformation. Zwei spätere Speicherablesungen desselben fertig geschriebenen Laufs haben dagegen identischen Kontrast. Bei unbekannter Phasenorientierung oder unbekanntem Versatz ist die Eindeutigkeit so nicht gegeben. Für große Abstände kann $|S_\ell|$ beliebig klein werden. Eindeutigkeit ist daher keine gleichmäßige Stabilitätsaussage bei Messfehlern.

## 4. Welche der früheren Zeitbegriffe gehen ein?

**Kohärente Phase und Abgabe.** Die native Zweischrittrotation aus `Phase3_0212.CL104TwoTick` hat Komponenten $(A,\beta)$. `same_rotor` und `binary_channels` beweisen $z_2=(A,\beta)=(1/8,-3\sqrt7/8)$. Die wiederholte Projektion auf die Basis liefert nach `cl104_projected_powers` den Amplitudenfaktor $A^n$. Die zugehörige Einzelschritt-Überlebensgröße ist $R=A^2$. Für die beiden hier beobachteten Größen bindet `survival_from_clock` exakt

$$
T_1^2=G^2R,\qquad D_1^2=(2G)^2(1-R),\qquad R=1/64.
$$

Es handelt sich um dieselben Koeffizienten verschiedener Auswertungen. Fortgesetzte Projektion zwischen Zweierschritten ändert die Bahn. Insbesondere wäre es falsch, die Phasenfolge für die obigen Korrelationen nach jedem Zweierschritt zu projizieren. Auch $R=1/64$ und der frühe Schreibanteil $81/337$ bezeichnen verschiedene Größen.

In der Familie wachsender Stelligkeit $P$ beweist das Vergleichsmodul `CONTINUUM_RESEARCH/MATHLIB_BRIDGE/FoilCandidate/FoilChordClock.lean` mit `chord_scaled` und `actual_chord_clock_limit` die schnelle kohärente Skala $P\,|z^2-1|\to4$. `CommonReferenceClock.lean` vergleicht relative Phasen auf einer gemeinsamen Abtastung. Im nativen Code gilt nach `Phase3_0250.CL160NativeSamplingMoment.native_scaled_emission_limit` (Modul und Satzname) $P^2(1-R_P)\to16$. `CL160NativeOutletLimit.fast_register_limit` ergibt im Fenster $N=P$ verschwindende kumulierte Abgabe an beide Ausgänge. Die langsame Skala ist $P^2$. Für $N/P^2\to t$ folgt reell durch Logarithmieren $1-R_P^N\to1-e^{-16t}$. Diese Grenzbetrachtung gilt für variierende Stelligkeit und das Auslassmodell. Sie liefert keine Sekunden pro Block des festen binären Apparats.

**Zwei Nullkomponenten und Eigenzeitvergleich.** Die beiden Energieeinträge sind die Summen der bereits vorhandenen Antworten `ahead` und `behind` aus Paper H. Da die zwei geschriebenen Zeilen kollinear sind, verschwindet das Streumaß von `PacketClock` und $T^2=E_AE_B$. Die positive Orientierung ist eine eigene Voraussetzung für die vorhandene Boost-Realisierung. [TimeReview.md](TimeReview.md) erklärt die vollständige Rechnung, den Vorzeichenverlust und die Stempelmenge der beiden Speicherzeilen.

**Zeitartig, lichtartig, raumartig.** Auf der gespeicherten Bahn lässt sich der Schreibversatz über beliebige Nachläufe hinweg aus der Höhenänderung zurückgewinnen. Der Baumdefekt aus R237 ist zwischen den verschiedenen Registerästen negativ und entlang eines Asts null. Die Speicheruhr aus `MemoryDuration` hat nach Wahl einer positiven Taktdauer $h$ für dieselbe verfolgte Zeile zwischen Speicherständen im Abstand $m$ das boostinvariante Quadrat $(mh)^2$. Bei freier Zeilenpaarung kommen für $m\ge1$ die Werte $((m-1)h)^2$ und $((m+1)h)^2$ hinzu. Der vollständige Zustand trägt zwei Altersstempel. Bei zusätzlich vorgegebenen transversalen Ortsmarken entscheidet im `ResponseCone` die Differenz $(mh)^2-L_\perp^2$ über die drei Vorzeichen. Bei Null ist noch zwischen identischem Ereignis und einem nichttrivialen Nullabstand zu unterscheiden. Aus dem Baumdefekt folgt keine solche räumliche Laborkalibrierung.

## 5. Zeitliche Korrelationen und Experimentschnittstelle

[Analysis.md](Analysis.md) leitet die exakten Fensterbilanzen, die Klassifikation rationaler Starts, die zeitlichen Grenzhäufigkeiten und die Aufteilung in frühe und späte Zuwächse her. Die endlichen Aussagen sind bis zu den dort genannten Sätzen in Lean geprüft. Die Gleichverteilungsargumente und Grenzintegrale sind separate analytische Ergebnisse. [numerics.log](evidence/numerics.log) enthält die Gegenrechnung für 2048 aktive Blöcke nach dem stillen Anlauf.

Ein Zuwachs ist eine im Modell definierte Schwellenauswertung. Für die Detektionsdaten von [Guerreiro et al.](https://arxiv.org/abs/1204.1712), insbesondere Tabelle I und die Zeitfenster zu den Abbildungen 4–7, fehlen die gemeinsame Erzeugung des Triggerereignisses, die Verbindung von Trigger und Präparationsindex, eine physikalische Detektor- und Rücksetzregel sowie räumliche und zeitliche Kalibrierung. Eine ausgerufene Übereinstimmung der Mehrfachdetektionen oder eine Herleitung eines individuellen Photonenereignisses wäre unbegründet.

[HANDOFF.md](HANDOFF.md) enthält Aufgaben, Modulreihenfolge, Belegstatus und Wiederholungsanleitung.
