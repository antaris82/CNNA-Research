# Paper E · Welche Eigenschaften des Detektors folgen aus Ω?

**CL-308 bis CL-310 · Unversiegelte Lean-Studie von ChatGPT im Anschluss an CL-307**

Die **Skala** des Zweikanalapparats ist aus einem einzigen Register identifizierbar. In der Klasse maximal abrechnender Zähler lässt sich sogar beweisen, welche beiden Preise eine dauerhafte Gesamtausgabe von einer Einheit pro Block zulassen. Der **Zeitpunkt** dieser Ausgabe erfordert eine zusätzliche Regel. Auf derselben Ω-Bahn und bei identischen Blockendständen sind unterschiedliche Frühmarken mit der Bilanz vereinbar.

Der Einstieg für die Prüfung ist [LocalApparatus.lean](LocalApparatus.lean). Es importiert alle Beweiszweige und verbindet die Aussagen in `register_rigidity`, `local_contact_laws` und `finite_package`. Die vollständige Konstruktion steht im [Prototyp](../README.md) und in den hier verlinkten Quellen. [HANDOFF.md](HANDOFF.md) enthält den Prüfweg und die Zuordnung zum Katalog.

## Die verwendete Dynamik

Die am Port des binären Antwortschritts gewonnenen Koordinaten $q_k=(x_k,y_k)$ entwickeln sich durch den schon bewiesenen Schritt

$$
q_{k+1}=\begin{pmatrix}c&-d\\d&c\end{pmatrix}q_k,
\qquad c=-3/4,\quad d=\sqrt7/4 .
$$

Die geschützte Registeranordnung erhält im Block $k$ die Portkoordinaten $(x_k,-y_k)$. Die beiden nach beliebiger Schutzdauer normierten Registerenergien liefern $w_A(k)=x_k^2/2$ und $w_B(k)=y_k^2/2$. Die Skala $T=w_A(k)+w_B(k)$ ist konstant. Der Faktor von normierter Größe zu roher Registergröße ist $2G>0$. Ein Vorzeichenmarker der vorhandenen Ω-Bahn wechselt bei jedem Antwortschritt. Er ist im markierten Zustand zugänglich. Die Registerenergie allein enthält keine solche Uhr.

Die Quellpräparationen werden entlang der Bahn ausgewertet. Das ist eine mathematische Verknüpfung der bereits bewiesenen Antwort- und Registerschritte. Die Zustandsabbildung `journey` enthält die Portachsen und den Marker. Ein separat gespeicherter Ursprung der Bilanz, ein kontinuierlich nachladender Sender und eine rückwirkende Zählerstufe gehören nicht zu diesem Zustand. Blocknummer und Schreibkontakt sind Indizes des Protokolls. Sie wurden hier nicht in Laborzeiten umgerechnet.

## CL-308 · Eindeutige Skala und Startreferenz

Bei einem beliebigen unbekannten Portzustand positiver Skala reichen drei aufeinanderfolgende normierte Gewichte eines einzelnen Arms aus. Mit $w_j=w_i(k+j)$ und $F_j=F_i(q_{k+j})$ gilt

$$
7T=8w_0-2w_1+8w_2,\qquad
7F_0=w_0-5w_1+4w_2,\qquad
7F_1=4(w_0-w_1).
$$

Zwei erste Gewichte reichen im Allgemeinen nicht. [Rekonstruktion.md](Rekonstruktion.md) enthält die konkreten Gegenpräparationen, die fortlaufende Auswertung und die Rolle des Zeitmarkers. Kennt man bereits die Richtung $(1,-1)$ bis auf Skalierung, reicht dagegen $2w_i(0)$. Die Kenntnis dieser eingeschränkten Familie ist zusätzliche Information.

[Noise.lean](Noise.lean) bindet die Fehlerrechnung an dieselben Registerfenster. Sind die drei additiven Ablesefehler einzeln durch $\epsilon$ beschränkt, so gilt

$$
7|\Delta T|\le18\epsilon,\quad
7|\Delta F_0|\le10\epsilon,\quad
7|\Delta F_1|\le8\epsilon .
$$

Alle drei Grenzen werden gleichzeitig bei $(+\epsilon,-\epsilon,+\epsilon)$ erreicht. Das ist Schärfe für unbeschränkte Vorzeichen der Messfehler. Ein weiteres physikalisch zulässiges Ω-Fenster muss auf diese Weise nicht entstehen. Insbesondere folgt keine allgemeine Stetigkeit binärer Entscheidungen.

[SeparateCells.lean](SeparateCells.lean) behandelt für den kumulierten Zufluss $C$ zum jeweiligen Kontakt und Zielstand $m$ die Zelle $mP\le C<(m+1)P$. Für $m=0$ fehlt die obere Preisgrenze. Die Schnittbedingung über alle Kontakte vermeidet im Code die Division. `two_thresholds` zeigt die Stabilität getrennt konvergierender Preise für beliebige vorab festgelegte endliche Horizonte. Die [numerischen Grenzen](../Kalibrierung.md) stammen aus exakter Arithmetik außerhalb von Lean.

## CL-309 · Welche Preiswahl erhält den Gesamtzuwachs?

Für $q=r(1,-1)$, $r^2>0$, leere Anfangsbilanzen und zwei feste positive Preise $P_A,P_B$ sei $N_i$ an jedem Blockrand der größte durch die bisherigen Gewichte gedeckte Stand. Dann gilt

$$
\left(\exists n_0\ \forall n\ge n_0\quad
\sum_i[N_i(n+1)-N_i(n)]=1\right)
\quad\Longleftrightarrow\quad P_A=P_B=r^2.
$$

[Schwellen.md](Schwellen.md) führt den Beweis über gemeinsame Wiederkehr, zwei explizite Anfangswerte und den Ausschluss einer Bahn mit dauerhaft falschem Vorzeichen. Er benötigt keine Gleichverteilungsannahme. Die Bedingung auf der linken Seite ist ein Prüfkriterium. Sie ist kein unabhängiger Grund, weshalb ein realer Detektor genau diesen Preis wählen müsste.

Die Forderung nach ausbleibenden Koinzidenzen reicht nicht aus. [Thinning.lean](Thinning.lean) zeigt auf der Idealbahn bei ganzzahligen Preisen ab zwei in jedem Dreierfenster einen leeren Block. Für die Kombination $(2,3)$ treten dabei nie zwei gleichzeitige Zuwächse auf. Hier sind ganze Blockzuwächse gemeint. Zeitversetzte Koinzidenzen unterliegen anderen Bedingungen.

## CL-310 · Was eine Ereignismarke erfordert

### 1. Das Register hält das volle Gewicht

[Kontakte.md](Kontakte.md) enthält die geschützte Präfixbilanz, die Verknüpfung mit den beiden realen Schreibanteilen und alle Annahmen der alternativen Ablesungen. Bleibt die vorhandene Registergleichung unverändert und soll aus genau diesem Bestand außerdem ein positiver Preis abgebucht werden, ist die Zahl solcher zusätzlichen Abbuchungen null. Eine Kopie der Information, eine externe Verstärkung oder eine Rückwirkung werden davon nicht erfasst.

### 2. Eine Bedingung am Blockende

[Settlement.lean](Settlement.lean) lässt beliebige ganze Ausgaben $a,b$ mit nichtnegativen Resten $x,y$ zu. Es fordert zunächst nur $aT+x=W_A(k+1)$ und $bT+y=W_B(k+1)$. Auf der Idealbahn und im jeweils nachgewiesenen endlichen Bereich langer Born-Fenster gilt

$$
x+y<2T\quad\Longleftrightarrow\quad
a=N_A(k+1),\quad b=N_B(k+1),\quad x+y=T.
$$

Hier sind $N_i$ die bewiesenen Referenzstände mit Summe $k$. Die lokale Deckung liefert $a\le N_A$ und $b\le N_B$. Jede fehlende Einheit erhöht die Gesamtreste von $T$ auf mindestens $2T$. Die Bedingung begrenzt beide Reste gemeinsam. Im vorliegenden Modell ist sie daher bereits so stark wie die vollständige Ausgabe am Blockende. Sie ist eine zusätzliche globale Bedingung. Sie erklärt keinen Kontaktzeitpunkt.

### 3. Derselbe Block, zwei mögliche Markierungen

Im Block $k=3$ von A liegt die frühe Bilanz bereits über dem Preis. Ein Auftrag zum sofortigen Ablesen ergibt die kumulierten Stände $(0,1,1)$ vor, am frühen und am späten Kontakt. Mit zugelassener Zurückhaltung erhält man $(0,0,1)$. Beide Varianten haben dieselbe gespeicherte regionale Dynamik, denselben Endrest und dieselben ganzzahligen Blockzuwächse. `ideal_alternatives` und `born_alternatives` liefern diese Alternative auf der Idealbahn sowie für hinreichend lange endliche Born-Fenster. Das sind zwei Ablesungen derselben Daten. Zwei autonome Detektoren mit diesen Eigenschaften wurden damit noch nicht gebaut.

### 4. Zwei unabhängige Tests der nötigen Zusatzregel

**Momentane lineare Ablesung.** [AffineLimit.lean](AffineLimit.lean) zeigt für jeden festen reell-linearen Funktionalwert $f_n=L(X_n)$ des markierten Ω-Zustands

$$
2f_4+3f_3=2f_0+3f_1.
$$

Die Referenzmarken von A sind bei $0,1$ aus und bei $3,4$ an. Eine monotone Entscheidung an einem einzigen solchen Funktional, auch mit konstanter Verschiebung, wäre damit unvereinbar. Das trifft insbesondere eine feste Schwelle auf einem Skalarprodukt. Quadratische oder mehrdimensionale Entscheidungen bleiben möglich.

**Neustart.** [RestartTest.lean](RestartTest.lean) setzt $q'=R^4q_*$ mit $q_*=(1,-1)$. Weil der Marker nach vier Schritten sein ursprüngliches Vorzeichen hat, gilt für jeden Anker und alle $j\ge0$

$$
X_{4+j}(q_*)=X_j(q'),\qquad T(q')=1 .
$$

Trotzdem gilt für den Referenztest $D_A(4;q_*)=1$ und $D_A(0;q')=0$. `no_future_decoder` schließt jede einheitliche Funktion selbst der gesamten ab jetzt vorliegenden markierten Zustandsfolge aus, die bei **allen** Präparationen mit $T=1$ den Referenztest liefert. Dieser Vergleich verändert den Start der Bilanz. Er widerlegt keine deterministische vollständige Detektordynamik mit gespeichertem Start, altem Registerinhalt oder äußerer Uhr. Für eine einzige fest vorgegebene Anfangsrichtung gilt dieser Quantor ebenfalls nicht.

### 5. Wann folgt der maximal bezahlbare Stand ohne Abrundungsdefinition?

[Verstaerkung.md](Verstaerkung.md) und [Kontakte.md](Kontakte.md) geben zwei hinreichende Fortsetzungsbedingungen an. Die erste vergleicht echte Ω-Eingaben mit sukzessiv verdoppelter Portamplitude bei festgehaltenem Preis. Die zweite vergleicht ganzzahlige Kopien einer Bilanz. In beiden Hinrichtungen reichen Deckung, ein gleichmäßig beschränkter Rest und eine Schranke für zusätzliche Ausgaben. Die tatsächliche Kontaktlage schließt den Grenzfall aus. Die Referenzstände erfüllen beide Bedingungen. Die Schranken für **Ausgabestände** sind eigenständige Annahmen über die Detektorreaktion.

## Ein gemeinsamer endlicher Versuch

`finite_package` in [LocalApparatus.lean](LocalApparatus.lean) liefert für jeden Anker, jedes lange Born-Fenster und jeden endlichen Horizont $n$ einen gemeinsamen Verfeinerungsindex $K$. Für jedes $j\ge K$ gelten zusammen das bisherige Instrument, die Zellen beider lokal voreingestellter Preise $2w_i(0)$, die bedingte Festlegung der Blockendstände, die Eindeutigkeit unter der Zusammenlegungsregel und die Rekonstruktion des bisherigen Kanal- und Kontaktprotokolls. Auch die zeitliche Alternative bei $k=3$ gilt für diese Präparation, unabhängig davon, ob dieser Prüfblock im ausgewählten Horizont liegt. Die Quantoren liefern kein einziges endliches $j$ für unbeschränkte Zeit.

**Offene Beweispflicht.** Zu konstruieren ist ein lokaler Zustandsübergang für einen realen Zähler mit Startreferenz, Preisgedächtnis und speicherbarer Marke. Für ihn müsste aus seiner internen Dynamik eine der hier isolierten Ausgabeschranken oder ein anderer Selektionsmechanismus folgen. Dazu gehört eine Bilanz bei Rückwirkung und Nachschub. Ein Dauerbetrieb mit selbst erzeugtem Trigger, raumzeitlich kalibrierten Kontakten und irreversiblen Klicks ist weiterhin offen. Der [Vergleich mit der Photonenmessung](../Vergleich.md) bleibt an diese Trennung gebunden.
