# Vom Zwei-Kontakt-Zähler zur bedingten Koinzidenzzahl

## Experimentelle Größe

Primärquelle ist [Guerreiro, Sanguinetti, Zbinden, Gisin und Suarez, *Single-photon space-like antibunching*, arXiv:1204.1712v1](https://arxiv.org/pdf/1204.1712), eingereicht am 8. April 2012, abgerufen am 22. Dezember 2026. Abbildung 2 und der Abschnitt *Experiment* beschreiben einen kontinuierlichen Pumplaser bei 532 nm, spontane parametrische Abwärtskonversion im Kristall, den 810-nm-Kanal für die Ankündigung H und den 1550-nm-Kanal am Strahlteiler. Zum Aufbau gehören optische Verzögerungen und elektronische Verschiebungen der Zeitstempel. Abbildung 3 unterscheidet die beiden Raumzeitkonfigurationen. Für den Detektorabstand von ungefähr 10 m veranschlagen die Autoren etwa 33 ns Lichtlaufzeit. Das Zeitfenster der Auswertung beträgt 1 ns, die TDC-Auflösung 50 ps. Die angegebenen Jitter-Werte sind keine bewiesenen absoluten Fehlerobergrenzen.

Zu prüfen ist die bedingte Häufigkeit für A und B mit demselben H im jeweiligen Koinzidenzfenster. Ein Blockabstand von eins in der früheren Modellrechnung bezeichnet eine andere Größe. Ein H-Ereignis entspricht auch keinem periodischen Laserpuls. Die physikalische Zuordnung der gemessenen H-Ereignisse zu den Modellblöcken fehlt.

Die Arbeit gibt auf S. 3 und in Tabelle I die drei getrennten Nenner an. Aus den gerundeten Zählerwerten ergeben sich folgende Quotienten.

| Konfiguration | $R_{HA}/R_{H(A)}$ | $R_{HB}/R_{H(B)}$ | $R_{HAB}/R_{H(AB)}$ | $P_{AB}/(P_A P_B)$ |
|---|---:|---:|---:|---:|
| raumartig | $94800/5570000$ | $63800/5860000$ | $4/17145000$ | $0{,}001259$ |
| zeitartig | $99000/6130000$ | $62200/6100000$ | $4/18345000$ | $0{,}001324$ |

Der letzte Quotient ist eine eigene Rechnung aus den Tabelleneinträgen. Die in der Arbeit ebenfalls gedruckten Wahrscheinlichkeiten sind separat gerundet. Die Tabelle gibt für beide Dreifachzählungen $4\pm2$ an. Aussagen über ein präzises Verhältnis zwischen den beiden Konfigurationen lassen sich daraus kaum gewinnen. Zeitlich geordnete Rohereignislisten stehen im Artikel nicht zur Verfügung.

## Native, endliche Auswertung

`GateLedger.lean` verwendet `CausalSubstep` der Paper-E-Studie auf `70e879c9` und `Phase3_0247.CR56640a52MemoryDuration`. Die öffentlichen Sätze stehen im Namensraum `CNNA.PaperETemporal.GateLedger`. Die Zähler starten leer und behalten ihre Zustände über die ganze Folge. Die ursprüngliche Übergabe der normierten Registergewichte an die beiden Zähler bleibt eine Modellannahme. Die Auswahl der Fenster wirkt nur auf ihre Auslesung. Eine am H-Klick ausgelöste Änderung des internen Zählerzustands wäre eine andere Dynamik.

Ein Eintrag `Gate` steht für ein zur Auswertung ausgewähltes H-Fenster. Die Eingabeliste darf beliebig lang sein, auch leer. Es wird keine statistische Unabhängigkeit der Auswahl oder Ausdünnung gefordert. Ein Eintrag trägt zwei potentielle Quellindizes $a,b$ und vier Masken für frühe und späte Signale beider Kanäle. Für jeden Kanal wird das logische Oder der zugelassenen Zuwächse gebildet. Bei mehreren möglichen Quellen pro Kanal ist eine Zuordnung zu einem tatsächlich beteiligten Block nötig, sobald ein Signal vorliegt. Jeder Eintrag wird als binäres Fenster gezählt. Mehrere Zuordnungen desselben H würden mehrfach zählen. Die Regel für solche Mehrfachzuordnungen ist experimentell zu klären. Die Eingabeliste repräsentiert keinen im Modell erzeugten Triggerprozess.

1. `full_gate` beweist, dass alle vier offenen Teilfenster bei gleicher Blocknummer genau einen Signalzuwachs ab Block 1 liefern. Block 0 bleibt still.
2. `same_block` lässt alle vier Masken unabhängig variieren. Die beiden ausgewählten Signale $S_A,S_B$ können bei $a=b$ niemals gemeinsam auftreten. Auch eine von der Vorgeschichte abhängige Auswahl von H-Fenstern ändert diesen Ausschluss nicht. Eine solche Auswahl kann aber die Einzelhäufigkeiten ändern.
3. Zusätzliche Ansprachen $X_A,X_B$ ergeben die beobachteten Bits $O_i=S_i\lor X_i$. `triple_decomposition` zerlegt die beobachtete Anzahl der Dreifachfenster $T$ disjunkt in echte Überlappungen der ausgewählten Signale und erst durch Zusätze entstandene Überlappungen. `accidental_budget` zeigt

$$
T\le \#\{a\ne b\}+\#\{X_A\lor X_B\}.
$$

Damit können aus reiner Ausdünnung eines zugeordneten Einzelblocks keine vier beobachteten Dreifachfenster entstehen. Mindestens vier Fenster müssen, wenn diese Abbildung auf den Versuch zutrifft, zusätzliche Antworten oder unterschiedliche beteiligte Blöcke zulassen. Das Argument entscheidet die Ursache des gemessenen Restes nicht.

## Eindeutigkeit im Zeitfenster

Seien $t(i)$ die Referenzzeiten der Blöcke, $h$ der korrigierte Zeitstempel des H-Fensters und $x_A,x_B$ die korrigierten Zeitstempel der Signale. Für jedes zugelassene Signal verlangt `InWindow`

$$
|x_A-t(a)|\le e_A,\quad |x_A-h|\le w_A,
\qquad
|x_B-t(b)|\le e_B,\quad |x_B-h|\le w_B.
$$

Die vier Toleranzen sind als nichtnegative Radien zu verstehen. Die Bedingungen sind seitenweise Implikationen. Ein stummer Kanal legt keine Kandidatenzeit fest. Die Unsicherheit des frühen bzw. späten Kontakts muss in die jeweilige Kalibrierung eingehen. Die in der Arbeit genannte Fensterbreite kann ohne Kenntnis der genauen Fenster- und Verzögerungskonvention nicht direkt als ein bestimmtes $w_i$ eingesetzt werden.

Mit $\rho=e_A+w_A+e_B+w_B$ folgen aus der Dreiecksungleichung und dem Zählersatz

$$
S_A=S_B=1\quad\Longrightarrow\quad a\ne b\ \land\ |t(a)-t(b)|\le\rho .
$$

Dies ist `tight_pair`. Markiert eine Maske alle derartigen zeitnahen, verschiedenen Blockpaare, dann ist nach `finite_overlap_budget` die Zahl der Dreifachfenster durch die Zahl der markierten Fenster plus die Zahl der Fenster mit Zusatzantworten beschränkt. Keine Entscheidung reeller Gleichheit wird benötigt. Eine überdeckende Maske reicht.

`unique_source`, `isolated` und `gated_counts` verwenden die hinreichende Bedingung $t(i)+\rho<t(j)$ für alle $i<j$. Dann verschwinden alle reinen Signalüberlappungen und $T\le\#\{X_A\lor X_B\}$. Die Striktheit ist wesentlich, da die Fenster einschließlich ihrer Ränder definiert sind. Für den in `MemoryDuration` vorhandenen Takt $t(i)=\operatorname{elapsed}(d,i)$ beweist `clock_separation` diese Bedingung bei $d>0$ und $d>\rho$. Die Anwendung dieser Speicheruhr auf eine Reihe von Quellereignissen ist eine zusätzliche Kalibrierung. Für die kontinuierlich gepumpte Quelle der Arbeit ist ein Mindestabstand der Emissionen nicht belegt.

`delay_calibration` beweist die Invarianz eines Zeitvergleichs bei gleicher Verschiebung von Mess- und Referenzzeit. Ein bekannter fester Laufzeitversatz lässt sich in dieser Bedeutung kompensieren. Dieselbe Auswertung gilt für beide Raumzeitkonfigurationen, wenn die Zuordnung und die Masken nach der Korrektur gleich bleiben. Eine physikalische Änderung des optischen Pfads kann zusätzlich Effizienz, Phase und Jitter ändern. Die algebraische Invarianz allein garantiert die Gleichheit der gemessenen Häufigkeiten nicht.

## Zusätzliche statistische Annahme und Bezug zu Gleichung (3)

Die bisherige Schranke ist deterministisch. Für eine getrennte Vergleichsrechnung nehmen wir bedingt auf den ausgewählten Eintrag und seine beiden Signale zwei unabhängige Zusatzereignisse mit konstanten Wahrscheinlichkeiten $q_A,q_B\in[0,1]$ an. Das ist eine explizite Annahme über den Untergrund. Mehrpaare oder korrelierte Fehlzuordnungen müssen diese Annahme nicht erfüllen. Für einen festen Eintrag ist die Ansprechwahrscheinlichkeit einer Seite eins, falls ihr Signal vorhanden ist, und sonst $q_i$. Im Lean-Code ist dies `chance`. Das Produkt beider `chance`-Werte definiert die bedingte gemeinsame Masse dieses Vergleichsmodells.

`accidental_identity` beweist für beliebige endliche Listen exakt die unnormierte Summengleichung. Dividiert man bei positiver Anzahl H durch diese Anzahl, folgt

$$
P_{AB}+q_Aq_B=q_B P_A+q_A P_B+
(1-q_A)(1-q_B)P^{\mathrm{sig}}_{AB}.
$$

$P_A,P_B,P_{AB}$ bezeichnen die erwarteten Häufigkeiten einschließlich Untergrund auf derselben Liste. $P^{\mathrm{sig}}_{AB}$ erfasst die ausgewählten Signale vor dem Zusatz. `isolated_noise` zeigt $P^{\mathrm{sig}}_{AB}=0$ unter dem hinreichenden Zeitkriterium. Dieselbe Reduktion gilt bei gleicher nachgewiesener Blockzuordnung ohne dieses Kriterium. Ist zusätzlich $q_A=q_B=q$, ergibt sich $P_{AB}=q(P_A+P_B)-q^2$. Gleichung (3) der Arbeit verwendet den linearen Ausdruck als Näherung. Die Korrektur $-q^2$ gilt hier für das definierte binäre Oder-Modell mit bereits untergrundbehafteten Marginalen.

Setzt man im raumartigen Fall den gedruckten Wert $q=9\cdot10^{-6}$ aus Tabelle I für beide Seiten und die obigen Zählerquotienten ein, erhält man

$$
P_{AB}\approx2{,}51083\cdot10^{-7},
\qquad
17\,145\,000\,P_{AB}\approx4{,}305.
$$

Mit dem Quotienten $50/5\,500\,000$ anstelle des gedruckten $q$ ergeben sich etwa $4{,}348$ erwartete Dreifachfenster. Beide Rechnungen setzen die Übertragbarkeit der separat bestimmten Marginalen und Untergrundraten auf die Dreifachmessung voraus. Für die zeitartige Konfiguration fehlt in Tabelle I eine gesonderte Untergrundrate. Diese Zahlen sind eine Konsistenzrechnung mit Messwerten der Arbeit. Das Modell liefert weder den Untergrund noch den H-Prozess, die optischen Wirkungsgrade oder die Zeitkalibrierung aus der Ω-Dynamik.

## Prüfung und Grenzen

Die 17 öffentlichen Sätze übersetzten mit Lean 4.35.0, `-j1 -DwarningAsError=true`. Der separate Aufruf von `leanchecker --verbose GateLedger` war erfolgreich. Alle Axiomabfragen lieferten höchstens `propext` und `Quot.sound`. Die Zahlenrechnung und die physikalische Interpretation der Summenmassen liegen außerhalb von Lean. Bei einer Gegenprüfung sind insbesondere der stille Start, die Zeitkonvention der Fenster, die Binärzählung pro Herald und die geänderten Annahmen beim Übergang von der deterministischen Schranke zum Produktmodell zu beachten.

## Korrelation bei unbekannten, konstanten Detektoreffizienzen

[LossRatio.lean](LossRatio.lean) betrachtet dieselbe endliche Fensterliste. Die beiden Indikatoren $S_i$ beziehen sich hier auf die ausgewählten Signale vor einem zusätzlichen Verlust. Bei vorgegebener Zeitverschiebung darf auch ein Paar unterschiedlicher Blockindizes verglichen werden. Für jedes Fenster sei die bedingte Ansprechwahrscheinlichkeit

$$
L_i=q_i+(1-q_i)\eta_i S_i.
$$

Im statistischen Modell sind $0\le q_i,\eta_i\le1$, die beiden Ansprachen sind bedingt auf den Listeneintrag unabhängig und $q_i,\eta_i$ über die Liste konstant. Die gemeinsame Masse pro Eintrag ist deshalb $L_A L_B$. Korrelationen zwischen aufeinanderfolgenden Quellblöcken bleiben erlaubt. Totzeiten, driftende Wirkungsgrade und gemeinsam schwankender Untergrund erfordern eine gesonderte Prüfung. Lean beweist die algebraischen Identitäten für beliebige Skalare, die Deutung als Wahrscheinlichkeit benötigt diese zusätzlichen Bedingungen.

Die mit $P$ bezeichneten Größen sind die über **dieselbe** Liste gemittelten Ansprechmassen. Bei positiver Fensterzahl und von null verschiedenen Nennern gilt

$$
\boxed{\frac{P_{AB}-q_B P_A-q_A P_B+q_A q_B}{(P_A-q_A)(P_B-q_B)}
=\frac{\langle S_A S_B\rangle}{\langle S_A\rangle\langle S_B\rangle}.}
$$

`one_factor` und `pair_factor` isolieren $(1-q_i)\eta_i$ und deren Produkt. `loss_invariance` zeigt die Gleichung über Kreuz ohne Division. `calibrated_exclusion` liefert die verschwindende korrigierte Masse bei gemeinsamer Blocknummer. Bei leerer Liste oder verschwindendem Nenner bleibt nur die unnormierte Aussage. Ein Quotient verrauschter Stichproben ist damit noch kein erwartungstreuer Schätzer.

**Zusätzlicher Test.** Übernehmen wir alle aufeinanderfolgenden aktiven Modellblöcke ohne zustandsabhängige Auswahl, so folgt aus der älteren [Grenzrechnung](../Analysis.md) für A im Block $n$ und B im Block $n+\ell$ die korrigierte Grenzkurve $4P_{AB}^{\mathrm{Modell}}(\ell)$. Bei $\ell=0,1,2$ ergibt sich näherungsweise $0$, $0{,}92824$, $1{,}83240$. Eine unabhängige Folge gleichwahrscheinlicher exklusiver Ausgänge hätte bei jeder positiven Verschiebung den Wert eins. Die Abweichung bei zwei Blöcken ist ein unterscheidbarer Effekt der konkreten Zählerdynamik. Die Grenzwerte beruhen auf der analytischen Bahnauswertung, die Faktoren auf der nativen endlichen Rechnung.

Die Zuordnung erfordert einen bekannten Index des Quellblocks. Der Abstand zweier registrierter H-Klicks ist bei ausgelassenen Ankündigungen kein bekannter Blockabstand. Eine Mischung über mehrere wahre Abstände kann die Kurve stark verändern. Bei unabhängigen Auslassungen mit konstanter Erfassungswahrscheinlichkeit $p$ hätte der Abstand vom aktuellen zum $j$-ten weiteren H-Klick für $j\ge1$ die Gewichte $\binom{d-1}{j-1}p^j(1-p)^{d-j}$ bei $d\ge j$, da genau $j-1$ der ersten $d-1$ Positionen belegt sein müssen. Im stationären Mittel wäre die Kurve mit diesen Gewichten zu mitteln. Dies ist ein bedingtes Beispiel. Die Arbeit liefert weder eine solche Zuordnung noch den dafür nötigen Parameter. Eine Verzögerung in Nanosekunden in Abb. 4–7 ist ebenfalls kein solcher Index. Tabelle I allein prüft diese Modellkurve nicht.
