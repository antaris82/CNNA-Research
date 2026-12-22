# Paper E · Welche Aussage lässt sich am Experiment prüfen?

Quelle für Aufbau und Zählwerte ist [Guerreiro et al., *Single-photon space-like antibunching*, arXiv:1204.1712, PDF](https://arxiv.org/pdf/1204.1712), insbesondere Abb. 2, Abb. 4–7 und Tabelle I. Das Manuskript ist auf den 5. April 2012 datiert. Abruf am 22. Dezember 2026.

## 1. Was in beiden Beschreibungen gezählt wird

Die Arbeit verwendet eine kontinuierlich gepumpte Paarquelle. Die Ankündigung $H$ konditioniert die Auswertung auf einen detektierten Partner. Der andere Zweig führt über den Strahlteiler zu A und B. Die Arbeit vergleicht raumartige und zeitartige Anordnungen mit einem Koinzidenzfenster von 1 ns. Die Ankündigung ist selbst ein Detektorereignis. Durch Konditionieren verschwinden Mehrpaaranteile oder Untergrund nicht automatisch.

| Größe | Experiment | Ω-Prototyp |
|---|---|---|
| Versuch | Tatsächlich registriertes $H$ | Ausgewählter Block der Portbahn. Der Anfangsblock ist still. |
| Zwei Ausgänge | Ereignisse an A und B im Fenster | Zwei binäre Auswertungen an je zwei möglichen Kontakten |
| Gemeinsames Signal | $H,A,B$ im zugeordneten Fenster | Schnitt der beiden zugelassenen Signale. Explizite Lösung für jede Block- und Kontaktwahl auf dem stabilen Horizont |
| Zeitzuordnung | Verzögerungen, räumliche Trennung und Zeitstempel im Labor | Ordnung der Schritte, signierte Antwort, interne Parität und mögliche äußere Fenster. Eine Sekundenskala und räumliche Messorte fehlen. |

Auf Modellseite erfordert die Anwendung auf ein isoliertes Fenster mindestens eine Zuordnung von Blockzentren $t_k$, maximalen Abweichungen $e_A,e_B$ und Fensterradien $w_A,w_B$. Unter den Voraussetzungen von `visible_isolation` gilt

$$
t_i+(e_A+w_A)+(e_B+w_B)<t_j\quad(i<j)
\quad\Longrightarrow\quad
\text{keine reine Signalkoinzidenz im selben Fenster}.
$$

Die Annahme wird in Lean gemeinsam mit den tatsächlichen Nähebedingungen der Antworten zum Blockzentrum und zur selben Referenzzeit verwendet. Bei identischer Blocknummer wird überhaupt keine Metrik gebraucht. Ein solcher Mindestabstand aller möglichen Paare ist für die kontinuierliche Quelle nicht aus der Arbeit ersichtlich. Die Modellrechnung ist deshalb keine Bestimmung von $P(A\cap B\mid H)$ im Versuchsaufbau.

Die gemeinsame Skala der Ablesung entspricht der Summe beider Portgewichte. Ein bestimmter Wert kann vorab an beiden Armen eingestellt werden. Für die Schwellen $2T$ und $3T$ bleibt auf der Idealbahn jede zweite A- und jede dritte B-Marke erhalten. Auch diese Auswahl bleibt koinzidenzfrei. Dabei ändern sich beide Einzelraten und es entstehen Leerblöcke. Der Test auf Koinzidenzen allein identifiziert daher keine gemeinsame Schwelle. Der [analytische Nachtrag](Kalibrierung.md) prüft diese Unterscheidung und gibt die Voraussetzungen für einen Schluss auf die Skala an.

## 2. Die Größenordnung in Tabelle I

Setze $p_A=P(A\mid H)$, $p_B=P(B\mid H)$, $p_{AB}=P(A\cap B\mid H)$ und $\alpha=p_{AB}/(p_Ap_B)$. Die Tabelle verwendet verschiedene Anzahlen von Ankündigungen für die einzelnen Messungen. Aus den gedruckten Zählwerten ergeben sich die folgenden Quotienten. Die letzte Spalte verwendet die separaten empirischen Marginalen und rechnet deren Produkt auf die Zahl der Ankündigungen in der Dreifachmessung hoch.

| Geometrie | $HAB$ pro $H$ | $p_{AB}$ | $\alpha$ | $N_H p_Ap_B$ |
|---|---:|---:|---:|---:|
| Raumartig | $4\pm2$ pro 17 145 000 | $2{,}333\cdot10^{-7}$ | 0,001259 | 3 177 |
| Zeitartig | $4\pm2$ pro 18 345 000 | $2{,}180\cdot10^{-7}$ | 0,001324 | 3 021 |

Die Fehlerangaben für die Viererzählungen sind die der Originalarbeit. Die berechneten Dezimalstellen zeigen die Rechenkonvention und beanspruchen keine zusätzliche Messgenauigkeit. Die kleinen Verhältnisse zeigen unterdrückte Koinzidenzen. Weder eine verschwindende Wahrscheinlichkeit noch die Gleichheit der beiden wahren Raten ist damit bewiesen. [GateLedger.md](../GateLedger.md) enthält die separate Rechnung zum Untergrund mit gemessenen Eingabewerten.

## 3. Ein schärferer Test der zeitlichen Zuordnung

Vergleiche innerhalb des Modells zwei Zuordnungen derselben Signale. Bei übereinstimmenden aktiven Indizes gibt es keine Doppelmarke. Wird B um genau einen Block verzögert, zählt man dagegen $D_A(k+1)D_B(k)$. `shiftedPair` indiziert ab dem ersten aktiven Block. Aus der strikten Schranke für die kumulierte Abweichung vom halben Zufluss folgt, dass vier aufeinanderfolgende aktive Ausgaben nie nur eine Seite belegen. In sechs Übergängen gibt es daher mindestens einen Seitenwechsel in jeder Richtung.

[LagFloor.lean](LagFloor.lean) beweist `lag_floor`. In $6m$ aufeinanderfolgenden Übergängen gibt es mindestens $m$ solche Doppelmarken. `observable_lag` und `Instrument` identifizieren den Indikator mit der Ablesung der endlichen Präparation auf jedem vorher festgelegten Horizont. [Latency.lean](Latency.lean) gibt für dieselbe Verzögerung außerdem in jedem Sechserfenster einen leeren Block an. Die getrennten Zählstände unterscheiden sich von der sofortigen Auswertung um höchstens eins. Ihre Grenzraten können die Verzögerung deshalb nicht erkennen.

Für die ideale Folge mit beiden Grenzraten $1/2$ folgt analytisch

$$
\liminf g_{AB}(1)\ge\frac{1/6}{(1/2)(1/2)}=\frac23.
$$

Hier steht $g_{AB}$ für die Koinzidenzrate geteilt durch das Produkt der Einzelraten. Die weitergehende [analytische Berechnung](../../Analysis.md) ergibt für die korrigierte Kurve bei Abstand $0,1,2$ ungefähr $0,\ 0{,}92824,\ 1{,}83240$. Die Grenzwerte gelten für die ideale Bahn und diese Blockzuordnung. Die finite Stabilität beweist keine Grenzstatistik bei festgehaltener endlicher Verfeinerung.

**Bedingte Gegenprobe zur Arbeit.** Nimmt man eine unverzerrte Auswahl aufeinanderfolgender Modellblöcke an und konstante, bedingt unabhängige Verluste und Zusatzansprachen wie in [LossRatio.lean](../LossRatio.lean), so gilt mit Zusatzraten $q_A,q_B$ und $0\le q_i\le p_i$

$$
p_{AB}=p_Ap_B+(g_{AB}-1)(p_A-q_A)(p_B-q_B).
$$

Für vollständig unkompensierte Verschiebung um einen Block folgt asymptotisch $\liminf\alpha\ge2/3$. Das gilt auch bei einem verschwindenden Effizienzfaktor, sofern die beobachteten Marginalen positiv bleiben. Im Bereich $2/3\le g_{AB}<1$ ist das Produkt der Differenzen höchstens $p_A p_B$, bei $g_{AB}\ge1$ ist der Zusatzterm nichtnegativ. Die Schranke folgt durch dieselbe Argumentation für den unteren Grenzwert. Unterstellt man zusätzlich, die separat gemessenen Marginalen seien repräsentativ, entspricht die Grenzschranke hochgerechnet etwa 2 118 bzw. 2 014 Dreifachmarken. Das ist eine Skalenrechnung unter den genannten Zusatzannahmen. Sie ist keine deterministische Untergrenze für eine zufällige endliche Zählung.

Die berichteten Werte von jeweils vier liegen weit unter dieser Größenordnung. Die Rechnung unterscheidet damit zwei **Modellvarianten**, sobald die Zuordnung zum Labor begründet ist. Die Arbeit selbst testet keinen bekannten Versatz um einen Ω-Block. Ein ausgelassenes $H$, ein Zeitversatz in Nanosekunden und ein fehlender Modellblock sind drei verschiedene Operationen. Die Unterdrückung in beiden Geometrien begründet auch keine Aussage über eine Signalgeschwindigkeit des Portmodells.

## 4. Gegenrechnung und prüfbare Voraussage

[check.py.txt](check.py.txt) überprüft in ganzzahliger Darstellung von $\mathbb Q(\sqrt7)$ die laufende Summe gegen die direkte Ablesung. Für den gewählten Start erhält man in 2 048 aktiven Blöcken 1 024 Ausgaben je Seite. 744 Einträge entfallen auf den frühen Kontakt. In den 2 047 benachbarten Übergängen erscheinen bei Verzögerung von B 474 Doppelmarken und 474 leere Fenster. Die Anzahl $D_A(k+\ell)D_B(k)$ beträgt für $\ell=0,1,2$ jeweils 0, 474, 939 bei 2 048, 2 047, 2 046 möglichen Paaren.

Diese Zahlen sind Rechenergebnisse. Ein sauberer Versuch mit vollständigen Blocknummern, erfassten Verlusten und hinreichender Zeitauflösung könnte auch die verbotenen Viererfolgen prüfen. Fehlende Erfassungen können in der beobachteten Teilfolge scheinbare Viererfolgen erzeugen. Die veröffentlichten Summenzahlen erlauben diesen Test nicht.
