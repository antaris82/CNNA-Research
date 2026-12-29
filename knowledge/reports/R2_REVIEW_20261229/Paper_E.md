# Paper E · Welche Aussage ein Registereintrag trägt

**Priorität 1.** Für eine Folgefassung den Nachweisstand von D.3 berichtigen und die Ergebnisse zur geladenen Rückkehr in §5.3 und §8 aufnehmen. Die beiden stärksten Aussagen sind ein Häufigkeitssatz auf der tatsächlichen kalibrierten Bahn und zwei finanzierte Operationen in einer einzigen Präparation. Die erste Aussage betrifft den H13-Dienst. Die zweite betrifft den separaten strahlenden Empfänger. Die physikalische Identifikation der beiden Systeme bleibt offen.

Die [R2-Quelle](../PAPER_E/two_channel_prototype/Manuscript.md) ist an beiden Enden des Vergleichs bytegleich. Ihre historischen Angaben beziehen sich auf den damaligen Stand. Die [Textänderungen](E.patch) sind ein Vorschlag für eine Folgefassung, einschließlich einer eigenen Statusnotiz. Die alten Prüfvermerke dürfen nur beim ursprünglichen Text stehen.

## 1 · D.3 in zwei Teile aufteilen

In [D.3](../PAPER_E/two_channel_prototype/Manuscript.md#L1035-L1090) geht es um zwei unterschiedliche Grenzprozesse. Der [Nachweisindex](../PAPER_E/two_channel_prototype/Manuscript.md#L1762-L1784) bezeichnet die Konstruktion der Häufigkeit für die tatsächlichen Starts noch als ausstehend. Als aktueller Prüfstand wäre das zu schwach.

| Aussage | Geltungsbereich am 29.12. | Textentscheidung |
|---|---|---|
| Mittelwert des Warteindikators | CL-324, produktiv. Für `K,G : Quad`, $\kappa=\operatorname{eval}K>1$, $g=\operatorname{eval}G\ge1$, je Arm und Kontakt. [`wait_mean_full`](../../../PHASE_III/Phase3_0271/D3ActualWaitingMean.lean#L117-L124). | Im Index ausdrücklich die volle Blockfolge nennen. |
| Zweiseitige Frequenz | [`full_orbit_rate`](../../../PHASE_III/Phase3_0271/D3ActualWaitRate.lean#L146-L205) liefert positive Konstanten und für jedes genügend große $m$ den Grenzwert $x_m$ mit $A\le(1+2\kappa)^m x_m\le B$. | Erst über die Blöcke mitteln, dann $m$ vergrößern. Konstanten hängen von festgehaltenen Daten ab. `contact_rate` allein erfasst eine ausgewählte Folge. |
| Beliebige reelle Verstärkungen | [`conditional_real_mean_rate`](../../../PHASE_III/Phase3_0271/D3RealGainBounds.lean#L172-L248) auf der bezeichneten Parität mit gegebenem exaktem Code und Mittelwert. | Den analytischen Beweis mit seinem größeren Geltungsbereich erhalten. Keine bedingungslose konstruktive Behauptung für alle reellen Daten ergänzen. |
| Logische Grenze | [`actual_arbitrary_gain_codes_imply_lpo`](../../../PHASE_III/Phase3_0271/D3CodeBoundary.lean#L191-L202) benötigt für die Implikation bereits $g=1$, einen Schritt und Codes für alle $\kappa>1$ und die bezeichneten Kontakte. | In B ausführlich erläutern. Eine Implikation auf LPO beweist keine klassische Unmöglichkeit. |
| Gemeinsame Pause durch $N$ Blöcke | CL-325 als [versiegelter Teilbefund](../../../candidates/CL-325/4d61f641c4eb4cc5bc7aca11bc313d22/REPORT.md). Logarithmische untere und affine obere Schranke, kleinste Pause für die angegebenen exakten Daten. | Die logarithmische Obergrenze bleibt im Papier analytisch begründet. Der volle native Abschluss fehlt. |

**Randfall beim Zählen.** [`waitCode`](../../../PHASE_III/Phase3_0271/D3ActualCode.lean#L214-L229) prüft positiven Startüberschuss und $x_m<1$. Ein Start mit $x_0=1$ erhält bei $m=0$ den Wert null. H13 schuldet trotzdem einen letzten gehaltenen Takt. Für die Gleichsetzung mit „mehr als $m$ H13-Zusatztakte“ $m\ge1$ setzen. Die asymptotische Aussage bleibt gleich. Die finite Zählkonvention ist für H12 und H13 gesondert anzugeben.

**Die fehlende Abschätzung genau benennen.** [`upper_iff_polynomial_floor`](../../../candidates/CL-325/4d61f641c4eb4cc5bc7aca11bc313d22/src/D3LinearPause.lean#L414-L418) reduziert die dyadische logarithmische obere Schranke auf die Existenz fester $c,B$ mit $B>0$ und $1\le B(n+1)^c v$ für jeden positiven tatsächlichen Startüberschuss $v$ vor der Grenze $n$. Die [Definitionen](../../../candidates/CL-325/4d61f641c4eb4cc5bc7aca11bc313d22/src/D3LinearPause.lean#L147-L150) verwenden Fristen $a q+b$ für Horizonte $2^q$. Die elementare algebraische Nennerkontrolle liefert bislang eine exponentielle Trennung. Die genügt für eine affine Frist. Die Potenzschranke wird im Papier aus [Ouaknine–Worrell, Corollary 6](https://www.cs.ox.ac.uk/james.worrell/simple-eff.pdf), Nichttreffern, endlich vielen Zielen und Transversalität gewonnen. Das externe Resultat liefert die Trennung für verschiedene algebraische Werte. Die Übersetzung in Überschüsse, die ersten Indizes und der Wiederanlauf nach jedem Kontakt bleiben zusätzliche Beweisschritte.

**Gegenprobe zur Schlussrichtung.** Eine Änderung auf den Indizes $2^j$ kann jeden festen Häufigkeitsgrenzwert unverändert lassen und die Maxima durch Wartezeiten $2^j$ linear anheben. Die Zusatzmenge hat Dichte null. Damit ist der Schluss von der Häufigkeitsformel allein auf die Maximalfrist ungültig. Diese Hilfsfolge beansprucht keine Realisierung auf dem kalibrierten Orbit.

## 2 · MI1 mit einer gemeinsamen Präparation testen

[§5.3](../PAPER_E/two_channel_prototype/Manuscript.md#L448-L459) modelliert eine vom Signal unabhängige Ladung und die vom Eingang gesteuerte Rotation. [§8](../PAPER_E/two_channel_prototype/Manuscript.md#L651-L674) fragt nach Persistenz und Erholung. Der folgende Ablauf präzisiert, was mittlerweile für **denselben geladenen Empfänger** gezeigt werden kann.

1. CL-311 und CL-313 trennen einlaufende Norm, Vorrat und Abstrahlung. Der gewählte zustandsabhängige Kontakt ist umkehrbar und normerhaltend. Eine gemeinsame lineare Isometrie würde auch die Paarungen verschiedener Eingaben erhalten. Das betreffende Gegenpaar verletzt diese Forderung.
2. CL-326 grenzt die Realisierung durch die untersuchten gemeinsamen primitiven Operationen und deren angegebene Grenzklasse ein. [`primitive_limit`](../../../PHASE_III/Phase3_0266/CommonExecution.lean#L147-L149) ist an diese Klasse gebunden. Wie die Dynamik die gewählte Kontaktfläche, Orientierung, den Pilot und den Zeitpunkt selbst auswählt, bleibt eine eigene Frage.
3. CL-328 zeigt zunächst die Grenze der unmodifizierten Dynamik. Ein leerer, unveränderter Platz bleibt leer. Die fest angegebene reversible Kopplung an eine disjunkte Geschwisterspur liefert einen [regional lesbaren Eintrag](../../../PHASE_III/Phase3_0265/FixedRadiativeRecord.lean#L180-L184). Seine Alterskoordinate wandert. Die Region bleibt fest.
4. CL-329 ergänzt einen festen Tausch zwischen Spender L3 und Reserve L0. [`second_inlet_debit` und `inlet_two_records`](../../../PHASE_III/Phase3_0265/PreludeFunding.lean#L58-L85) behandeln zwei vorab vorhandene signierte Eingänge. Keine Neupräparation zwischen den Operationen. Die inaktive Vergleichspräparation mit gleicher Reserve und gleichem Spender bleibt in Stille unverändert. Zwei finanzierte Zyklen rechtfertigen keine unbegrenzte Rücksetzung.
5. CL-330 kontrolliert die Abweichung auf einem endlichen Fenster. Für volle Präparationen $x,y$ am selben Träger, $q_x(j)=u_x i_x(j)$ und die entsprechende Bahn $O$ gilt

$$
\|O^n x-O^n y\|\le\|x-y\|+2\|y\|\sum_{j<n}|q_x(j)-q_y(j)|.
$$

Bei Verfeinerung ist die jeweilige Reduktion aus einem festen Vollzustand zu bilden. Für eine gleichmäßige Aussage über die gesamte Zukunft braucht man auch eine gleichmäßige Kontrolle der Steuerabweichung. [CL-330](../../../PHASE_III/Phase3_0266/StabilityCut.lean#L150-L156), CL-315 und CL-319 trennen diese Aufgabe von endlicher Präfixgleichheit. Geschützte alte Einträge können neben einer späteren Wiederladung bestehen.

### Die stärkste Gegenprobe zur Gleichsetzung von Speicher und Entladung

CL-327 und CL-331 sind Teilresultate. Vor einer Übernahme sind die angegebenen isolierten Quellen unabhängig zu prüfen. Am gleichen Empfängerschritt liegen dieselben Eingangszeichen $(+1,-1)$, derselbe Pilot und dieselbe Gesamtenergie $2\beta^2+3$ vor. Im Vergleichslauf liegt der Spenderanteil an einer passiven Stelle L4.

| Test | Geladener Spender | Energie auf passiver Stelle |
|---|---|---|
| Zwei Einträge über der angegebenen Schreibschwelle | ja | ja |
| Erster lokaler Debit | $\beta^2$ | $\beta^2$ |
| Zweiter lokaler Debit | $\beta^2-\beta^6>0$ | $-\beta^6<0$ |
| Zweiter Eintrag bleibt in der Region lesbar | ja | ja |

[`no_reduced_two_rank_law`](../../../candidates/CL-331/c97581dd4820433ea631ffb93b2707d7/src/FundedTwoRanks.lean#L47-L72) vergleicht **verschiedene Vollzustände**. Die Lage der verfügbaren Energie entscheidet mit. Selbst bei positiver zweiter Abbuchung ist die Reserve unmittelbar nach dem Kontakt, vor Rückkehr und Tausch, $-\beta^3\ne0$ laut [`second_inlet_funded_residual`](../../../candidates/CL-327/9382bbf47798449e8beb9ac331cde739/src/SecondContactBank.lean#L32-L66). Die Unterscheidung zwischen Schreibvorgang, positivem Debit und vollständiger Entleerung gehört ins Fazit.

Der frühere Versuch CL-327 mit Präfix `df8d` liefert eine unabhängige Hürde. Zwei späte B-Zeilen der realisierten H17-Folge haben verschiedene Quadrate. Ein gemeinsamer fester Zeilenfaktor und ein fester Pilot bringen bei leerer Bank und frischer positiver Ladung beide Zeilen durch je einen Kontakt nicht zur vollen Entleerung. Eine zustandsabhängige Übersetzung oder mehrere Kontakte bleiben außerhalb dieses Gegenbeispiels. Das Versuchsregister (siehe [Prüfanleitung](Pruefung.md)) trennt beide Fassungen.

### Energie und Arbeit

CL-316 beschreibt die lokale Graphenergie und eine Dreieingabenprobe mit $0,t,-t$. CL-332 liefert am Kontakt [lokalen Verlust gleich Bankzuwachs](../../../PHASE_III/Phase3_0266/EnergyExchange.lean#L54-L61). Für die gesamte Runde mit Tausch existiert ein [Gegenbeispiel zur Erhaltung dieser Graphenergie](../../../PHASE_III/Phase3_0266/EnergySwap.lean#L82-L86). Die [Gewichtung des Piloten](../../../PHASE_III/Phase3_0266/EnergyExchange.lean#L114-L121) bleibt selbst unter einer Erhaltungsforderung mehrdeutig. In §8 neben die Spalte „Carrier reserve“ deshalb ausdrücklich lokale Bilanz, Erhaltung der Gesamtnorm, ausstehende Materialarbeit und Kosten einer erneuten Aufladung schreiben. Es fehlt eine materiell begründete Hamiltonfunktion mit genau dieser Bedeutung.

## 3 · MI2 und die Messprotokolle

Für [§6.4](../PAPER_E/two_channel_prototype/Manuscript.md#L541-L562) nach dem leeren Startrang setze $A_k=D_A(k)$ und $B_k=1-A_k$. Auf jedem ungefilterten Abschnitt teleskopiert

$$
\sum_{k=a}^{b-1}(B_k A_{k+1}-A_k B_{k+1})=A_b-A_a.
$$

Die Anzahlen der beiden Wechsel unterscheiden sich also höchstens um eins. Das ist bei binärer Exklusivität eine Kontrollidentität für die Auswertung. Der Zahlenwert $C_1$ enthält die zusätzliche Dynamik. Mit beiden Randmitteln $1/2$ folgt für Zeilen und Spalten A, B die **gemeinsame** Häufigkeit

$$
\begin{pmatrix}1/2-C_1&C_1\\ C_1&1/2-C_1\end{pmatrix}
\quad\text{mit}\quad C_1\simeq0{,}232059 .
$$

Jede Zeilensumme ist $1/2$. Bedingte Übergangshäufigkeiten hätten eine andere Normierung. Das ist keine Annahme eines Markow-Prozesses. [CL-331, ideale Folge](../../../candidates/CL-331/c97581dd4820433ea631ffb93b2707d7/src/H17AdjacentMean.lean#L90-L145) und [endliche Installation](../../../candidates/CL-331/c97581dd4820433ea631ffb93b2707d7/src/H17SerialLaw.lean#L66-L84) haben verschiedene Quantoren. Eine endliche Installation bindet nur die tatsächlich gelieferten und abgeschlossenen Paare ihres Fahrplans. Der ursprüngliche leere und mögliche doppelte Beobachtungsrang muss im Messprotokoll sichtbar bleiben.

**Feststehender Strahlteiler.** In §6.1 gilt der Ausschluss gleicher aufeinanderfolgender Marken für die angegebene feste Teilung und das Modell reiner Löschung auf ursprünglichen Indizes. Schon die Folge ABA erscheint nach Löschung als AA. Bei unbekannter Lücke ist die Nachbarschaft daher unbestimmt. CL-306, §6.3 und H.1 rechtfertigen ein Protokoll mit ursprünglichem Index, Herald, beiden Zeiten, Zuordnungsfenster, Bereitschaft, Rücksetzung sowie leeren und doppelten Ausgängen. Hintergrund und Totzeit gesondert messen. Für das rotierende Modell, in dem gleichartige Nachbarn vorkommen, gilt ein anderer Test.

**Datenabgleich.** [Guerreiro et al., Tabelle I](https://arxiv.org/pdf/1204.1712) stimmt mit den zentralen Werten in E überein. Aus den sechs Quotienten folgen $\widehat\alpha=0{,}001259060$ und $0{,}001324058$. Mit den gedruckten gerundeten ersten Einzelraten folgt $0{,}001256844$. Die Messreihen haben verschiedene Nenner. Die abgeleiteten Leeranteile 0,97209 und 0,97365 setzen vergleichbare Raten voraus. Die Aggregate liefern keine paarweise Ereignisfolge zur Prüfung der Vorhersagen. Die Nanosekunde bezeichnet die gewählte Fensterbreite.

**Antwortprinzip.** [Neumaier und Stör, §§4.3–4.5](https://www.mdpi.com/1099-4300/28/11/1265) als Vergleich für die Bedeutung der Antwort eines festgelegten Instruments verwenden. E §7.1–7.3 muss beim Intensitätsvergleich die Eingabemenge, denselben Apparat, dieselbe Zeitbasis, die Ausgabefunktion und die Normalisierung fixieren. Proposition 7.1 testet die gewählte Zuordnung von Abschlussrate und Eingang. Die nichtlineare Kontaktdynamik begründet für sich keine Aussage über die Linearität aller mittleren Antworten. Eine gleichzeitige Realisierung der Vergleichsvoraussetzungen auf dem vollständigen gekoppelten Gerät ist offen.

## 4 · Weitere Revisionen und Grenzen

| Stelle | Präzisierung | Quelle |
|---|---|---|
| §§2.1–2.4 | Quelle, Flug, A/B-Eingänge, Speicher, Pilot und Kontaktzeiten sind bereits spezifiziert. Ergänzen, welche Größen die Kalibrierung festlegt. Die Brücke von A liefert $R^k$, die Wahl der Ablesung und der Buchung bleiben separat. | CL-300, 301, 303, 307, 308 |
| §3, A.1–A.3 | Für jedes endliche Fenster gibt es eine positive gemeinsame Marge. Der Quantorentausch auf alle Zukunft ist unzulässig. Auf der idealen Bahn bei leerem Start, konstanten positiven Preisen und maximalen ganzzahligen Buchungen folgt Preisrigidität. Erhaltene Blockendpunkte allein legen den frühen Kontakt nicht fest. | CL-302, 304, [309](../../../PHASE_III/Phase3_0270/RegisterRigidity.lean#L57-L73), 310 |
| §4, B–E | Für jedes endliche $N$ ist ein geeigneter Fahrplan verfügbar. Den Vorrat, die Kontaktreihenfolge und die Flugkorrektur am Übergang zum H17-Lauf wiederholen. Keine Aussage über denselben endlichen Vorrat für jedes $N$. | CL-324, 325, 331 |
| §§5.1–5.2, F–G | Bei gleichem Momentanenergieverlauf können Ausgänge verschiedene Vorzeichen haben. Regionale Unzugänglichkeit kann mit späterem Kontrast vereinbar sein. Für den ruhenden Messerfolg mit schwachem Eingang die Dauer angeben. Bei festen Vollpräparationen Paarabstand und Ausgangsgewicht nicht verwechseln. | CL-284, 305, 312, 314, 317–320 |
| H.2 | Vier Phasenablesungen mit bekanntem Breitenverhältnis genügen unter affinem Drift. Bei unbekanntem Verhältnis können dieselben beiden Differenzen verschiedene Antwortvorzeichen tragen. Rohzeitmarken auf derselben affinen Karte sind zusätzliche Daten. | [CL-321](../../../PHASE_III/Phase3_0267/ClockRatioBias.lean#L78-L97), [CL-333](../../../candidates/CL-333/5f54d9dc7a904408910a3714a329017b/REPORT.md) |
| H.6 | $I_+,I_-$ in A verwenden zwei Eingaben an einem Analysator. Die beiden Dosen von E verwenden denselben Eingang. Die Einheitsnorm allein erzeugt keine Klickstatistik. | A, Satz 8 und CL-307 |

**Offene gemeinsame Prüfung.** Welches eine Gerät trägt H17-Lieferung, Kontakt, regionale Speicherung, Wiederbereitschaft und ein messbares Energiekriterium unter derselben Entwicklung? Erst mit festgelegter Zuordnung dieses Geräts zu den ausgewerteten Ereignissen wäre die benachbarte Häufigkeit eine Vorhersage für beobachtete Klicks. Die Ergebnisse begrenzen zulässige Antworten bereits erheblich.
