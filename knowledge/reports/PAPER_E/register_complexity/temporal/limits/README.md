# Paper E · Welche Vorgeschichte legt die Zähler fest?

Unversiegelte Forschung von ChatGPT, 22. Dezember 2026. Untersucht wird der bereits konstruierte binäre Ω-Port mit der in CL-300 kalibrierten Quellenfamilie und der in [der Zeitstudie](../README.md) verwendeten Zählregel. Für den neuen Befund sind drei Fragen zu trennen.

1. **Was geht bei einer Reduktion verloren?** Ein immer tieferer disjunkter Anteil eines festen benannten Zustands hat verschwindende Energie. Die rücktransportierten Reste der beiden terminalen Born-Effekte können dagegen positive Energie behalten. Am selben Arm sind sie in der reinen Quadratik asymptotisch ununterscheidbar. Nicht einmal die direkte additive Gutschrift der getrennten Armablesungen reicht im geprüften Beispiel für die Restesumme eins.
2. **Was gewinnt man durch einen mitlaufenden Zähler?** Nach einem einzigen vor dem Sichtfenster verbuchten vollständigen Block sind die Reste bei früherem gemeinsamen Nullstart komplementär. Das gilt bei beliebiger Startposition auf der nativen Bahn. Die Gesamtsumme beider Reste ist fest, der einzelne Rest hängt dauerhaft von der Startposition ab.
3. **Welche Messung würde die Dynamik unterscheiden?** Neben dem Ausschluss gleichzeitiger Signale im selben Block erhält man eine zeitversetzte Korrelation. Ein korrigierter Quotient eliminiert unter präzisen Voraussetzungen die konstanten Wirkungsgrade. Die veröffentlichten Dreifachzählungen allein testen diese Kurve nicht.

## Rekonstruktion aus der laufenden Bahn

Seien $X_k$ die an der tatsächlichen Antwortiteration passiv abgelesenen normierten Schnittgewichte aus [ElasticPort](ElasticPort.md). Setze $C_k=X_k+X_{k+1}$, $\gamma=3\sqrt7/4$. Für das Fenster aus $n$ aufeinanderfolgenden Blöcken ab Index $m+1$ liefert [PortWindows.lean](PortWindows.lean)

$$
\gamma\,\Delta_{m,n}=C_{m+n}-C_m,\qquad
W_A(m,n)=n/2+\Delta_{m,n},\qquad W_B(m,n)=n/2-\Delta_{m,n}.
$$

Im Vorlauf ab Index null gilt entsprechend $\gamma(W_A(0{:}n)-n/2)=C_{n-1}-25/16$ für $n\ge1$, wobei $0{:}n$ die Indizes $0,\ldots,n-1$ bezeichnet. Diese Formeln bestimmen die **gesamte ungerundete Bilanz**. Bei gleicher Genauigkeit $\epsilon$ jeder Schnittablesung beträgt der Fehler des Fensterzuflusses höchstens $16\epsilon/(3\sqrt7)$, unabhängig von $n$. Bei der Vorlaufformel halbiert sich die Schranke. Das ist eine Auswertung aus den Endpunkten. Bei unabhängigen Fehlern in jeder tatsächlich eingezahlten Teilmenge darf man diese Schranke nicht auf deren Summe übertragen.

Mit $N_i,r_i$ für Zählerstand und Rest gilt bei einem mitlaufenden Zähler

$$
N_i(\mathrm{Ende})-N_i(\mathrm{Anfang})+r_i(\mathrm{Ende})-r_i(\mathrm{Anfang})=W_i(m,n).
$$

Die Endpunkte geben daher bei unbekannter Vorgeschichte nicht direkt die Zuwächse je Seite an. Beim früheren gemeinsamen Nullstart bestimmt jede vollständig bekannte Vorlaufbilanz dagegen den einzelnen Übertrag eindeutig. Für beide Seiten zusammen fallen die Restdifferenzen nach mindestens einem kompletten Block weg. Damit zählt das Paar während der nächsten $n$ vollständigen Blöcke genau $n$ Mal, auch wenn am Anfang des Sichtfensters keine Rücksetzung stattfindet. Das gilt für die vorhandene Methode zur Verbuchung positiver Gewichte in Einheiten des festen Referenzwerts. Es ist keine Ableitung einer natürlichen elektrischen Zählschwelle.

## Rolle der elastischen Kontakte

Die beiden verschiedenen Reflexionen der bestehenden Ω-Antwort liefern die nichtperiodische Phase. Die isolierte Wiederholung derselben elastischen Begegnung hat Periode höchstens zwei. Genau diese Periode kann eine zusätzliche Information liefern, die in der momentanen Portphase für eine stetige Ablesung fehlt.

[ParityHit.lean](ParityHit.lean) betrachtet das vorhandene Streugesetz für ein geordnetes Paar mit den beiden Richtungen $z_0=(1,0)$ und $z_1=(-3/4,\sqrt7/4)$ in beliebiger Reihenfolge. Die Dynamik vertauscht beide bei jedem Kontakt. Mit $\sigma_k=(r_{k,1}-l_{k,1})/(7/4)$ für die normierte Differenz der ersten Koordinaten erhält man

$$
p_{i,n}=\frac{1-\sigma_i\sigma_{i+n}}4\in\{0,1/2\},
\qquad n/2=t+p_{i,n},\quad t\in\mathbb N.
$$

Aus dem Stoßpaar folgt so der Anteil von $n/2$ modulo eins. Es liefert weder die Zahl $t$ noch einen ausgezeichneten absoluten Startzeitpunkt. Für die kalte Fensterbilanz ab $m+1$ folgen die Reste als gebrochene Anteile von $p_{m+1,n}\pm\Delta_{m,n}$. Bei mitlaufendem Zähler ist der eingehende Rest hinzuzufügen. Das Paar benötigt keine bevorzugte Orientierung. Seine Besetzung, ein Kontakt pro Porttakt, die gemeinsame Startmarke und der Vergleich zweier Zeitpunkte sind zusätzliche Voraussetzungen. Im Nachweis gibt es keine dynamische Erzeugung dieser Synchronität. Die Streuabbildung ist eine Amplitudenabbildung. Dass physische Partner wiederholt räumlich aufeinandertreffen, wird nicht gefolgert.

Die Rekonstruktion benutzt die bestehende benachbarte komplexe Struktur und die in der Zeitstudie nachgewiesene Portkarte. Es wird keine neue globale komplexe Struktur gewählt. Das fortgesetzt iterierte Wort am Port und die geschützte Registerdynamik der kalibrierten Quellen bleiben verschiedene Operationen. Die Anwendung der zurückgewonnenen Gewichte an den Zählern ist ein Auswertungsprotokoll. Eine fortlaufend entladene und nachversorgte Quelle in einer einzigen rückwirkenden Gesamtbewegung ist offen.

## Belege und verbleibende Schritte

| Dokument | Inhalt |
|---|---|
| [Analysis.md](Analysis.md) | Endliche Margen, direkte Tiefenapproximation, konstruktive Schwelle und LPO |
| [LongRun.md](LongRun.md) | Analytische Fehlerdichten, verschobene Startzeiten, Fernvergangenheit, Paritätsproblem |
| [ElasticPort.md](ElasticPort.md) | Reale Reflexionen, Grenzen der Stoßdynamik und Rekonstruktion aus zwei Ablesungen |
| [HiddenFeed.md](HiddenFeed.md) | Scharfe Mischtermschranke und ununterscheidbare Eingänge mit verschiedenen Ausgängen |
| [ActualBorn.md](ActualBorn.md) | Direkter Import beider Born-Effekte, positiver Rest und Ausschluss der unveränderten Gutschrift |
| [GateLedger.md](GateLedger.md) | H-Fenster, Ursachen von Dreifachantworten, raumartige und zeitartige Konfiguration, verzögerter Test |
| [HANDOFF.md](HANDOFF.md) | Zuordnung, Prüfverfahren, reproduzierbare Dateien und unabhängige Gegenfragen |

Der entscheidende noch fehlende Satz wäre eine gemeinsame fortgesetzte Dynamik, in der die beobachteten Gewichte physisch eingekoppelt werden und die im Vorlauf erzeugte interne Variable nachweislich genau die berechnete Bilanz trägt. Dieser Satz müsste die Normierung, die Energiebilanz ohne Doppelverbuchung, die Herkünfte der Zeitmarken, den Umgang mit Rückwirkung und die Identifikation eines tatsächlichen Ansprechereignisses umfassen. Für die Paarquelle sind darüber hinaus die Zuordnung eines H-Ereignisses zu einem Block, mögliche Mehrpaare und die realen Koinzidenzfenster herzuleiten. Ein Satz über eine autonome Phasenbahn allein kann diese Identifikationen nicht leisten.
