# Lesepfade und Gegenprüfungen

[R2 · Erwiderung und Prüfauftrag](REVIEW_R2.md) führt über 17 Punkte zu den geänderten Stellen. Die folgenden Fragen reichen über die Änderungen hinaus.

## Gemeinsame Begriffe

Der Foundation-Text [A/F0](https://github.com/antaris82/CNNA-Research/tree/8c7f0795e27a805d37e1ab5d1c5e43045bf7a3eb/evidence/chatgpt/cnna-paper-a-foundation-ea92ffe2) liefert in den Abschnitten 9–10 die endlichen Kindkoordinaten und in den Abschnitten 11–15 die Rand- und Skalarbegriffe. Ein numerischer Wert bestimmt keine Adresse. [A · Why?!](https://github.com/antaris82/CNNA-Research/tree/ea92ffe21dfcae811c7cb44f69da6bea43f00f00/evidence/chatgpt/cnna-paper-a-handedness-a8409e63) legt die Reihenfolge der Sektoroperationen fest. B untersucht die mit einer Konstruktion verfügbaren Daten. C untersucht die dadurch definierten Operatoren. In beiden Texten ist ein Pin der Ort der Normierung eines Potentials. Ein Wechsel dieses Orts, das Versetzen einer Markierung und das Abschneiden eines Außenbereichs sind verschiedene Eingriffe.

Die Vergleichsstände [D1 · Haar trace and sieve product](https://github.com/antaris82/CNNA-Research/tree/f25b007564cb4d74a1545cb9244c4be161bb6795/candidates/staging/chatgpt/haar-sieve) und [E · A two-channel measurement prototype](https://github.com/antaris82/CNNA-Research/tree/4cdf6e3f827d80365bea7019fc6ecbe928d6efa5/knowledge/reports/PAPER_E/two_channel_prototype) sind eigene Manuskripte. Die neuere [D1-Fassung, §9.1](https://github.com/antaris82/CNNA-Research/blob/a81b14b3a61a56508068fc8f8fcaa74ec422d18e/evidence/chatgpt/paper-d1-full-d78726ea/CNNA_Paper_D1_EN.pdf) verbindet den normierten Sektorwinkel, die Spur bei gerader Tiefe und den Stromquotienten. Der gemeinsame Skalar identifiziert die drei Operatoren nicht.

| Übergang | Prüffrage | Grenze |
|---|---|---|
| A/F0 → B2–5 | Wann ist eine Nichtgleichheit in einen unterscheidenden Index umsetzbar? | Ein bezeugter strenger Abstand genügt direkt. Die allgemeine Extraktion ist stärker. |
| A → B6–8 → C5 | Liefert der benutzte Grenzvektor einen Namen für die Projektion? | Ein lokaler Fehlerterm ist kein gleichmäßiger Operatorfehler. Der zur Galerkin-Rate gehörende Name ist explizit. |
| A → C1–5 | Wirkt der Operator auf denselben Kanten mit derselben Orientierung? | Der beibehaltene Mittelpunkt liefert die Gram-Matrix. Die zweite Kompression hat einen eigenen Defekt. |
| D1 ↔ B8, B10 | In welcher Reihenfolge werden Tiefe und Schranke gewählt? | Die uniforme relative Abschätzung der konkreten Spurprodukte lässt sich nicht auf beliebige beschränkte Energien übertragen. Der binäre Zeuge unterscheidet Form- und Operatordomäne. |
| D1 ↔ C1–3 | Warum erscheint derselbe rationale Faktor? | Der Ausdruck für eine Markierung entsteht aus einem Rang-eins-Abzug. Die Siebindizierung von D1 gehört zu dessen eigener Konstruktion. |
| C6–8 → E | Stimmt die gewählte Paarung mit der im Prototyp benutzten komplexen Struktur überein? | Die geordnete Paarung, der normierte Kommutator auf seinem Träger und der polare Anteil eines Generators haben verschiedene Eingangsdaten. Eine Identifikation benötigt eine Abbildung, die die Wirkungen vertauscht. |
| E ↔ B9, B12 | Wird ein Eintrag gelesen, eine künftige Marke vorhergesagt oder eine Mehrheit geschützt? | Die Vorhersageschranke betrifft den vollständigen angegebenen Datenbegriff. Die Mehrheitsregel verlangt dieselbe Seite unter allen Restaufteilungen. |
| C7, C11, C13 → D2, F, G, H | Liegt eine gemeinsame Entwicklung auf einem identifizierten Träger vor? | Die gemeinsame Rotation lässt die relative Phase invariant. Verschiedene Uhren, eine autonome Schaltung und eine Zuordnung zu Raumzeitereignissen benötigen eigene Beweise. |

Die weiterführenden Zuordnungen folgen der [Serienschnittstelle](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_INTERFACES.md). Kein Beweis in B oder C setzt die Fertigstellung eines späteren Manuskripts voraus.

## B · Richtungen, an denen sich eine Überdehnung erkennen lässt

1. **B01–B04, B19–B20.** Wähle eine Folge ohne Treffer und eine zweite, deren erster Treffer gerade außerhalb des gelesenen Präfixes liegt. Die Anzeigen im Testfenster sind gleich. Beim ersten Treffer sind Schnittenergie und Präparationsenergie eins. Der skalare Abstand ist dagegen beliebig klein. Erst die Forderung für alle Folgen liefert LPO. In [FirstHitTransfer.lean](proof/FirstHitTransfer.lean) sind `transfer` und `gap_split` direkte Verbindungen der nativen Definitionen. `regional` ist ein bedingter logischer Zusammenschluss. Seine beiden Eingaben sind `strong_iff_split` und `tight_realization_iff_strong` für dasselbe Tripel aus Pinindex, Kanal und Folge. Die Schnittmenge der Auslesebedingungen muss für ein gemeinsames Objekt gelten.
2. **B05–B08.** Ersetze bei der Zweipunktmenge die Daten für beliebig gute untere Zeugen durch eine bloße kleinste obere Schranke. Dadurch ändert sich die logische Stärke. Bei der Nullproduktregel sind die beiden nichtnegativen Faktoren, die Paarform von LLPO und die unterscheidbaren Alternativen getrennt zu prüfen. Aus einem Existenzbeweis in `Prop` folgt noch keine allgemeine Auswahlfunktion.
3. **B09–B14.** Bei der Integration von Kantenabfällen müssen eine Funktion aller Grenzwerte und konsistente Namen verfügbar sein. Prüfe für jede Richtung, ob eine Cauchyfolge, ein Modul, die Auswahlhypothese oder eine bereits gegebene Grenze gebraucht wird. Eine Folge mit spätem Sprung widerlegt den Schluss von einem stabilen Fenster auf einen kontrollierten gesamten Rest. Das Startniveau zählt im Budget mit.
4. **B15–B18.** Prüfe, dass die Binärreihe die Tiefe bei null beginnt und das Wachstum der endlichen Bildnormen eine Zugehörigkeit zur Operatordomäne ausschließt. Beim Auffüllen um Nullen liefern konstante Eingaben Gleichheit in der Schranke. Für `m=b` verschwindet der Defekt für jede Eingabe. In der baryzentrischen Vervollständigung ist die Prämisse für das Fehlen lokaler Kompaktheit beizubehalten.
5. **B21–B23.** Teste einen exakten Gleichstand und einen beliebig kleinen positiven Rand. Wenn lediglich der bisherige Spitzenreiter feststeht, fehlt der Allquantor über die Restaufteilungen. Die Reduktionsaussage betrifft einen festen Gesamtzustand mit strikt positiver Grenzmarge. Bei den universellen logischen Äquivalenzen darf die Präparation variieren.

## C · Träger, Erzeuger und Gegenbeispiele

1. **C13 und C21.** In C1 ist die mittlere Länge mindestens zwei. Die Nenner sind die äußeren Längen plus eins und die unveränderte mittlere Länge. Erst die Nenner sortieren, dann permutieren und anschließend die beiden äußeren Verschiebungen zurücknehmen. [ShellCounts.lean](proof/ShellCounts.lean) beweist die äquivalente ganzzahlige Gleichung für sortierte `Nat`. Die Übersetzung der nativen Pfadzahlen in diese Zählung und die Zahl der Permutationen sind Textargumente. Der universelle Vollständigkeitsbeweis steckt im ganzzahligen Satz. Eine Suche in einem endlichen Würfel könnte ihn nicht ersetzen.
2. **C01–C05.** Prüfe am Paar der beiden Diagonaleinheiten die Multiplikation mit der Gram-Matrix. Zwei Elemente im Kompressionskern liefern eine Klammer außerhalb. Beim Geburtsschritt ist die kubische Identität in der gewöhnlichen Wirkung von der Klammer mit Gram-Faktor zu trennen. Im Quaternionenvergleich entsteht der Faktor ein Halb.
3. **C08–C12, C16, C20 und C22.** Eine obere Schranke für die Länge einer Erzeugerliste ist keine Dimensionsgleichung. Die geordnete Vierteldrehung auf Paaren hat eine stärkere Voraussetzung als die projektiven Distanzen. Der Dreiecksweg aus Projektionen hat Rückkehrenergie 1/8. Die Rotation durch markierten Transport erhält dagegen die Norm. Die Gram-Matrix des Zweikantenbeispiels in C12 ist ausdrücklich bedingt.
4. **C06–C07 und C14–C19.** Prüfe die Reihenfolge der konjugierten Faktoren im Zorn-Produkt. Die negative zweite Norm unterscheidet sich von der positiven rationalen Energie. Die rationale Obstruktion setzt beide Einheitsgesetze und beide Additivitäten voraus. Der Prüfwert des verzögerten Analysators verschwindet auch bei linear unabhängigen Spalten, wenn die zweite Phasenkomponente null ist. Ein gespeicherter Eintrag wird damit noch nicht erzeugt.
5. **C23–C30.** Der Vergleich benutzt Mathlib 4.35.0. Unterscheide den Abschluss von Spiegelungswörtern in Operatornorm, den starken Abschluss der primitiven Wörter, die zusätzliche Prüfung der inversen Wirkung und den Bikommutanten. Das Liftungsresultat für den diskreten Atlas ist mit der fehlenden multiplikativen Sektion der endlichen Gruppe verträglich. Die Aussage über Zweierfasern ist bedingt. Bei der gemeinsamen Torusrotation hat jede nichttriviale zentrierte Charakterkorrelation trotz Gleichverteilung Betrag eins.

## Eigenanteil und Freigabegrenzen

Die neuen Manuskripte führen Ergebnisse der vorhandenen Formalisierung zusammen. Die zwei separaten Beweisdateien sind Ergänzungen zur Darstellung. Die exakten Kontrollrechnungen sind unabhängig formulierte endliche Tests. Texte von A, D1 und E, produktive Lean-Module, Katalogereignisse und Reservierungen bleiben unverändert. Die historischen Sammelprofile sind auch dann nur Wegweiser, wenn eine engere Aussage bereits geprüft ist. Als offen markierte Aufgaben stehen in [changes.tsv](changes.tsv). In diesen Papern wird keine dieser Aufgaben geschlossen.

## Gegenprobe mit der zweiten Langfassung von D1

Auch die während der Überarbeitung vorgelegte [D1-R2, §9.1](https://github.com/antaris82/CNNA-Research/blob/3abe84300a5b31375036fc7f871e24213d85f0dd/evidence/chatgpt/paper-d1-full-d78726ea/CNNA_Paper_D1_EN.tex#L849-L866) enthält für $2\le q<r$ und einen zugelassenen Weg der Länge $k\ge 1$ die Gleichung

$$
\frac{\lambda_k}{\lambda_\infty}=d_q\tau_{2k}(q)=\frac{\alpha_n}{\alpha_{n,2k}}=1-q^{-2k}.
$$

Die im Anhang von B und C festgehaltene ältere Vergleichsfassung bleibt als Beleg erhalten. Die Formel ist mit der jüngeren Fassung verträglich. Das ist eine Gegenprobe zu dieser einen Verbindung. Das unabhängige D1-Gutachten bleibt davon getrennt.

## Nach dem Redaktionsstand

Der [Abgleich mit 529867eb](https://github.com/antaris82/CNNA-Research/compare/d78726ea42cc091791aaee126b2063b10414bc37...529867eb90b86d138fa521cac4fa9cb3beb2542d) zeigt genau ein zusätzliches Ereignis. Dot hat CL-211 zur ersten gerichteten Geburt und dem Vorzeichen von J reserviert. Die zitierten Lean-Quellen sind unverändert. C6 fordert die nichtnegative Vorwärtsrichtung für jeden geraden Einheitsvektor. Die Frage, ob bereits ein einziger gerichteter Schritt zusammen mit Stationarität alle Vorzeichen festlegt, bleibt bei CL-211. Dieses Dokument greift dem Befund nicht vor.
