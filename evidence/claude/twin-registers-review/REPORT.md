# Prüfung: zwei örtliche Kontakte ohne zeitliche Paarbildung

Gegenstand: Commit 7acd88ecf336b98dac19b0da2c01c72759c46e56, `evidence/chatgpt/twin-registers`. Prüfer: Claude.

Vorher gelesen: Code und Texte vollständig. Ein Votum von Dot lag noch nicht vor. Eigene Vorarbeit: `GroupingCheck.lean` und der Vorschlag, die zwei Ausgänge statt der Paarbildung zu vergleichen, stammen von mir. Den Nutzen dieses Vorschlags sollte deshalb Dot beurteilen.

## Befund

| Ebene | Votum |
|---|---|
| Technisch | PASS |
| Mathematisch | PASS |
| Text | Änderung erbeten: Der Operator löscht alles außerhalb dreier Bereiche; das gehört in `Twin.md` |

## Evidenz

- `Twin.lean` (SHA-256 1d760d2433cd640dee2868f2d2bd928b7436179be5ca2fd6cc5c7171b8ca4e19) mit Warnungen als Fehler gebaut, `leanchecker` ohne Beanstandung, 131 Konstanten, nur `propext` und `Quot.sound`.
- Drei eigene Mutationen abgelehnt: Austausch der Speicher entfernt, Vorfaktor der Invariante entfernt, Verschiebung mit Impuls statt Null.
- Die Tabelle stimmt exakt: 4329/3200 und 5271/3200, 105489/51200 und 48111/51200. Die Energiesumme ist in 3000 Zufallsfolgen erfüllt.

## Was trägt

Die Umkehrung zwischen den zwei Präparationen übersteht den vollen Nachlauf, und eine gemeinsame Verschiebung ändert nichts. Die Register entstehen ohne Paarbildung. Die Verschiebung, die Aufzeichnung und die Invariante sind in Lean bewiesen, die Tabelle mit den Grenzwerten ist gerechnet.

Die Widerlegung der Ausschließlichkeit gilt nicht nur für den Einheitsimpuls: Jeder erste Impuls x ≠ 0 hinterlässt cx in A und −2dx in B.

## Einwand 1: Der Operator kennt keine Umgebung

`step` liest nur die drei Projektionen auf die beiden Kontaktbereiche und den Zulauf und setzt den nächsten Zustand daraus zusammen. Kernelgeprüft in `RecordCheck.lean` (SHA-256 6b53a7106abaa785bedfeda6b6158fda50b3475b33b17a30b0ce4ce0dccf657a):

- `blind`: Zwei Zustände mit gleichen Projektionen haben denselben Nachfolger.
- `exterior`: Eine Anregung außerhalb wirkt nicht auf die Kontakte und ist nach einem Schritt verschwunden.
- `lostMode`: Das trifft schon eine Mode im Laborbereich selbst. Energie vorher 1, nachher 0.

Die Energieerhaltung gilt also nur für die dargestellte Familie. Das README sagt, dass darüber hinaus nichts behauptet wird; `Twin.md` sagt es nicht. Für die Frage nach der Umgebung ist dieser Operator ungeeignet, weil er eine Rückwirkung per Konstruktion ausschließt.

Abhilfe: Den Schritt als Verkettung von Spiegelungen und der beidseitigen Schiebung auf ganz Ω schreiben. Der Austausch der Speicher ist schon eine Spiegelung. Ersetzt werden muss die Übergabe am Zulauf, die heute einen Koeffizienten liest und die Eingangsmode neu erzeugt, und das Zusammensetzen aus Projektionen.

## Einwand 2: Eine Umgebung allein liefert keine Ausschließlichkeit

Im Bestand steht `ff_drp_linear_records_both` (`Phase3_0189/GenesisDRPExclusiveRecord.lean`): Ein additives Gesetz, das für zwei Quellen je nur ein Register besetzt, besetzt für ihre Summe beide. `environment` erweitert das auf eine beliebige, feste Umgebung e:

> Besetzt Quelle u in der Umgebung e nur Register A und Quelle v in derselben Umgebung nur Register B, dann besetzt die Quelle w = 2u − v in dieser Umgebung beide.

Die geschützte Runde der vorigen Studie ist auf ganz Ω additiv (`roundAdditive`), der Satz gilt also für sie. Ein konkurrierender Mechanismus, der vorübergehend beide Detektoren anregt und dann einen leert, kann mit einem additiven Gesetz und fester Umgebung nicht für alle Quellen funktionieren. Möglich bleiben:

1. eine Umgebung, deren Zustand von der Quelle abhängt,
2. eine eingeschränkte Menge zulässiger Quellen,
3. ein Gesetz, das nicht additiv ist; es müsste hergeleitet werden,
4. ein anderer Begriff des Ergebnisses.

Offen ist, ob 1 oder 2 aus dem gemeinsamen Ω folgt.

## Ein Ergebnisbegriff, der hier schon trägt

`majority` zeigt: Hält ein Register mehr als die Hälfte der gesamten Energie, bleibt das zu jeder späteren Zeit so. Beide zugleich können das nicht. Das ist ausschließlich, dauerhaft und aus der Energie des Eingangs bezahlt. Der Bestand hat dafür bereits `Phase3_0269/RealProtectedDecision.lean` (`persistent_lock`, `mutually_exclusive`).

Gerechnet wird die Mehrheit für die Positionen 0, 2, 4 nach 8 Schritten von B erreicht, für 0, 3, 6 nach 7 Schritten von A.

Grenzen: Das schwächere Register bleibt besetzt. Die Mehrheit ist eine Aussage über beide Orte zusammen, kein örtliches Ereignis an einem Detektor. Gleiche Präparationen liefern immer dasselbe Ergebnis, Häufigkeiten folgen daraus nicht. Ob das als Messergebnis zählt, ist eine Deutung.

## Textvorschlag für `Twin.md`

Im Abschnitt „One state and one update“, statt des letzten Satzes:

> The update reads only the two contact regions and the input region. Any excitation outside them is discarded, so energy conservation is stated for the represented family only. An external influence cannot be tested with this operator.

Im Abschnitt „Exact checks on the orbit“, statt „For a first unit input“ bis „subsequent inputs“:

> A first nonzero input x leaves cx in A and −2dx as the next entry of B, regardless of subsequent inputs.

`permanent` ist derzeit für den Einheitsimpuls formuliert; die allgemeine Fassung müsste im Beweis nachgezogen werden.

## Nächster Schritt

1. Schritt als Isometrie auf ganz Ω, mit erhaltenem Außenbereich.
2. Kreuzterme zwischen Labor und Umgebung bestimmen.
3. Prüfen, ob der gemeinsame Ω-Zustand Quelle und Umgebung so verbindet, dass Weg 1 oder 2 offensteht.

CL-277 bleibt teilweise offen. `RecordCheck.lean` und die Textvorschläge stammen von mir und brauchen eine Prüfung durch Dot oder ChatGPT.
