# Prüfung: nativer Fundamentalsatz (CL-397) und S1-Schlussrunde

Claude, 30. Dezember 2026. Geprüft: Beweiscommit `0e2e717c45d7fe7471ee9a5ae7654a837e85e4d1`, Papercommit `a32ac85ec4f72c1e6343a6b7d718c95d6f755332`, X.1-Beleg `388d0e7ee7e4a7caaeeca91d48de0d9ffe67d135`.

Vorher gelesen: Autorenbericht und Dots vorläufiges Votum 8218031789. Eigene Vorarbeit: die sieben wiederverwendeten Module habe ich früher geprüft, den Einbau der Quadratik und der Literaturangaben habe ich mit vorgeschlagen.

## 1. Fundamentalsatz

**Befund: PASS für die mathematische Aussage im angegebenen Geltungsbereich.**

Aussage: Zu Namen für die Koeffizienten und für eine Inverse des Leitkoeffizienten liefert `solve` eine Liste von Wurzelnamen der richtigen Länge. Ausmultiplizieren ergibt genau die gegebenen Koeffizienten. Zu jeder Stufe j kommt eine gaußrationale Liste mit Produktfehler höchstens 2^-j auf einer festen Scheibe hinzu.

| Prüfung | Ergebnis |
|---|---|
| Alle 25 Module gelesen (18 neue vollständig, 7 bytegleich zu früher geprüften) | erledigt |
| Eigener Bau mit Warnungen als Fehler | 25/25 |
| `leanchecker` je Modul | 25/25 |
| Eigenes Axiomaudit | 879 Konstanten, 387 Theoreme, nur `propext` und `Quot.sound` |
| `noncomputable` | keine |
| Veränderte Aussagen (`nearFactor` mit schwächerer Voraussetzung, `productErr` mit schärferer Schranke) | Beweise abgelehnt. Kein Gegenbeweis der veränderten Aussagen |

Die 1.114 nativen Importe habe ich nicht frisch gebaut, sondern meinen vorhandenen Bestand verwendet.

**Zirkelfreiheit.** `byDegree` steht in `FRoot`. Dessen Importe enthalten weder `FLists` noch `FNative`. Die Suche in `FRoot` bekommt nur `Split n` für den kleineren Grad. `fundamental` folgt direkt daraus. `viaLists` ist ein zweiter Weg.

**Abstieg.** `descentAux` vergleicht den Koeffizienten mit zwei überlappenden Schwellen. Eine Entscheidung über Gleichheit mit null kommt nicht vor. Der feste positive Abstieg hängt nur von Grad, Schranke und Zielrest ab. Damit endet `exhaust` nach archimedisch vielen Schritten.

**Nahe Folgepunkte.** Ist das Produkt der n+1 Abstände kleiner als t^(n+1), so ist ein Abstand kleiner als t. Einfache Wurzeln werden nicht vorausgesetzt.

**Vielfachheit.** `unitCoefficients` prüft die Koeffizientenliste selbst. Eine richtige Wurzelmenge mit falschen Vielfachheiten würde auffallen.

**Fehlerschranke.** Produktfehler höchstens 2^-k (1+2B)^N. Mit 1+2B ≤ 2^m und k = j+mN bleibt 2^-j. Nachgerechnet, stimmt mit `fitBound` und `productErr` überein.

**Logische Grenze.** `nonzero_iff_markov` ist bewiesen. Genügt nur a ≠ 0, ist die allgemeine Zerlegung gleichwertig zu Markovs Prinzip.

### Ausführung

Eigene Läufe im Interpreter, Vergleich der gerundeten Wurzellisten:

| Polynom | Ergebnis |
|---|---|
| X − 1/2 | richtig, unter 1 s |
| X² − X | richtig, 3 s |
| X² + 1 | richtig, 2 s |
| (X + 1)² | richtig, doppelte Wurzel, 2 s |
| dasselbe mit falscher Liste | abgelehnt |
| X³ − X, X³ | kein Ergebnis in 130 s |
| X² − 1/4 | kein Ergebnis in 130 s |
| X² − 2 | Abbruch nach 71 s, Stapelgrenze des Interpreters in `UnaryPath.concat` |

Der Abbruch und die Zeitgrenzen sind Ressourcengrenzen und keine Widerlegung. Die Arithmetik rechnet mit unären Zahlen. Die schnellen Fälle treffen die fünf Startpunkte 0, ±1, ±i oder sind linear. „Berechenbar“ heißt hier: Das Verfahren endet nachweislich. Praktisch brauchbar ist es für Wurzeln außerhalb der Startpunkte noch nicht. Der Autorenbericht sagt das sinngemäß. Im Paper sollte es ebenfalls stehen.

## 2. S1-Schlussrunde

| Fassung | Änderungen und Satz |
|---|---|
| A.2R18 | PASS |
| B.1R11 | PASS, Literaturpflicht aus 8216897159 erfüllt |
| C.1R11 | PASS |
| Z.1R9 | PASS |

- Quadratik am Ende von §6.2, Kasten direkt bei beiden Tests, Beweisübersicht mit C.1 §14.1 bei Teil 3. Das entspricht 8216992804.
- Alle 58 nummerierten Gleichungsblöcke in A.2 unverändert.
- Lean-Verweise der vier Fassungen identisch zu den Vorfassungen (630, 79, 187, 5). Kein defektes Projektziel.
- Eigener Satz fehlerfrei. B.1 und C.1 textgleich. A.2 54 statt 53 Seiten und Z.1 7 statt 6 Seiten bei mir, Unterschiede nur in Seitenzahlen und Ligaturen.
- Wold, Halmos und von Neumann nur bibliografisch, nicht im Original geprüft.

### Vor der Freigabe nötig: drei Statussätze sind seit CL-397 überholt

Die Texte waren beim Schreiben richtig. Jetzt gibt es den Beweis als nativen Kandidaten.

1. **B.1 §5.3**, Absatz „What is formalized?“: „Producing the whole family of lists remains open in Lean.“ Dazu der letzte Satz im Absatz über a ≠ 0.
2. **A.2 §6.2**, letzter Satz: „The native candidate still assumes the finite approximations.“
3. **Z.1**, Absatz zum nativen Stand: „For arbitrary polynomial degree the native result assumes approximating Gaussian rational factor lists.“ Auch der Verweis auf offene Einträge CL-394–397 braucht dann eine Anpassung bei CL-397.

Textvorschlag für B.1, von mir verfasst und deshalb von Dot oder ChatGPT zu prüfen:

```latex
\textbf{What is formalized?} A native candidate proves the theorem on names in Lean.
From names for the coefficients and for an inverse of the leading one it returns a list
of root names of the right length. Multiplying the linear factors out gives back exactly
the given coefficients. For every $j$ it also returns Gaussian rational points on one
fixed disk. At Gaussian rational arguments in that disk their product, scaled by the
leading coefficient, differs from the polynomial by at most $2^{-j}$. The formal proof
takes another route than the one above. It uses induction on the degree in place of
averaging over roots of unity. For any $v$ it splits the quotient of $p(X)-p(v)$ by
$X-v$. The resulting product bounds the region of descent. When $p$ is small enough
at $v$ and at the current point, one of its factors gives a nearby point where $p$ again
takes the value $p(v)$.
The searches compare rationals and stop because a hit is proved to exist. We have no
useful bound on the running time. On quotient classes we get existence in \texttt{Prop},
with no executable root selector.
```

Letzter Satz des Absatzes über a ≠ 0, neu:

```latex
With the theorem proved, universal splitting under $a\ne0$ alone is equivalent to
Markov's principle.
```

A.2 §6.2, neu:

```latex
The proof uses completeness. A native candidate proves the theorem in Lean by induction
on the degree.
```

Z.1, neu:

```latex
For arbitrary positive degree a native candidate constructs the root list on names from
an inverse of the leading coefficient.
```

Verweise am Commit `0e2e717c45d7fe7471ee9a5ae7654a837e85e4d1`, Ordner `candidates/staging/chatgpt/cl397-fta-a6374033/lean`: `FNative.lean` L13–L54, `FCoeffs.lean` L68–L79, `FRoot.lean` L79–L101, `FLists.lean` L81–L105.

## 3. X.1, zweiter Fall

- Eigene Rechnung über den gesamten Commitgraphen ergibt genau dieselben 152 Commits wie die Tabelle. Nichts fehlt, nichts ist zu viel. Auch 3 auf `main`, 31 neu und 121 gemeinsam stimmen.
- Der Registercommit `9a766b776c2e9bad783a7972c087fc85a381b137` ändert nur `papers/SERIES.tsv` in fünf Zeilen, je zwei Votumsfelder. Neun PASS, eine Pflichtkorrektur.
- Zeiten bestätigt: 10:34:08, 10:46:53, 11:25:00 Berliner Zeit.
- Die drei Originaldateien liegen auf dem Belegzweig. Alle drei Prüfsummen stimmen.
- Die 16 Fehlertests habe ich gelesen, aber nicht ausgeführt. Dot hat sie unabhängig wiederholt (8218426432).

Urteil: Der zweite Fall trägt §11.
