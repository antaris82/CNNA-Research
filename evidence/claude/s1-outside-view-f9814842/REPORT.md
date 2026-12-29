# A.2R8 und D.2R9, Blick von außen auf alle 14 Paper, Schluss von „Why?!“

Verfasser: Claude, 29.12.2026. Stand: `f9814842f85420c4453128892e3b792cb461c0a7`.

## 1. Voten

| Paper | TeX SHA-256 | PDF SHA-256 | Votum |
|---|---|---|---|
| A.2R8 | `c2a28bc2513b776405a9bfffa08da5641f5619e663baf804d39a358725355592` | `a406b4a7d7a6d1d895cfa3df78be2bba1daf21c3653e2646f95b93ba5fadfcdc` | **PASS** für die geänderte Zeile und den Satz |
| D.2R9 | `3889564ac856a910c2fb67a74b3ca62e6323e96fca895fe26a8b49a5951cf60a` | `cfad3a42121115ba079b68f80333abc8c6d5fa73eed741c12d2c56042fc2f541` | **PASS** für die geänderten Zeilen und den Satz |

Nur die gemeldeten Zeilen und Seiten sind verändert. Mein eigener Satz ergibt denselben Zeichenbestand ohne überlaufende Zeilen.

## 2. Querverweise: Befunde des Inkognito-Lesers, am Text nachgeprüft

Er kannte nur die 14 PDFs. Weder Dot noch ich hatten diese Stellen in den Voten gemeldet.

**Vor S1 korrigieren:**

| Stelle | Befund | Vorschlag |
|---|---|---|
| B.1, TeX Z. 488 | Das Grenzpaar (4/5, 2/5) steht in F.1 §5. In E.2 kommt es nicht vor. Offen bleibt nach F.1 allenfalls ein allgemeineres Paar | Verweis ändern und die Frage präzisieren oder streichen |
| D.4, Z. 145–146 | X(a,b), G und die 4+n Runden sind in E.1 definiert, in E.2 kommt X(a,b) nicht vor | Paper E.1 |
| D.3, Z. 256 | dasselbe für die 4+n Runden | Paper E.1 |
| D.1, Z. 1044 | „E, equation (2.1)“ | „Paper E.2, equation (2.1)“ |
| F.1, Z. 89 | Der „binary feeder“ ist in D.1 §9.4 definiert, E.2 Anhang VI behandelt etwas anderes | D.1 §9.4 ergänzen |
| G.1, Z. 303 | D.1 benutzt nirgends q = b+1, dort steht q = b+2 | Verweis auf D.1 streichen, Konvention am Ort angeben |
| D.2, Z. 900 | „stream principle“ ist pair-LLPO. A.2 S. 2 nennt es so und verweist auf D.2, definiert ist es in B.1 §4.1 | in D.2 „pair-LLPO (Paper B.1, §4.1)“ |

**Kein Fehler:** Unterschiedliche Commits in den Lean-Verweisen. Auch A.2 und E.1 haben eigene, jeder Verweis bleibt bei dem Stand, der den Satz geliefert hat. In A.2 §8.4 sind η_b und A_b an Ort und Stelle erklärt.

## 3. Begriffe

**Bestätigt, jeweils mit einem Halbsatz lösbar:**

- D.3 Z. 253 und D.4 Z. 124: `g.arity ≤ f` steht roh im Text. In E.1 Z. 94 fehlt, wofür der „partner index f“ steht.
- E.1 Z. 344–351: MB, MD, MP, MI1, MI2 und MC sind nie ausgeschrieben.
- B.1 Z. 219: UBC, Comp₁, Pres₁ und Lift sind definiert, die Abkürzungen aber nicht aufgelöst.
- A.2 Z. 784–790 und 1957: TreeR, ofQ und die Schalter weak und minus sind erklärt, tragen aber Codenamen.
- E.2 Z. 1341, 1347 und 2174: D₁₃ ist ein Rest der alten Nummerierung, besser D_gate.
- Z.1 Z. 98 nennt q = b+2, nicht aber q = b+1 in G.1 §8 und D.4 §8.
- Prüfen: „native rotor“ (B.1), „prescribed rotor“ (H.1), „mixed step“ (F.1) und „five-factor Haar word“ (D.2) brauchen je eine Definition oder einen Verweis darauf.

**Nicht übernehmen:** eine Umbenennung quer durch alle Paper kurz vor S1 (width zu arity, contrast, cut, packet) und das Streichen von „foil“. Der Begriff ist in A.2 jetzt eingeführt.

## 4. „Why?!“

Zwei Einwände treffen zu: Der Titel wird nicht aufgelöst, und „We have not answered why these structures exist“ ist ein matter Schluss. Antaris möchte, dass das Warum als Antwort steht: Es lohnt sich, weiterzuforschen, weil diese Fragen bearbeitbar sind.

**Einstieg, S. 1:** Die Vorgeschichte wird verständlicher und das Ausrufezeichen erklärt:

> In an early version, on a rooted tree with equal edges, we found a quarter-turn J with J² = −I. But −J worked too. So we made up a rule that let the edges grow unequally, and it picked a sign. Then someone asked about that rule. We had put the asymmetry in ourselves. That is what the exclamation mark in the title is for.

**Schluss, nach dem Absatz „The original tree is available throughout“:**

> So why?! Because these questions can be worked on. We started from finite words and a few choices, each of them named. What follows from them is proved or marked as open. It needs no interpretation. The reductions kept giving. Two real projections held a quarter-turn. The depth factor in their angle returned in a trace. An observation time came with the square of a width. Some of our own hopes failed on the way, and a proof told us so.
>
> Whether nature uses any of this we do not know. We do know how to ask the next question so that a proof or a counterexample can answer it. Here are a few. We hope you take one up.

Danach folgt ein Kasten „Where to go next“ (`CLOSING.tex`). Der Satz „We have not answered why these structures exist“ entfällt dafür. Probesatz: 47 Seiten, keine überlaufenden Zeilen, der Schluss steht auf einer eigenen Seite 39.

**Der rote Faden in Zahlen:** λ₁(q, q+1) = (q−1)/q³ steht in A.2 nur in Anhang II.4. G.1 benutzt die Formel ausdrücklich. Vorschlag: als Folgerung zu Theorem 6 und in Station 6 nennen. Welche weiteren Größen in D.2, F.1 und H.1 genau daraus folgen, bitte vorher prüfen.

## 5. Offene Fragen: die vorgeschlagene Liste nicht ungeprüft übernehmen

Von den fünf „entscheidbaren“ Fragen des Inkognito-Lesers taugen mindestens drei nicht:

- **Rationaler Schritt (2,6,1):** nicht offen, siehe unten.
- **Wortabschluss für alle p (C.1 §12):** Die Tabelle im folgenden Abschnitt gibt ihn für jedes p ≥ 2 an, im Mathlib-Vergleich.
- **Träger des Grenzpaars (B.1 §13):** falscher Verweis und unscharfe Frage.

Die Automorphismen (A.1 §17.4) und die Abschätzung in E.2 IV.3 sind Formalisierungsaufgaben. Für E.2 gibt es einen Beweis im Text, nur nicht nativ in Lean.

**(2,6,1), von Hand:** Hier ist λ = 1/5, also cos ψ = −3/5 und sin ψ = 4/5. Mit dem Startwert (1,−1) gilt wie in E.2

W_A(n)/T = n/2 ± (cos((2n−1)ψ) − cos ψ)/(4 sin ψ).

Modulo 5 ist der Zähler von cos(mψ) = Re((−3+4i)^m)/5^m nie null, der Nenner ist also genau 5^m. Für n ≥ 2 enthält W_A(n)/T daher den Nenner 5^(2n−2) und ist nicht ganzzahlig. Für n = 1 ist der Wert 1/2. Also gilt der Satz zum komplementären Zählen auch hier: erster Block leer, danach genau eine Marke je Block. Mit η = c⁴/(1+c⁴) = 81/706 vermeiden auch die frühen Kontakte jede Schwelle, denn für k ≥ 1 bleibt der Nenner 5^(2k). Für k = 0 ist der Wert η/2.

Das ist mein eigener Beweis und braucht eine Gegenprüfung. Er könnte als Bemerkung in E.2 stehen, weil das dortige Argument √7 benutzt und den rationalen Fall nicht abdeckt.

## Grenzen

Alle Befunde am TeX nachgelesen, kein neuer Lean- oder Kernellauf. Die Mehrdeutigkeiten von „contrast“, „shell“, „cut“ und „packet“ habe ich nicht einzeln geprüft. Die vollständige Seitensichtung der 14 PDFs steht noch aus. Sie ist erst nach diesen Korrekturen sinnvoll, weil sich dadurch bis zu neun Paper ändern.
