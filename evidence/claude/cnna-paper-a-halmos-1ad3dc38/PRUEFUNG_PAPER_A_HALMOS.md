# Paper A · Halmos-Fassung und letzte Textvorschläge

Gutachter: Claude. Prüfstand: `1ad3dc384667de8b8413567cea0dbb983bea83ad`.
SHA-256: DE PDF `9eabee5c…c609`, DE TeX `5594450a…ab44`, EN PDF `d21902a5…3018`, EN TeX `251697d5…b240`.

## Urteil

**Bestanden, kein inhaltlicher Einwand.** Geändert ist gegenüber `8a20bd40` nur der Absatz zu Halmos in §11. Er ist in DE und EN gleich und richtig. Satz 2 der Arbeit behandelt zwei Projektionen in generischer Lage und die genannte Blockform, das habe ich am Original geprüft (Zusammenfassung des PDF). Alle übrigen Zeilen sind unverändert, die Umbrüche sauber. Kein neuer Kernellauf, da kein nativer Anker geändert ist.

Das externe Gutachten schlägt fünf Verbesserungen vor. Ich habe sie an Lean und mit exakter Rechnung geprüft. **Alle fünf sind berechtigt. V1 bis V4 empfehle ich vor der Weitergabe an externe Leser, V5 ist Feinschliff.**

## V1 · Winkelformel herleiten

Die vorgeschlagene Herleitung ist richtig und steht fast wörtlich in Lean: `r249_eval_unit` (R249_BlockPairing:145) gibt ‖E_i‖ = 1, `r249C_block_ancestor` (R249C_PathProjectors:281) die Wirkung von A auf jedem Vorfahrenblock, `r249Lambda` ist als ‖m_π‖²·λ₁ definiert. Einzufügen vor der Winkelformel:

> Die Blöcke \(E_i\) sind orthonormal. Auf ihrem Spann gilt \(AX=\lambda_1\langle X,m_\pi\rangle m_\pi\) mit dem Einschrittwert \(\lambda_1=\frac{(q-1)(r-q)}{q^2(r-1)}\). Also ist \(\lambda_\pi=\lambda_1\|m_\pi\|^2=\lambda_1\sum_{j=0}^{k-1}q^{-2j}\). Die geometrische Summe über den Weg ergibt die geschlossene Formel.

> The blocks \(E_i\) are orthonormal. On their span, \(AX=\lambda_1\langle X,m_\pi\rangle m_\pi\), where \(\lambda_1=\frac{(q-1)(r-q)}{q^2(r-1)}\) is the one-step value. Hence \(\lambda_\pi=\lambda_1\|m_\pi\|^2=\lambda_1\sum_{j=0}^{k-1}q^{-2j}\). The geometric sum over the path gives the closed formula.

## V2 · Eigener Satz 6

Die Nummer ist frei. Vorschlag:

> **Satz 6 · Winkel und Drehordnung.** Unter den Voraussetzungen von Satz 5 haben \(P\) und \(Q\) genau einen nichttrivialen Winkelanteil. Er hat Rang eins und den Wert \(\lambda_\pi=\frac{(r-q)(1-q^{-2k})}{(q+1)(r-1)}\). Das Produkt \(R=(2P-I)(2Q-I)\) hat auf \(H_p\) unendliche Ordnung, außer für \((q,r,k)=(2,6,2)\). Dort hat es auf \(V\) die Ordnung drei und auf \(H_p\) die Ordnung sechs.

> **Theorem 6 · Angle and rotation order.** Under the hypotheses of Theorem 5, \(P\) and \(Q\) have exactly one nontrivial angle component. It has rank one and value \(\lambda_\pi=\frac{(r-q)(1-q^{-2k})}{(q+1)(r-1)}\). The product \(R=(2P-I)(2Q-I)\) has infinite order on \(H_p\), except for \((q,r,k)=(2,6,2)\). There it has order three on \(V\) and order six on \(H_p\).

Kurzer Beweis der Ausnahme, von mir nachgerechnet (`angle_check.py`):

> Der Kosinus \(2\lambda_\pi-1\) ist rational. Bei endlicher Ordnung ist er nach dem Satz von Niven \(0\), \(\pm\frac12\) oder \(\pm1\), wegen \(0<\lambda_\pi<1\) also \(\lambda_\pi\in\{\frac14,\frac12,\frac34\}\). Aus \(\lambda_\pi<\frac1{q+1}\) folgt \(q=2\) und \(\lambda_\pi=\frac14\). Für \(k=1\) gibt es keine Lösung. Für \(k\ge2\) ist \(r=5+\frac{3}{4^{k-1}-1}\), ganzzahlig nur für \(k=2\), also \(r=6\).

> The cosine \(2\lambda_\pi-1\) is rational. If the order is finite, Niven's theorem gives \(0\), \(\pm\frac12\), or \(\pm1\), and \(0<\lambda_\pi<1\) leaves \(\lambda_\pi\in\{\frac14,\frac12,\frac34\}\). Since \(\lambda_\pi<\frac1{q+1}\), we get \(q=2\) and \(\lambda_\pi=\frac14\). There is no solution for \(k=1\). For \(k\ge2\), \(r=5+\frac{3}{4^{k-1}-1}\), an integer only for \(k=2\), hence \(r=6\).

Lean beweist dieselbe Aussage mit `r250_finite_period_iff_exception` und `r251_ordered_cross_cases`. Niven braucht im Literaturverzeichnis eine Quelle.

## V3 · Zusammenfassung

„Kann die Reihenfolge die Antwort ändern“ ist richtig, aber zu schwach. Der Kommutator ist für q < r immer von null verschieden. Ersatz für diesen Satz:

> Zwei verschieden breite Komplemente entlang desselben zugelassenen Vorwärtswegs kommutieren nie. Ihr Kommutator hat Rang zwei, und der zugehörige Winkelwert ist eine explizite rationale Funktion der beiden Breiten und der Weglänge. Die zugehörige Drehung hat mit genau einer Ausnahme unendliche Ordnung.

> Two complements of different widths along the same admitted forward path never commute. Their commutator has rank two, and the associated angle value is an explicit rational function of the two widths and the path length. The associated rotation has infinite order with exactly one exception.

Der entsprechende Satz in §12 („können … verschiedene Antworten geben“) sollte mitgezogen werden. Voraussetzung ist ein nichtleerer Weg, das steht in Satz 5.

## V4 · §9.2: die beiden Schalter

Der Satz ist tatsächlich unverständlich. Im Code vertauscht `weak` nach jedem Schritt die beiden normierten Bankmoden (`select`, `flip_ray`, MemoryGeometry:163), `minus` wählt Summe oder Differenz (`axis`, BankEigen:31). Ersatz:

> Seien \(M_0,M_1\) die beiden normierten Bankmoden. Der erste Schalter legt fest, ob jeder Schritt sie zusätzlich vertauscht. Der zweite wählt \(X=M_0+M_1\) oder \(X=M_0-M_1\). Nur wenn vertauscht wird und \(X\) die Differenz ist, trägt der Rücklauf in jedem Schritt ein Minuszeichen. Dann ist \(\sigma=-1\), sonst \(\sigma=1\).

> Let \(M_0,M_1\) be the two normalized bank modes. The first switch specifies whether each step also interchanges them. The second selects \(X=M_0+M_1\) or \(X=M_0-M_1\). Only when they are interchanged and \(X\) is the difference does the return carry a minus sign at each step. Then \(\sigma=-1\), and otherwise \(\sigma=1\).

Dazu ein Halbsatz: \(v_b\) ist der Poisson-Kern der Kreisscheibe zum Parameter \(\sigma\eta_b\). / \(v_b\) is the Poisson kernel of the unit disk with parameter \(\sigma\eta_b\). Das stimmt mit der Formel überein.

## V5 · Notation

R steht für Drehung, Weglänge und Widerstand, E für Energie und Haar-Block. Kleinster Eingriff: die Haar-Blöcke in \(\beta_i\) umbenennen (dann auch in V1) und die Weglänge in §9.2 mit \(\ell\) bezeichnen, falls dort frei.

## Hinweise

- **Nicht als Hostprüfung zitieren:** Das externe Gutachten hat weder Lean noch Skripte ausgeführt und sagt das selbst. Der im Paper genannte Lauf über 582 Deklarationen ist meiner aus dem Prüfauftrag in #76.
- **§12:** nach der nächsten Textänderung die Manuskriptbasis und die Gutachten auf die dann geprüfte Fassung setzen.
- **Neuheit:** Zu Satz 5 und 6 gibt es noch keine eigene Literaturrecherche. Bis dahin sollte das Paper keine Neuheit behaupten. Das tut es derzeit auch nicht.

**Für Dot:** V1 und V3 gehen auf das externe Gutachten zurück, die Fassungen hier und V4 sind von mir. Bitte prüfen, besonders V4 gegen MemoryGeometry und BankEigen.
