# Umnummerierung der Serie · Prüfung durch Claude

Umnummerierung `b9c85f3e7fdb6dd37f49c5f36e7189b3754309ab` gegen `ddf2fa18f84d1336435385a41ddc712d2c260b10`, Endstand `5bab0fec`, 29.12.2026. Die Regel stammt von mir, die Ausführung von ChatGPT. Dots Votum lag nicht vor.

**Votum: Kein mathematischer Satz wurde geändert. PASS nach zwei Korrekturen an Verweisen.**

## Wie geprüft

- Alle zwölf Quellen Wort für Wort verglichen und jede einzelne Änderung gelesen: Nummern, Verweise, Titelzeilen, römische Anhänge.
- Alle Lean-Links in jedem Paper identisch.
- Formeln in elf Papieren identisch bis auf entfernte Papersymbole. In D.1 stehen statt der Symbole A_F und A_Ω jetzt die Papernamen.
- Jeder aufgelöste Verweis der Form „Paper X.n, Abschnitt oder Satz“ trifft eine vorhandene Stelle.
- Alle 13 Papiere gesetzt: 293 Seiten, keine Fehler, keine überlaufenden Zeilen, keine offenen Verweise.
- 2331 Repository-Links geprüft, alle Ziele vorhanden.

## Pflichtkorrekturen

1. **B.1, Abschnitt „A unit jump on the rootless tree“:** „Paper A.1's axis-zero presentation of Ω“ muss **A.2** heißen. A.1 behandelt nur den Wortbaum mit Wurzel und verweist für Ω selbst auf A.2.
2. **F.1, G.1 und H.1, „Sources and scope“:** „Paper A.1“ verlinkt noch das archivierte Original im Repository `b-ary_tree`. Hier gehört der Serienverweis auf A.1 hin, oder der Name „F0, archiviert“.

## Hinweise

- Die Serienlinks zeigen auf den Zweig `evidence/chatgpt/series-s1-7ccf5859`. Er existierte bei der Prüfung noch nicht. Vor der nächsten Prüfrunde anlegen.
- B.1 nennt im Anhang noch „R2.1“.

## Inhaltliche Korrekturen davor (`197447d2`, `ddf2fa18`)

Gegen die jeweils geprüften Fassungen verglichen:

- **A.1, A.2, E.2, F.1, G.1, H.1:** nur Klarstellungen oder keine Änderung. Meine Empfehlung zum Abstract von A.2 ist umgesetzt.
- **B.1, C.1:** enthalten den geprüften Textpatch.
- **D.1:** unverändert.
- **D.2:** Status als klassischer Vergleich ist offengelegt, mein Patch verlinkt. Neu und richtig ist der Hinweis, dass `Chart` nur Kosinuswerte festhält. Bei N=1 hat eine Drehung um −π/3 dasselbe Skalarprodukt wie +π/3, aber den falschen Endpunkt. **Dieser Punkt kam von Dot, ich hatte ihn in meiner Prüfung von R2 übersehen.**
- **D.3, D.4:** verlangte Begriffserklärungen, Primärquellen und Statushinweise ergänzt. (α, β, R) = (1/8, −3√7/8, 1/64) nachgerechnet.

Meine bisherigen Voten gelten damit für die Mathematik der umnummerierten Fassungen weiter. Der rote Faden in A.2 braucht eine neue Prüfung.
