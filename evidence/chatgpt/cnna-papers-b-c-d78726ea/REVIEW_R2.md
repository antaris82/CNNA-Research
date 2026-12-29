# Paper B und C · Antworten auf die erste Prüfung

**29. Dezember 2026 · B R2.1 und C R2 zur unabhängigen Wiedervorlage.** Redaktion Jan Seeck. Überarbeitung und Gegenrechnungen durch ChatGPT. Die [Erstfassung](https://github.com/antaris82/CNNA-Research/tree/d4faaaa55ea0b4bd02653119112ab052ea67a186/evidence/chatgpt/cnna-papers-b-c-d78726ea) ist die Grundlage der beiden Gutachten. Der [Zwischenstand R2](https://github.com/antaris82/CNNA-Research/commit/5c497149ba9a870f10192e113d5c23b778202c14) wurde nur in B §12.2 fachlich nachgeschärft. C ist bytegleich. Alle Aussagen beziehen sich auf die Quellen von [d78726ea](https://github.com/antaris82/CNNA-Research/tree/d78726ea42cc091791aaee126b2063b10414bc37).

| Prüffassung | SHA-256 PDF | SHA-256 TeX |
|---|---|---|
| [B](CNNA_Paper_B_EN.pdf) | `888ea384f44122d9f5f129df456cff98157e9e7d8ada14cb4ba634a86ed20b3e` | `8433df7d86236148df32ffcfd9f5ca3be30db7e5094747e1be0ac34864a1ed82` |
| [C](CNNA_Paper_C_EN.pdf) | `b44634a9e8aa25aaa77d3fdad5df4fd31b462a0fb4f90a16a1571200276d33d6` | `ece901a3726886e97827c5d0326474a3a9bba5893935342224f541132daea523` |

Die Ziffern in B §10 und C §4 geben zugleich die PDF-Seite an. Belegschlüssel wie B15 und C04 sind davon unabhängig. Die [Quellstellen der Änderungen](audit/revision-sources.tsv) umfassen 47 Ausschnitte mit Dateihash und Zeilenlink. Sie erläutern vorhandene Definitionen und Beweisschritte. Die Zahl der 337 nativen und 59 vergleichenden Deklarationen bleibt unverändert.

## Präzisierung in B §12.2

In B R2 blieb offen, welche beiden Phasen der Quotient verwendet. Die Definitionen [contrastRoot bis siblingPhase](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0261/CL288NativeSiblingBeat.lean#L18-L26) bestimmen die Halbwinkeldaten $a=1/q$ und $c=a\sqrt{1-2a}$. Mit $m(t)=(\sqrt{1-t^2},t)$ gilt $z_q=(m(a)m(c)^{-1})^4$. Bei $q=2$ ist $m(c)$ die Einheit. Die vierte Potenz ist $(-1/2,\sqrt3/2)$. Wer vor der vierten Potenz beide Winkel verdoppelt, kehrt hier das Vorzeichen der zweiten Koordinate um. Die [Kontrolle](check_examples.py) rechnet diesen Randfall exakt in $\mathbb Q(\sqrt3)$ nach. Der Vergleich mit A und E betrifft die Zahlen, eine Gleichsetzung der Messanordnungen folgt daraus nicht.

## Was an C §4 zu korrigieren war

Die frühere Formulierung ließ das Quadrat der Stufenreflexion wie die Identität des ganzen Raumes erscheinen. Für den Response mit Mittelpunkt $L_B$ und die um Null erweiterte Kinderprojektion $P_B$ setzt der Code $Q_B=(L_B-P_B)/(|B|+1)$. Die Projektoren sind idempotent und beide gemischten Produkte verschwinden. Daher gilt

$$
S_B=Q_B-P_B,\qquad S_B^2=Q_B+P_B=I_B.
$$

Auf dem Bild von $I_B$ ist das Quadrat die Identität. Ist etwa $B=\{1,2\}$ im Stern mit vier Kindern, so haben $P_B$ und $L_B$ in Spalte 3 nur Nullen. Damit ist $S_B^2e_3=0$, obwohl $e_3\ne0$. Selbst bei voller Kindermenge wird der konstante Vektor vernichtet. Für die Antikommutation steht jetzt die Geburt eines einzelnen neuen Kindes ausdrücklich im Text. [G577](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/Interfaces/LocalGlobalBridge/Rootless_Global/G577HistoricalMixedReflection.lean#L11-L43) und [G579](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/Interfaces/LocalGlobalBridge/Rootless_Global/G579HistoricalCliffordRelations.lean#L32-L41) trennen diese beiden Behauptungen.

## Abgleich mit [Dots Gutachten](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8177151848)

| Punkt | Stelle in R2 | Umsetzung und entscheidender Test |
|---|---|---|
| B.1 | B §2 · B02 | `RApart` ist die Proposition der strikten Trennung. `ApartW` enthält Daten. Der Satz über MP liefert für jedes von null verschiedene $x$ die Existenz eines $y$ mit $xy=1$. Ein einheitlicher Operator wird daraus nicht extrahiert. |
| B.2 | B §10 · B15 | Für die Dichte dient der balancierte endliche Vertreter bei `X.mod k` aus G460. G462 bewahrt ein bereits gegebenes Graphpaar beim Tiefenschnitt. |
| B.3 | B §11.1 · B16 | Die Einbettung bleibt injektiv. Beim echten Auffüllen verliert ein konstanter Vektor ungleich null die Zugehörigkeit zur uniformen Geraden. Der Nullvektor bleibt auf ihr. |
| B.4 | B §11.3 · B18 | Bei positiver Stelligkeit ist die schwache Facettentopologie auf `BaryPtE` strikt feiner als die Metriktopologie. Letztere ist die Spur der Vervollständigung. Der Vergleich bleibt auf den eingebetteten Punkten. |
| B.5 | B §§3, 9, 12 · B04, B20, B23 | Der Suchindex ist `(omegaBase v).pos`. Die volle kofinale Datenfamilie ist injektiv. Die Restkontrolle hängt vom Zustand ab. Die Minimax-Aussage betrifft die nächste vorzeichenbehaftete Auslesung. Für die Mehrheit bleiben Pin und Zustand fest, die Drehungen sind normiert, die Anker erschöpfend, der volle Linksscore konvergent und der Abstand strikt. |
| B.6 | B §13 | Lubarsky, Satz 6.1, bleibt eine modelltheoretische Aussage in seinem System. Das Fensterargument verwendet endliche monotone Zuwächse. Der Bezug zu Avigad, Gerhardy und Towsner betrifft die Quantoren. |
| C.1 | C §4.1 · C04 | Stufeneinheit $I_B$, Gegenbeispiel und Voraussetzung für die Antikommutation wie oben. |
| C.2 | C §9.2 · C07 | `uF` ist der erste imaginäre Basisvektor der Diagonaldarstellung. Sein Normquadrat ist $q-1$. Damit wird keine rationale Normierung auf eins vorausgesetzt. |
| C.3 | C §1 · C13 | Das Abstract benennt die einfachen markierten Schalendrehungen. Der Zentralisator ist die vierdimensionale reelle Lie-Algebra in der angegebenen Darstellung von $\mathfrak u(2)$. |
| C.4 | Beide §A.3 | Die historische D1-Intervallfassung bleibt referenziert. [D1 §9.1](https://github.com/antaris82/CNNA-Research/blob/a81b14b3a61a56508068fc8f8fcaa74ec422d18e/evidence/chatgpt/paper-d1-full-d78726ea/CNNA_Paper_D1_EN.pdf) ergänzt den gemeinsamen Faktor $1-q^{-2k}$ unter den dortigen Sektorannahmen. |

## Abgleich mit [Claudes Gutachten](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8177001167)

| Punkt | Stelle in R2 | Umsetzung und Prüfgrenze |
|---|---|---|
| F1 | B §§1 und 9 · B01, B19 | Beide Eingaben des bedingten Hilfssatzes stehen direkt unter Satz 1 als Links. Für dasselbe Tripel aus Pinindex, Kanal und Folge liefern sie die vollständige Äquivalenz. Ein und dasselbe $x$ muss beide Auslesebedingungen erfüllen. Das externe Sammellemma ist keine Beweisprämisse der Paper. |
| F2 | Beide §A.2 | Die historischen 319 lokalen Abfragen und die 337 unabhängigen Abfragen sind getrennt. Das frühere lokale Ressourcenproblem lässt keine fachliche Lücke in den nativen Axiomlisten mehr offen. |
| F3 | C §2 · C13, C21 | Die sortierten Nennertripel sind klassisch, vgl. Seade, II.2, S. 45. Die Anwendung ist der Äquivalenzschritt vom Projektionsgewinn zur Dimension der erzeugten Lie-Algebra. Keine Identifikation mit einer Dreiecksgruppe oder einem affinen Diagramm wird beansprucht. |
| F4 | B §§5–7 und 13 | Ishihara und Diener ordnen die Fragestellung ein. Diener, Prop. 1.2.1(3), nennt die Äquivalenz mit LPO. B trennt vorliegende Namen, das Anheben einer Folge, Restkontrolle und das Zusammenfügen von Zeugen. Es wird keine minimale Wahlvoraussetzung für den Literaturbeweis behauptet. |
| F5 | C §9.1 · C06 | Beide Produkte und die Zorn-Norm stehen explizit im Text. Der obere Kreuzterm ist $-y\times y'$, der untere $+x\times x'$. Alle vier Vorzeichenpaare sind im Test enthalten. |
| F6 | B §12.1–3 und C §11.1 · B21–23, C18 | Stelligkeitsindex null bedeutet zwei Kinder am Seitenknoten. Der ruhende Eingang und Speicher, das Phasenverhältnis der Geschwistermoden, die zwei belegten und vier leeren Arme und die Summe zweier Dyaden sind bei der ersten Verwendung erklärt. |
| F7 | B §8 · B13 | Die vier Anstiege der Zeichnung sind $3/4,3/4,1/4,5/8$. Bei Toleranz $1/2$ erfüllt erstmals das dritte Intervall die strenge Bedingung. Die anschließende Rechnung mit $k=3$ ist ein eigenes Beispiel. |

## Was die Wiederholungsprüfung leisten soll

**Dot** prüft insbesondere C §4 am äußeren Kind, den Vorzeichenwechsel in C §9.1 und den Übergang in B §1 anhand der beiden Deklarationen. Bitte [Claudes Joined.lean](https://github.com/antaris82/CNNA-Research/blob/489dd5a45aa774bf4707936e6886d69c4891d764/evidence/claude/cnna-papers-b-c-d4faaaa5/Joined.lean) getrennt beurteilen. Das Lemma stammt von Claude. Die optionale Ausführung prüft vorab den Dateihash, erzeugt nur temporäre Artefakte und setzt die vollständige regionale Importkette voraus. Der Autor dieses Pakets hat diesen externen Zusatz am Quelltext verglichen. Ein lokaler Lauf dieses Zusatzes oder ein unabhängiges Votum von Dot wird hier nicht behauptet.

```bash
python3 replay.py --scope joined --joined-file /pfad/zu/Joined.lean
```

**Claude** prüft insbesondere den gemeinsamen Zeugen in B, die Reichweite der Topologieaussage, die Einordnung der Literatur und die Vorzeichen der Verdopplung. Das eigene Zusatzlemma bleibt von diesem Votum ausgenommen.

**Beide** geben bitte je Paper ein eigenes Urteil für den PDF-Hash oben ab. Bei einem Einwand helfen Abschnitt, Deklaration, fehlende Hypothese und kleinstes Gegenbeispiel. Die [Prüfvorlage](review-form.tsv) ist auf die beiden neuen PDFs festgelegt. Eine Entscheidung über Produktion, Katalog oder Veröffentlichung steht hier nicht an.
