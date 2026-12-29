# CNNA-Paper · Vorschlag für Nummerierung, Reihenfolge und roten Faden

29. Dezember 2026 · Vorschlag von Claude, von Antaris zum Einstellen freigegeben · Stand der Arbeit 10:50 Uhr

## 1. Die Regel

**A.xRy** bedeutet: Thema A, Paper x, Revision y.

- **Der Buchstabe** ist das Thema.
- **x** ist das Paper innerhalb des Themas. Die Zahl bleibt für immer bei diesem Paper, auch wenn es zurückgezogen oder zusammengelegt wird. Ein neues Paper bekommt die nächste freie Zahl.
- **y** ist die Revision, immer eine ganze Zahl. R2.1 oder R3.1 gibt es nicht mehr. Jede Fassung, die in die Prüfung geht, bekommt die nächste Zahl. Zu jeder Zahl gehören genau ein Stand und eine PDF-Prüfsumme.
- Ein Votum gilt für genau ein A.xRy.
- Im Fließtext steht nur „Paper A.2“. Die Revision steht auf dem Titelblatt, im Dateinamen (`CNNA_A2R1_EN.pdf`) und im Serienregister.

Damit keine alte Nummer doppelt vorkommt, beginnt jedes Paper oberhalb seiner bisher höchsten Revision. So kann „D.1R5“ nie mit dem alten „D1 R3“ verwechselt werden.

## 2. Die neuen Nummern

| Neu | Paper | Bisher | Letzter Stand | Erste neue Revision |
|---|---|---|---|---|
| **A.1** | Reconstructing Arithmetic from Finite Words | F0, „Foundation“, „Paper A · Foundation“ | `5a33b4f4` (R2) | A.1R3 |
| **A.2** | Why?! | „Paper A“, AΩ | `8b043507` | A.2R1 |
| **B.1** | When does a finite test suffice? | B | `6c409f49` (R2.1 mit Textpatch) | B.1R3 |
| **C.1** | Which symmetries survive reduction? | C | `6c409f49` (R2 mit Textpatch) | C.1R3 |
| **D.1** | What survives a boundary measurement? | D1 | `2f9a29e5` (vierte Fassung) | D.1R5 |
| **D.2** | Reversible Steps and Regional Memory | D2 | `7ee1c6ad` (R2) | D.2R3 |
| **D.3** | When does the exterior act back? | GF-R | `af81267a` | D.3R2 |
| **D.4** | What can a contrast predict? | GF-B | `af81267a` | D.4R2 |
| **E.1** | *neu:* What turns a response into an event? (Arbeitstitel) | – | Entwurf vom 14.12. liegt vor | E.1R1 |
| **E.2** | A two-channel measurement prototype | E | `3c5a909f` (R3.1) | E.2R4 |
| **F.1** | What does a register count? | F | `8b90ca4a` (R2.1) | F.1R3 |
| **G.1** | Which structures fit together? | G | `8b90ca4a` (R2.1) | G.1R3 |
| **H.1** | When does a view keep time? | H | `8b90ca4a` (R2.1) | H.1R3 |
| **Z.1** | Reproduzierbarkeit und Prüfstand | Z (geplant) | – | Z.1R1 |

Erscheint vorher noch eine Korrektur unter alter Nummer, rückt die erste neue Revision entsprechend auf.

**Themen:** A Fundament und Ω · B Logik und Analysis · C Algebra und Symmetrie · D Response, Spektrum und Dynamik · E Messung · F Register, Phase und Zählung · G Vergleich mit der Quantenfeldtheorie · H Zeit und Skalengrenzen · Z Nachweis.

**Zu GF-R und GF-B:** Der Paperplan verteilt das GF-Programm auf D1, D2 und E. Der Schwerpunkt liegt bei D, deshalb D.3 und D.4. Kein anderes Paper verweist bisher auf die beiden. Diese Verweise müssen neu hinzukommen.

**„F0“** bleibt nur der Name des archivierten Originals vom 15. Oktober 2026. Die Serienfassung heißt überall A.1.

## 3. Was heute nicht zusammenpasst

Ich habe alle zwölf Papiere auf ihre Querverweise durchgesehen.

| Befund | Beispiele |
|---|---|
| Dasselbe Paper wird in mehreren Fassungen zitiert | Why?! in drei: `ea92ffe2` (Foundation, B, C, D1), `5f770d23` (D1, E, GF-R, GF-B), `8b043507` (D2, F, G, H). D1 in vier. Foundation in drei. E, F, G und H in je zwei. |
| Ein Paper hat mehrere Namen | Foundation heißt „F0“, „A / F0“, „A_F“ und „Paper A · Foundation“ |
| Verweise laufen im Kreis | A ↔ D1, A ↔ E, E ↔ F, F ↔ G ↔ H |
| Anhänge heißen wie die neuen Nummern | „Theorem A.1“ in E, „Appendix A.1“ in D1 und D2 |
| Zeichen wechseln die Bedeutung | Die Paarung heißt ⟨x,y⟩ oder B(x,y). B ist zugleich ein Paper und in D2 die Bankkosten. P ist meist eine Projektion, in H auch die Breite b+2. τ ist in A und D1 eine Spur, in D2 und H eine Zeit. |

**Der Kreis ist der wichtigste Punkt.** Solange A den Stand von E mit Commit-Hash zitiert und E den von A, ist immer mindestens einer veraltet. Mit Hashes lässt sich das nicht lösen.

## 4. Wie die Verweise künftig laufen

1. **Paper zitieren Paper nur nach Nummer:** „Paper D.1, Theorem 4 (Kurztitel)“. Kein Hash im Text.
2. **Gemeinsame Ausgabe:** Alle Papiere einer Ausgabe liegen unter `papers/A.2/`, `papers/D.1/` und so weiter. Die Links zeigen auf ein vorher festgelegtes Tag, etwa `series-S1`. Das Tag wird erst gesetzt, wenn alles fertig ist. So sind alle Verweise gleichzeitig aktuell.
3. **Serienregister** `papers/SERIES.tsv`: Nummer, Titel, Revision, alter Name, alter Commit, PDF-Prüfsumme, Voten. Es ist die einzige Stelle, die Revisionen führt.
4. **Lean-Anker bleiben unverändert** auf ihre Commits gepinnt. Auch Modulnamen und Namensräume wie `CNNA.PaperEWaiting` bleiben. Rund 1.300 Lean-Dateien enthalten solche alten Papernamen.
5. **Anhänge** bekommen römische Zahlen (Appendix I.1). „A.1“ meint dann immer das Paper.
6. **Historische Gutachten, Zweige und Issues** behalten ihre alten Namen. Das Register übersetzt.

## 5. Reihenfolge der Arbeit

| Schritt | Wer | Was | Stand |
|---|---|---|---|
| 1 | Dot | Mathlib-Vergleichsbuild abschließen und protokollieren | läuft |
| 2 | Dot | Offene Prüfungen: E R3.1 `3c5a909f` · GF-R und GF-B `af81267a` · Textpatch zu B und C `6c409f49` · `D2Normal.lean` aus `481d8a87` · Satz 12 | A, D1, D2 R2, F, G, H R2.1 und die Lean-Korrektur zu B und C sind erledigt |
| 3 | ChatGPT | Inhaltliche Korrekturen unter den alten Nummern | eingereicht: `197447d2`, `ddf2fa18` |
| 4 | ChatGPT | **Reine Umnummerierung** aller zwölf vorhandenen Papiere. Kein mathematischer Satz ändert sich. | eingereicht: `b9c85f3e` |
| 5 | Claude, Dot | Prüfung der Umnummerierung per Textvergleich. Ohne inhaltliche Änderung gelten die bisherigen Voten weiter. | offen |
| 6 | ChatGPT | E.1 schreiben, E.2 darauf abstimmen | eingereicht: `5bab0fec` |
| 7 | ChatGPT | Roter Faden in A.2 und gemeinsame Schreibweise in allen Papieren | offen |
| 8 | Claude, Dot | Getrennte Prüfung von E.1, danach Gesamtprüfung auf Kohärenz | offen |
| 9 | Antaris | Freigabe der Ausgabe S1, danach Tag | offen |

Schritt 4 sollte von 6 und 7 getrennt bleiben. Sonst lässt sich nicht mehr erkennen, ob beim Umnummerieren eine Aussage verändert wurde.

## 6. Der rote Faden in A.2

**Leitgedanke:** Die Konstruktion ist klein und endet mit Ω. Alles Weitere sind Eigenschaften, die man sieht, wenn man Ω auf verschiedene Weisen reduziert. Jede Reduktion zeigt etwas und verbirgt etwas anderes. Vorhanden ist immer das ganze Ω.

| Station | Was man tut | Was man erfährt | Was verborgen bleibt | Paper |
|---|---|---|---|---|
| 1 Wort | Buchstaben aneinanderreihen | eine Adresse | – | A.1 |
| 2 Zahl | Buchstaben vergessen, nur zählen | ℕ, daraus ℤ und ℚ | Reihenfolge und Größe des Alphabets | A.1 |
| 3 Ω | keine Wurzel, keine Breite, keine Tiefe auszeichnen, gleiche Leitwerte | der wurzellose Baum | nichts, hier endet die Konstruktion | A.2 |
| 4 Response | das Äußere eliminieren | Energie und Randantwort | innere Zustände | A.2 |
| 5 ℝ | Näherungen mit Fehlerschranke vervollständigen | reeller Energieraum mit benannten Vertretern | was sich nicht entscheiden lässt | A.1, B.1 |
| 6 Zwei Sektoren | zwei Breiten vergleichen | eine Drehung, mit genau einer Ausnahme endlicher Ordnung | was jeder Sektor allein verbirgt | A.2 |
| 7 Rand | endlich viele Kontakte messen | mit Beschriftung die ganze Hülle | Spektrum allein trennt nicht jede Geometrie | D.1 |
| 8 Symmetrie | drei Schalen verbinden | zehn Größentripel mit kleinerer Algebra, sonst alle sechs Drehrichtungen | was die Reduktion nicht erhält | C.1 |
| 9 Zeit | wiederholt lesen | zwei Lesungen legen alle späteren fest | eine einzelne reicht in der Regel nicht | D.2 |
| 10 Außen | das Eliminierte zurückwirken lassen | Energie kommt an, während das Register null liest. Ein Kontrast gibt eine Richtung. | der nächste Schritt | D.3, D.4 |
| 11 Antwort und Ereignis | die Antwort auf zwei Register verteilen | Gewichte wie a² und b², vollständig bilanziert | warum genau ein Register anspricht | E.1 |
| 12 Apparat | Dosen sammeln und Schwellen setzen | wann genau eine Marke entsteht | welches Ereignis zuerst kam | E.2, F.1 |
| 13 Grenzen | Strukturen gemeinsam verlangen, Skala wachsen lassen | was zusammenpasst und wann ein Grenzwert stark bleibt | was erst im Kontinuum hinzukäme | G.1, H.1 |

**Ein durchgehendes Beispiel gibt es schon.** Das Paar der Breiten 2 und 3 mit Winkelwert 1/8 und Kosinus −3/4 kommt in A, D1, D2 und E vor. In C steht der Wert 1/8 für denselben ternären Sektor, F rechnet mit der zugehörigen Phase. Dieses Beispiel sollte an den passenden Stationen wiederkehren. In B, G und H sollte man es nicht erzwingen.

**Umbau von A.2:**

- **Anfang:** etwa eine Seite „Vom Wort zu Ω“ mit der Karte der Stationen.
- **Mitte:** Die Sätze über zwei Sektoren bleiben als vollständig ausgeführter Beweis. Am Ende eines Abschnitts steht ein Satz, der zum nächsten Paper führt.
- **Schluss:** etwa zwei Seiten „Ein Baum, viele Ansichten“, je Station Frage, Ergebnis und Grenze.
- **Kürzung zum Ausgleich:** Prüfhistorie und Deklarationszahlen aus Anhang C wandern nach Z.1.
- **Jedes andere Paper** beginnt mit zwei Sätzen: an welcher Station es steht und welche Reduktion es benutzt.

**Zwei Regeln für den Faden:**

1. Er trägt keinen Beweis. A.2 verweist auf Ergebnisse der anderen Papiere, stützt eigene Sätze aber nicht darauf. Eine Stelle verletzt das heute: §6.4 übernimmt die scharfe Produktschranke aus D1, Anhang A.1. Dort sollte der kurze Beweis in A.2 selbst stehen, oder die Folgerung wandert nach D.1.
2. Offene Übergänge werden als offen gezeigt. Dazu gehören der Weg von der semiklassischen Grenze zum vollen Kontinuum und die Fälle, in denen nur ein Forschungsentwurf vorliegt.

## 7. Das neue Grundlagenpaper E.1

**Warum zwei Papiere:** Das heutige E baut einen bestimmten Apparat und vergleicht ihn mit einem Experiment. Die allgemeinen Sätze zum Messproblem gehen darin unter oder fehlen. E.1 stellt die Grundlagen auf, E.2 bleibt die Anwendung.

**Leitfrage:** Was folgt schon aus der Response, und was muss hinzukommen, damit aus einer Antwort ein Ereignis wird?

**Neu erfunden werden muss wenig.** Der Entwurf `knowledge/reports/PAPER_E_ENERGY_WEIGHTED_CHANNELS.md` enthält diese Kette bereits, die Beweise liegen im nativen Bestand.

| Abschnitt | Aussage | Nativer Bestand |
|---|---|---|
| 1 Quelle und zwei Register | Aus Amplituden a, b entstehen Registerenergien Ga² und Gb². Ihre Summe ist die ganze Quellenergie. Bei a²+b²=1 und G>0 bleiben nach dem Teilen durch G die Gewichte a² und b² (kurze Rechnung, kein eigener Anker). | GenesisDRPSourceCalibration |
| 2 Beständigkeit und Effekte | Die Registerenergien bleiben über alle weiteren Runden gleich. Die zurückgezogenen Effekte sind ausgerechnet. | GenesisDRPProtectedBridge, GenesisDRPRecordPullback |
| 3 Eindeutigkeit | Nichtnegative quadratische Raten, die auf den beiden Achsen kalibriert sind, müssen diese Gewichte haben. | GenesisDRPRateRigidity |
| 4 Beständig heißt nicht ausschließlich | Sind a, b und der Gewinn G von null verschieden, sprechen beide Register an, dauerhaft. | GenesisDRPExclusiveRecord |
| 5 Mittelwerte reichen nicht | Zwei Ensembles haben gleiche quadratische Mittelwerte. In einem spricht immer genau ein Register an, im anderen immer beide. | GenesisDRPRateIdentifiability |
| 6 Der Abstand zum Einzelereignis | Exakter Energieabstand zum nächsten ausschließlichen Zustand gleicher Energie. | GenesisDRPExclusiveDistance |
| 7 Welche Auswahlregeln ausscheiden | Grenzen für symmetrische, monotone und quadratische Regeln, jeweils mit ihren Voraussetzungen. Kosten der Entscheidung null oder positiv. | GenesisDRPXorBoundary, GenesisDRPRecordLogic |
| 8 Anschluss an Neumaier und Stör | siehe unten | Vergleich, kein nativer Beweis |

**Anschluss an Neumaier und Stör** (*Measurement in a Laplacian Quantum Universe*, Entropy 28, 2026, 1265, Abschnitte 4.2 bis 4.5 und 5):

| Teilfrage | Dort | Was CNNA beiträgt | Was offen bleibt |
|---|---|---|---|
| Detektorprinzip DRP | Raten sind additiv und homogen in der Quelle. Daraus folgen eindeutige Effekte. | Auf der kalibrierten Quellebene haben die Registerenergien genau diese Form, samt vollständiger Summe. | dass diese Energie eine Ereignisrate ist |
| MB, Born-Regel | folgt aus dem DRP | die Gewichte a² und b² und ihre Eindeutigkeit unter Kalibrierung | Häufigkeiten |
| MD, Einzelereignisse | durch die Definition des Detektors erfüllt | Hindernis: Additivität und Beständigkeit allein liefern keine Ausschließlichkeit | ein Mechanismus |
| MP, Beständigkeit | in der Definition der Messung enthalten | Energie im Register bleibt exakt erhalten | lokales Gleichgewicht |
| MI1, Instrument | offen | Bausteine: gespeicherter Nachweis, vorgeladene Reserve (Beispiele in E.2) | Anstieg eines klassischen Feldintegrals im lokalen Gleichgewicht |
| MI2, stochastischer Prozess | offen | Abschnitt 5 zeigt, welche Daten dafür nicht reichen | der Prozess selbst |
| MC, Kollaps | offen | nichts | alles |

**Regeln für E.1:**

- Es beansprucht keine Lösung von MI1, MI2 oder MC. Es zeigt, welche Teile exakt konstruierbar sind und an welcher Stelle die offenen Fragen ansetzen.
- Der native Träger ist reell. Der Vergleich mit Dichteoperatoren und POVMs steht getrennt als klassische Vergleichsebene.
- Energiegewicht, Rate, Häufigkeit und Wahrscheinlichkeit bleiben vier verschiedene Begriffe.
- Neumaier und Stör werden am vollständigen Originaltext geprüft, dazu die weitere Primärliteratur zu POVMs, Born-Regel und Ensembles.
- **Aus E.2 nach E.1:** §7.1 (Linearitätsforderung) und §7.3 (gemeinsamer Effekt). §7.2 bleibt in E.2, weil es einen bestimmten Empfänger betrifft. Die zwei Fragen am Schluss von E.2 bleiben dort als kurzer Rückverweis.
- **Abgrenzung:** Allgemeine Logik gehört nach B.1, Verlauf und Reihenfolge von Einträgen nach F.1, der Auslass mit Beobachtungsskala nach D.2.

## 8. Kohärenzprüfung vor der Freigabe

- Jede zitierte Nummer, jeder Satz und jeder Abschnitt existiert und trägt den genannten Titel.
- Kein alter Name (F0 als Serienpaper, AΩ, D1, GF-R) steht mehr im Text.
- Jedes Paper kommt in mindestens einem anderen vor, D.3 und D.4 eingeschlossen.
- Eine gemeinsame Zeichentabelle gilt für alle: Paarung, Energie, Projektion, Spiegelung, Breite, Tiefe, Zeit, Spur.
- Dieselbe Aussage hat überall dieselben Voraussetzungen und denselben Beweisstatus.
- Die Beweise laufen nur vorwärts: A.1 → A.2 → B.1, C.1, D.1 → D.2 → E.1 → E.2 → D.3, D.4, F.1 → G.1, H.1. Verweise zur Einordnung dürfen in beide Richtungen gehen.
- D.3 und D.4 stehen in dieser Kette hinter E.2, weil einzelne Abschnitte den Apparat aus E benutzen. Die Nummer x sagt nichts über die Lesereihenfolge.
- D1 wendet in einem Kasten Theorem 3.1 aus E (künftig E.2) an. Dieser Kasten braucht den Hinweis, dass er eine Anwendung ist und kein Beweisschritt von D.1.
