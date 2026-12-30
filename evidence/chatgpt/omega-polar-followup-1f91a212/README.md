# A.2 · Nachtrag zu #111 · Bestand, Polarfaktor und Polynomzerlegung

**Prüfstand vom 30. Dezember 2026.** [Weiterführende Lean-Module](../../../candidates/staging/chatgpt/omega-polar-followup-1f91a212/lean/) · [eigenständiges Prüfpaket](replay-29.zip) · [Prüfsummen](SHA256SUMS) · [Ergebnis](summary.json) · [Deklarationen](surface.tsv) · [A.2 Vorschlag](paper/CNNA_A2_111_EN.pdf) · [TeX](paper/CNNA_A2_111_EN.tex)

## Prüfstatus

Der neue Belegzweig basiert auf [1f91a212](https://github.com/antaris82/CNNA-Research/tree/1f91a2127cb34fcc04724cb8ab4554310972d50e). Die zehn bisherigen Dateien aus [17dbb7f4](https://github.com/antaris82/CNNA-Research/tree/17dbb7f4d08fef28a6c0d467fe7c52b58c2f2c2c/candidates/staging/chatgpt/omega-wold-quadratic-1f91a212/lean) sind im ZIP bytegleich enthalten. Nur die 19 Ergänzungen liegen als zusätzliche Kandidaten vor. [a6374033](https://github.com/antaris82/CNNA-Research/commit/a63740334ef141ccc813a6149a1b44d1bad835fb) ergänzt die offenen Katalogpflichten CL-394 bis CL-397. Er ändert keinen Lean-Quelltext.

Lokal lief Lean 4.35.0 mit Warnungen als Fehler. 1.133 native Projektimporte sind quellgebunden. Lake baute die 29 Beweismodule, leanchecker spielte jedes Modul nach. Die vollständige Axiomabfrage umfasst 1.303 Konstanten einschließlich erzeugter Deklarationen. Für 435 benannte Einträge, darunter 314 Theoreme, stimmte die direkte Abfrage mit der Umgebungsprüfung überein. Das Profil enthält nur `propext` und `Quot.sound`. Der Prüfcode ist getrennt von den produktiven Beweisen. Die früheren 2.749 rationalen Proben wurden wiederholt. Diese Proben gelten weiter nur für ihre jeweiligen Testfälle. Der Hostlauf durch Dot und die inhaltliche Prüfung dieser Erweiterung sind gesondert angefordert.

## Was bereits vorhanden ist

Die frühere Beschreibung, Gram-Abschätzungen und Positivität fehlten allgemein, war zu weit. Der Namenssuchlauf über 3.427 native Module und der wiederhergestellte Katalog mit 1.675 Einträgen und 20.424 Ankern stehen im ZIP. Im Ankertext gab es 218 Treffer auf Gram. Im nativen Quellbestand tauchten die exakten Tabellenbezeichner `ffHistoryRawEntry` und `ffHistoryRawColumn` im Suchlauf nur im Ursprungsmodul auf. Die folgende Auswahl beruht auf den tatsächlichen Aussagen.

| Bestand | Verwendbare Aussage und Grenze |
|---|---|
| [GenesisPolarKernel](https://github.com/antaris82/CNNA-Research/blob/1f91a2127cb34fcc04724cb8ab4554310972d50e/PHASE_III/Phase3_0175/GenesisPolarKernel.lean) | Die rationale Tabelle liefert die Matrixeinträge der Schnitte. Ihre Existenz allein kontrolliert keine unendliche Norm. |
| [B04FiniteGram](https://github.com/antaris82/CNNA-Research/blob/1f91a2127cb34fcc04724cb8ab4554310972d50e/Interfaces/LocalGlobalBridge/ConsolidatedRun3/B04FiniteGram.lean) und [G550](https://github.com/antaris82/CNNA-Research/blob/1f91a2127cb34fcc04724cb8ab4554310972d50e/Interfaces/LocalGlobalBridge/Rootless_Global/G550HaarCompletionBilinearEnergy.lean) | Endliche Kanten-Gramform ohne doppelte Kanten und Grenzwert der Paarung. In PolarProbes ist die Verbindung mit dem Schnitt explizit. |
| [R61](https://github.com/antaris82/CNNA-Research/blob/1f91a2127cb34fcc04724cb8ab4554310972d50e/Interfaces/LocalGlobalBridge/ConsolidatedR61/HaarCauchySchwarz.lean) | Cauchy–Schwarz für die vollständige native Paarung beschränkt den Kreuzterm durch den Energieverlust. |
| [G548](https://github.com/antaris82/CNNA-Research/blob/1f91a2127cb34fcc04724cb8ab4554310972d50e/Interfaces/LocalGlobalBridge/Rootless_Global/G548HaarCompletionDiagonal.lean) und [G510](https://github.com/antaris82/CNNA-Research/blob/1f91a2127cb34fcc04724cb8ab4554310972d50e/Interfaces/LocalGlobalBridge/Rootless_Global/G510CertifiedBooleanSearch.lean) | Benannte Vervollständigung und zertifizierte Suche nach einem endlichen rationalen Zeugnis. Die Grenzabbildung respektiert die Quotientenrelation. |
| [Gemischte radiale Gramform](https://github.com/antaris82/CNNA-Research/blob/1f91a2127cb34fcc04724cb8ab4554310972d50e/PHASE_III/Phase3_0260/CL241MixedRadialGram.lean) und [ProjectorBlocks](https://github.com/antaris82/CNNA-Research/blob/1f91a2127cb34fcc04724cb8ab4554310972d50e/PHASE_III/Phase3_0055/ProjectorBlocks.lean) | Radiale Reste beziehungsweise markierte Blockmoden haben andere Träger als die beiden freien Wold-Indizes. Ein unmittelbarer Austausch wäre unbegründet. |

## CL-396 · Was der neue Endpunkt beweist

Auf der bestehenden benannten Haar-Energievervollständigung seien \(S,T\) eine Isometrie und deren Adjungierte mit Abbildungen auf Namen. Schreibe \(K=S-T\) und \(V_n\) für die quadratischen Schnitte der vorhandenen Tabelle, multipliziert mit einem benannten Skalar \(c\geq0\). Mit \(E(x)=\langle x,x\rangle\) lautet die verbleibende hinreichende skalare Bedingung

\[
      \text{für jedes }x,\qquad E(V_n x)\longrightarrow E(x).
\]

`PolarCriterion.lean`, Endpunkt `Realization.Recovers.polar`, braucht hierfür **keinen vorgegebenen Modulus**. Er konstruiert unter diesen Voraussetzungen reell-lineares isometrisches \(J\) und einen symmetrischen positiven Faktor \(M\) mit

\[
 J^2=-I,\qquad J^*=-J,\qquad JK=KJ,\qquad JM=K,\qquad M^2=-K^2.
\]

Der Beweis benutzt die konkrete Verschachtelung der Schnitte. Für \(m\ge n\) und \(P_n=I-S^nT^n\) gilt \(\langle V_n x,V_mP_nx\rangle=E(V_nx)\). Der Energiegrenzwert liefert die Kontraktion und \(E((I-P_n)x)\le E(x)-E(V_nx)\). Der verbleibende Kreuzterm mit \(V_m(I-P_n)y\) hat Quadrat höchstens \(E(x)(E(y)-E(V_ny))\). Eine endliche rationale Suche findet einen hinreichend kleinen Verlust. Die Kreuzabschätzung garantiert die verlangte Genauigkeit für alle späteren Schnitte. Damit wird ein Name ohne Auswahlfunktion gewonnen.

Eine Gegenprobe zur Reichweite ist \(V_n=(-1)^nI\) auf einem von null verschiedenen reellen Raum. Die Energien sind exakt erhalten, die Bilder eines Nichtnullvektors konvergieren nicht. Die Verschachtelung ist also wesentlich. Für den Betrag liefern `PolarOrder` und `PolarEnergy` nichtpositive Nebendiagonalen, nichtnegative Zeilensummen und eine endliche Dirichletform. `PolarPositive` führt diese Positivität zum globalen Faktor. Ein unabhängiger Positivitäts- oder gemischter Gram-Satz wird am Endpunkt nicht vorausgesetzt.

**Offen** bleiben der konkrete gewichtete Operator auf den Namen und sein skalarer Energienachweis mit der richtigen Normierung. Das analytische Argument in A.2 hat einen anderen Nachweisstatus. Ein unbedingter nativer Beweis der globalen Konstruktion liegt damit noch nicht vor.

## CL-397 · Stärke und Rest der Faktorisierung

Die Koeffizienten sind Paare reeller Klassen `TreeR QStar`. `UnitSplitting` verlangt einen in Prop bezeugten Kehrwert des Leitkoeffizienten. `AllSplit` behauptet in Prop die Existenz einer Liste passender Länge mit punktweiser Faktoridentität für jedes Argument. Es gibt keine globale Auswahlfunktion auf Klassen. Schon eine Nullstelle von \(az-1\) für jedes bloß negativ als ungleich null bekannte \(a\) liefert eine Inverse. `Track.nonzero_strength` zeigt die Äquivalenz der Fassung mit \(a\ne0\) zur Fassung mit Inversenzeuge zusammen mit dem projektspezifischen Markov-Prinzip.

`ApproximateSplit.lean` beweist `Track.from_approximate`. Vorausgesetzt sind pro monischem Polynom positiven Grades endliche Listen gaußrationaler Stellen für jede Stufe, in einer gemeinsamen Region, auf der ihr Produkt das Polynom mit vorgegebener dyadischer Genauigkeit approximiert. Eine konsistente Reihenfolge der Listen wird nicht verlangt. Aus der Produktschranke folgt die Existenz einer nahen Stelle der nächsten Liste. Rationale Suche, Cauchy-Namen beider Komponenten, Horner-Stetigkeit und Division liefern die exakte Existenzbehauptung. **Offen** bleibt die uniforme Herstellung jener endlichen Approximationen. Als mathematischer Vergleich dient [Ruitenburg, Theorem 3.13](https://www.mscsnet.mu.edu/~wim/publica/roots_new.pdf#page=18). Im Lean-Importpfad wird der externe Satz nicht verwendet.

## A.2 · Vorschlag und Votum

Zustimmung zum [fünfteiligen Vorschlag](https://github.com/antaris82/CNNA-Research/blob/80fb8d737171673cc5a83f690684d8a57789e609/evidence/claude/a2-central-theorem/REPORT_2.md) mit expliziter Symmetrieklasse. In der Satzprobe stehen die Übersicht auf Seite 7 und die Belege im globalen Abschnitt. Für feste Breite schließt schon die Symmetrie der Zwei-Test-Grenzen eine Vierteldrehung aus. Bei einer Umbenennung transportiert die Kantenpermutation die Sektorbilder. Nach Entfernung dieser Permutation verbleibt ein Skalar. Eine positive Kindkomponente kann damit nicht auf den negativen Operator übergehen. Die zusätzliche Invarianz benötigt Gleichheit der ersten beiden Gewichte. Der Vorzeichenwechsel einer Basis ist von der Umkehr einer Elternrelation getrennt. Die Gewichte des Shifts ändern keine primitiven Leitwerte.

Die drei gesonderten Kandidaten OmegaDirection, PairLLPOBridge und ResponseOrientation wurden lokal mit ihren ursprünglichen Bytes gebaut und nachgespielt. Ihre Protokolle stehen getrennt im ZIP. Das Umbenennungsargument für den vollen Operator ist weiterhin analytisch. Die Satzprobe ist für die Abstimmung bestimmt und enthält den Querverweis auf die vorgeschlagene Trennung Y.1/X.1. Die registrierte A.2R16 und das Register bleiben unverändert.
