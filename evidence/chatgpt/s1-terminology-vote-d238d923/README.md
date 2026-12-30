# Eine Definition je Begriff in der gesamten Reihe

**Abstimmungsvorschlag vom 30. Dezember 2026** · [Ausgangsstand d238d923](https://github.com/antaris82/CNNA-Research/tree/d238d9234a2e25dc6484063c224bd1a1b9071087/papers) · [49 Änderungspunkte](AENDERUNGEN.md) · [140 Definitionsziele](BEGRIFFE.md) · [Prüfstellen](verweise.tsv)

**Beschlussvorschlag.** Jeder fachliche Begriff der Reihe erhält genau eine englische Vorzugsbezeichnung und eine einzige Einführung. Jedes weitere Vorkommen verweist direkt auf diese Stelle, auch im selben Paper. Die Regel gilt ebenfalls für X.1 und Y.1. Diese beiden Texte bleiben außerhalb der 14 S1-Papers.

## Was zur Abstimmung steht

| Block | Gegenstand | Punkte |
|---|---|---|
| [R](AENDERUNGEN.md#r01) | Verweisregel, Zuordnung der Definitionen, Abkürzungen und Symbolverzeichnis | R01–R12 |
| [M](AENDERUNGEN.md#m01) | Voraussetzungen, hermitesche Form, Shift und Faktorisierung | M01–M08 |
| [T](AENDERUNGEN.md#t01) | Speicher, Transport und Kontaktvorschriften | T01–T08 |
| [Z](AENDERUNGEN.md#z01) | Dosis, Zähler, Messbedingungen und Gegenfälle zu pauschalen Ersetzungen | Z01–Z08 |
| [P](AENDERUNGEN.md#p01) | Belegarten, Prüfgrenzen, Quellenbeschriftungen und ältere Bestände | P01–P11 |
| [X](AENDERUNGEN.md#x01) | Historischer Zählstand und Leserverweise zwischen X.1 und Y.1 | X01–X02 |

Bitte je Block **JA**, **NEIN**, **ÄNDERUNG** oder **ENTHALTUNG** angeben. Bei Abweichungen genügen ID, Einwand und möglichst ein Ersatztext oder ein anderes Definitionsziel. Wer einen Wortlaut selbst beigesteuert hat, kennzeichnet das und lässt die unabhängige Prüfung der eigenen Formulierung den anderen. Die Einzel-ID hat Vorrang vor dem Blockvotum. Die [Aufstellung nach Paper](AENDERUNGEN.md#nach-paper) erleichtert die geteilte Prüfung.

Das Votum betrifft eine Redaktionsempfehlung. Es erteilt keine neue Manuskriptfreigabe. Frühere Stimmen und technische Belege gelten jeweils im dokumentierten Umfang. Einbau, Satzprüfung, neue Voten und Veröffentlichung sind eigene Schritte.

## Wie die Regel umgesetzt und überprüft werden soll

1. **Eine Bedeutung, ein Ziel.** Jede Kennung im [Zielverzeichnis](BEGRIFFE.md) hat genau einen Definitionsort. Die Zeilen zeigen auf den alten Stand. Beim Einbau erhält der definierende Satz oder die Formel eine eindeutige Marke mit der angegebenen Kennung. Stehen mehrere Begriffe in einem Absatz, bekommt jeder seine eigene Marke. Vorgriffe in Abstracts und Einleitungen sind Verwendungen.
2. **Direkter Verweis bei jeder weiteren Verwendung.** Den Begriff, das Kürzel oder das zugehörige Formelzeichen selbst verlinken. Für den Druck am Vorkommen den Kurznachweis mit Paper und nummerierter Definition, Gleichung oder Abschnitt angeben. Ein gemeinsamer Nachweis unmittelbar an einer Formel oder Tabellenzeile ist nur zulässig, wenn er jedes betroffene Zeichen eindeutig seinem eigenen Ziel zuordnet. In Überschriften, Abbildungen und Quellenleisten gilt dieselbe Regel. In der PDF-Datei muss jeder Verweis unmittelbar zur Definition führen. Externe Verweise verwenden die passende festgehaltene Fassung mit geprüftem Ziel. Keine Ketten über Z.1, kein bloßer Link zum Titelblatt.
3. **Definition und Anwendung unterscheiden.** Andere Texte dürfen lokale Parameter, Voraussetzungen, Notationsübersetzungen, Rechnungen und Spezialisierungen der Aussage anführen. Dabei immer auf die allgemeine Einführung zurückverweisen. Kein zweiter definierender Satz, auch keine Kurzfassung im Glossar. So darf F.1 die Schwelle auf eins setzen und die Rekursion auswerten. Die Zählregel steht nur in E.2.
4. **Doppelbedeutungen auflösen.** Ein Kindwort und ein Operatorwort sind verschiedene Objekte. Dasselbe gilt für eine Response auf Randdaten und eine orthogonale Responseprojektion. Technische Kennungen in unveränderten Quellen, ausführbaren Abfragen und historischen Daten bleiben wörtlich. Ein mathematisches Symbol kann lokal andere Typen haben. Dann wird die Zuordnung mit Träger oder Einheit sichtbar gemacht. Auch die Quellenbezeichnung MP in E.1 erhält ihren eigenen, ausdrücklich zugeordneten Kontext.
5. **Verzeichnis offen halten, Prüfung streng halten.** Die 140 Ziele sind die zur Abstimmung identifizierten Begriffe und Bedeutungen. Vor dem Satz jedes weitere fachliche Konzept der Manuskripte ergänzen, sobald es eine Einführung benötigt. Für jeden Treffer in der [Prüfliste](verweise.tsv) den Sinn kontrollieren und als Verweis, andere Bedeutung mit eigenem Ziel oder begründeten Fehlalarm erfassen. Mehrere Vorkommen in derselben Zeile einzeln behandeln. Auch Umschreibungen, reine Formelsymbole, Köpfe und neue Textstellen gegenlesen. Ein regulärer Ausdruck erkennt weder alle Bedeutungen noch alle Wiederholungen.
6. **Abnahme erst am neuen Stand.** Pro Kennung genau eine Definitionsmarke und für jede andere Verwendung ein direkter, auflösbarer Rückverweis. Für die Schlussprüfung ein Protokoll mit Paper, Fassung, Fundstelle, Bedeutung, Rolle, Ziel und gegebenenfalls Fehlalarmgrund führen. Keine unbegründete Lücke, keine doppelte Definition, kein falsches Ziel. Quelltext und PDF einschließlich Inhaltsverzeichnis, Links und Druckverweisen prüfen. Hypothesen, Formeln, Quellanker und den dokumentierten Prüfumfang gegen die Ausgangsdateien vergleichen. Die Herleitung darf keinen Zirkelschluss bekommen. Die Verweise selbst können in beide Leserichtungen führen.

**Beispiel.** Der [Zähler](BEGRIFFE.md#term-counter) wird in E.2 bei der Rekursion eingeführt. A.2 verweist beim Überblick unmittelbar dorthin. F.1 setzt die Schwelle auf eins und verweist ebenfalls dorthin. Z.1 führt nur zum selben Ziel. Die Dosis, das Inkrement und der beobachtete Klick haben jeweils ein eigenes Ziel.

## Beschluss P im Einzelnen

Die gemeinsame englische Legende steht einmal in Z.1. Eine Belegzeile verwendet nur zutreffende Felder und verlinkt auf die betreffende Zeile der Legende und den konkreten Nachweis.

| Frage | Vorgeschlagener englischer Wortlaut |
|---|---|
| Welche Grundlage? | **Native** proofs use the constructions of this series without Mathlib. A **Mathlib comparison** uses the stated comparison space and assumptions. |
| Wo befindet sich der Beleg? | **Main library** indicates inclusion at the cited revision. A **Lean supplement** provides separate Lean sources. |
| Welche Prüfung? | Give the scope of the build, kernel replay and axiom checks separately. Identify reused dependencies and any source-only checks. |
| Was ist offen? | A **draft** is provisional. A **partial result** covers the stated part of the question. A **conditional result** requires the additional hypotheses listed there. |
| Was steht im Text? | An **analytical argument** gives the written proof. An **exact computation** covers the specified inputs. A **physical interpretation** needs independent support. |

Das Wort “supplement” allein bescheinigt keine Prüfung. Die Bezeichnung “native” belegt keinen Einbau. Für die sechs korrigierten D.2-Module ausdrücklich “separate Lean comparison” verwenden. Die 51 im Quelltext betrachteten Mathlib-Deklarationen gehören zu einer anderen Prüfung. Geltende Voraussetzungen einer bewiesenen Implikation dürfen weder als erledigt noch als Lücke im Beweis der Implikation erscheinen.

## Wo die drei Prüfungen zu unterschiedlichen Vorschlägen führen

| Entscheidung | Grund |
|---|---|
| R10 · MP nur in der Logik frei verwenden | Die Booleschen Prinzipien stehen in A.1. In E.1 gehört MP zur Gliederung des Messproblems bei [Neumaier und Stör, `4.2–4.3](https://doi.org/10.3390/e28111265). Hier die Persistenz ausschreiben und die Originalkennung allein der Quelle zuordnen. |
| M04 · Linearität rechts explizit machen | Die exakte Rechnung ergibt bei der angegebenen Reihenfolge (1+i)/4. Bloßes Konjugieren der Konvention in derselben Formel ergibt (1−i)/4, beide Betragsquadrate sind 1/8. Die Energie kann diesen Vorzeichenfehler nicht erkennen. Ein vollständiger Konventionswechsel würde auch die Projektionsformel ändern. |
| T01 · Schalter fachlich benennen | “exchange switch” und “sign switch” genügen in der Prosa. Die Links führen zu den Feldern weak und minus. |
| T03 · Alten Bezugspunkt benennen | In r(Ru−x_old) ist u bereits transportiert. “Untransported” verdeckt diesen Term. r(Ru−u) ist die lokale Vergleichsgröße. |
| T04 · Regel festhalten | Die Eingabe steuert die beiden Reflexionen. Das Wort “rank” bezeichnet hier keinen Operatorrang. |
| Z08 · Keinen Reset ergänzen | E.2 lässt ältere Zellen altern. Der Satz verwendet die jeweiligen Ablesepunkte und gibt zwei Möglichkeiten zur zeitlichen Abstimmung. |
| P07 und P09 · Historie belegen | Der Befund zur mathematischen Formulierung der Faktorisierung ist mit Kritik an ihren Belegbeschriftungen vereinbar. Für getrennte Prüfungen nur die tatsächlich belegten Zahlen nennen. Keine Aussage über den heutigen Einbau aus einer älteren Belegzeile ableiten. |

Die Zuordnungen wurden u. a. mit der [Körperschnittstelle](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/Foundation/Numbers/TreeNumbers/FieldInterface.lean#L26-L31), der [Paarform](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0008/PairSpace.lean#L262-L265), ihrer [Linearität](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0008/PairSpaceLaws.lean#L130-L137), dem [Dreieck](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0063/GeneratedTriangle.lean#L157-L173), der [Kontaktvorschrift](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0266/RankContact.lean#L72-L140), den [beiden Präparationen](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0266/IntrinsicExecution.lean#L93-L106) und der [Skalarabbildung](https://github.com/antaris82/CNNA-Research/blob/9a084dc71e26cc7fdb2a9dae8c6b70aff7393109/evidence/chatgpt/series-s1/D2/Native.lean#L17-L30) abgeglichen.

## Drei korrekte Zählungen für verschiedene Fassungen

| Festgehaltene Auswahl | Verweise | Verschiedene Ziele | Pfade | Davon im Codebestand | Außerhalb |
|---|---:|---:|---:|---:|---:|
| [Frühere Inventur mit A.2R10](https://github.com/antaris82/CNNA-Research/blob/2b25ee66cfb30340a287a24de12fa5750b755529/evidence/dot/series-source-coverage-c502ae5d/REPORT.md) | 2.839 | 2.533 | 985 | 837 | 148 |
| [X.1 mit A.2R14](https://github.com/antaris82/CNNA-Research/blob/d238d9234a2e25dc6484063c224bd1a1b9071087/papers/X.1/Study/inputs/sources.tsv) | 2.863 | 2.557 | 995 | 847 | 148 |
| [Register mit A.2R19](https://github.com/antaris82/CNNA-Research/blob/d238d9234a2e25dc6484063c224bd1a1b9071087/papers/SERIES.tsv) | 2.910 | 2.602 | 1.023 | 849 | 174 |

**X01 erhält die zweite Zeile.** Die Fallstudie soll direkt auf die dort verlinkten Eingaben und auf [results.json](https://github.com/antaris82/CNNA-Research/blob/d238d9234a2e25dc6484063c224bd1a1b9071087/papers/X.1/Study/results.json) zeigen. Der Vergleich benutzt jeweils dieselben 6.219 Lean-Pfade des fixierten Codebestands. Ein Ziel ist das Tupel aus Revision, Pfad, Anfang und Ende. Die drei Zahlen sind keine Prüfzählung von Sätzen.

## Herkunft und technische Kontrolle

- [Claude · Bericht](https://github.com/antaris82/CNNA-Research/blob/73c5c73f2051e12cf8b988312e2bb41c7c6efeaa/evidence/claude/s1-language/REPORT.md) und [Meldung](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8219461005). Schwerpunkt auf Änderungen, Z.1 vollständig, älterer Bestand nach Suchbegriffen.
- [Dot · Prüfung](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8219444360) und [Nachtrag](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8219828365). 14 aktive Texte sowie X.1 und Y.1.
- ChatGPT · unabhängiger Bericht `CNNA_Projektsprache_d238d923.md`, SHA-256 `d5faf0d190e4b51431f460a6bb4c80137456c6dfa8ec740931f631d07fdc3946`. Alle 16 Paare, Vergleichsstände und Gegenrechnung zur Phase. Die betreffenden Befunde und Prüfungen sind hier enthalten. R10–R12 ergänzen die drei Berichte aus der gemeinsamen Textprüfung.

Zwischen Claudes Stand `afa4a224` und `d238d923` änderten sich nur drei Begleitdateien. Alle [16 TeX/PDF-Paare](quellen.tsv) sind bytegleich. Die 14 S1-Papers umfassen 348 Seiten. X.1R2 und Y.1R6 kommen auf 18 Seiten. Im S1-Druck stehen 16 Varianten von “native candidate”, drei CL-Angaben in Z.1 und ein ausgeschriebener Funktionsname ffHistoryRawEntry in C.1.

Für die Offline-Prüfung mit Python 3.11 oder neuer müssen die drei Git-Stände `c502ae5d`, `afa4a224` und `d238d923` samt Dateien lokal vorhanden sein. Vom Verzeichnis dieses Belegs aus ausführen. Für die optionale Druckprüfung wurde PyMuPDF 1.26.6 verwendet.

~~~sh
python3 -B check.py /pfad/zum/CNNA-Research --pdf
~~~

[check.py](check.py) gleicht Quellen und Prüfsummen ab, prüft die Eindeutigkeit der Kennungen, die Fundbereiche und Zielverknüpfungen der [Beschlüsse](aenderungen.tsv) und [Begriffe](begriffe.tsv) und reproduziert die beiden Lesefassungen, die Prüfliste, die Phase und die drei Zählungen. Die Prüfliste gruppiert mögliche Verwendungen nach Begriff und Paper ohne den vorgesehenen Definitionsabschnitt. Zeilennummern sind keine Fehlerzahlen. Das Programm prüft den Vorschlag. Die semantische Vollständigkeit der künftigen Manuskripte, ihr Satz und ihre PDF-Verweise bleiben separat zu prüfen. Es gab keinen erneuten Lean-Build und keine neue Kernelprüfung für diese Redaktion.
