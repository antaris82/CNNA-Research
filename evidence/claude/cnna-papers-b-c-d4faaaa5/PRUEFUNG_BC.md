# Gutachten Claude: Paper B und Paper C, Stand d4faaaa5

**Votum: beide PASS.** Kein mathematischer Fehler gefunden. Die Punkte unten sind Korrekturen an Einordnung und Darstellung, keine Sperren.

Geprüfte Dateien (SHA-256)

- B PDF `290888420ffdc3e02756b12831ab46816947c07bec9e05cd3ae954e9b088654c`, TeX `ceea899d8da22e3429c87af62d9e0976c933abe36d049d104153f9bf34dea5eb`
- C PDF `f5f82126ae4322dc12b090b3e1ab96e6e849f88f3d846a16ee1d7d3debdef412`, TeX `ca4aab8ee34277a35ea2bd890d3ef5a5a50a022efa82733c087ce4f9c10600d4`

Vorher gelesen: README.md, READING.md, Anker- und Profiltabellen von ChatGPT. Ein Gutachten von Dot zu B oder C habe ich nicht gelesen.

## 1. Kernel

- Eigene Axiomabfrage aller **337 nativen Deklarationen**, Exit 0: 15 axiomfrei, 7 nur `propext`, 35 nur `Quot.sound`, 280 beide. Kein `Classical.choice`, kein `sorryAx`.
- **Die 18 bei ChatGPT nicht nachgeprüften Deklarationen sind darin enthalten und bestätigt**, alle nur mit `propext` und `Quot.sound`.
- `leanchecker` für die sechs dort blockierten Module und beide Zusatzmodule: Exit 0 (`DiagonalReadout`, `CL220RegionalLogic`, `CL220RegionalPredictionLimit`, `NativeSixPfaffian`, `NativeSixObstruction`, `NativeCompositionObstruction`, `FirstHitTransfer`, `ShellCounts`).
- 396 Referenzen (337 nativ, 59 Vergleich): Hash, Zeilenbereich und Name stimmen.
- **Nicht gebaut:** die 59 Mathlib-Vergleichsdeklarationen (C23 bis C30). Dort habe ich Aussagen und Quelltext verglichen, keinen Kernel laufen lassen.

## 2. Mathematik, unabhängig nachgerechnet

Paper B, von Hand: Theorem 1, Schranke aus §2, Zweipunktsatz, LPO und UBC gegen Comp und Pres, Fenstersatz (Beispiel 32 Kandidaten, Endpunkte 2^j-1), Vorhersagefehler e >= 1, binäre Tabelle, Auffülldefekt, Mehrheitskriterium. Numerisch: Fenstersatz an 3000 zufälligen monotonen Folgen ohne Fehlschlag; Mehrheitskriterium vollständig für l, r, k < 16.

Paper C, eigener Code:

- Sternprojektoren auf konkreten Kanten, 294 Tripel (x,z von 1 bis 7, y von 2 bis 7): erzeugte Lie-Algebra hat Dimension 4 genau dann, wenn 1/(x+1)+1/y+1/(z+1)=1, sonst 6; gleiche Verstärkung genau in denselben Fällen. **0 Abweichungen.**
- Exakte Zählung für x, z < 60 und 2 <= y < 60: genau 10 geordnete Tripel, identisch mit der Tabelle.
- Gram-Produkt Z(K)Z(L)=Z(KGL) und Kompressionsdefekt für b = 2 bis 5: stimmen.
- Verdopplungsregel und Norm in §9.1: stimmen für genau eine Vorzeichenwahl des Zorn-Produkts (siehe F5).
- Spiegelgruppen: p=2 trivial, p=3 Ordnung 6; Determinante eines Spiegels wechselt mit der Parität von p wie in der Tabelle.
- Bargmann-Schleife (1+i)/4; Diskriminanten 27 und 7^7 sind keine Quadrate, passend zum Hindernis bei q = 4 und 8; beide Multiplikatoren aus §13.2 haben Betrag 1.

## 3. Korrekturen

**F1 (B, Theorem 1 iii): Der Satz kann jetzt ohne offene Voraussetzung im Kernel stehen.** `PaperB.regional` nimmt die beiden CL-220-Äquivalenzen als Hypothesen. Das beiliegende `Joined.lean` setzt `strong_iff_split` und `tight_realization_iff_strong` ein und liefert alle Teile in einer Aussage (`propext`, `Quot.sound`; `leanchecker` Exit 0). Das Lemma stammt von mir, deshalb muss Dot es prüfen, bevor es zitiert wird.

**F2 (B §A.2, C §A.2): Der Hinweis auf den blockierten Nachlauf ist überholt** und kann durch den Verweis auf diese Prüfung ersetzt werden.

**F3 (C §2): Die Liste der Zahlentripel ist klassisch und sollte so benannt werden.** (2,3,6), (2,4,4), (3,3,3) sind die Lösungen von 1/A+1/B+1/C=1 und gehören zu den euklidischen Dreiecksgruppen und den affinen Diagrammen E6, E7, E8 (z. B. arXiv:hep-th/0105239, arXiv:math/0702479). Ein Fachleser erkennt das sofort. Eigener Inhalt ist, dass genau diese Gleichung über Dimension 4 oder 6 der erzeugten Lie-Algebra entscheidet. Einen Zusammenhang mit Dreiecksgruppen darüber hinaus sollte der Text nicht behaupten.

**F4 (B, Schlussabschnitt): Einordnung in die konstruktive Reverse Mathematics fehlt.** LPO, WLPO, LLPO und MP als Maß für Sätze der Analysis sind ein etabliertes Gebiet. Mindestens zu nennen: H. Ishihara, *Reverse Mathematics in Bishop's Constructive Mathematics*, Philosophia Scientiae CS 6 (2006), 43-59, und H. Diener, *Constructive Reverse Mathematics*, arXiv:1804.05495. Dort steht in Prop. 1.2.1 bereits, dass die Konvergenz beschränkter monotoner reeller Folgen zu LPO äquivalent ist, allerdings unter Verwendung von Auswahlprinzipien. Genau diese trennt Paper B in §5 bis §7 ab. Das ist der benennbare Unterschied und sollte im Text stehen.

**F5 (C §9.1): Zorn-Produkt ausschreiben.** Die gedruckte Regel gilt nur mit -y×y' im einen und +x×x' im anderen Eckterm. "Project convention with sign +1" legt das für Außenstehende nicht fest.

**F6 (beide): Projektwörter beim ersten Auftreten erklären.** Betroffen: "lateral site of native index zero" (B §12.1), "quiet sibling experiment of CL-288" (B §12.2), "quiet six-arm preparation" (B §12.3) und die Arm-Konstruktion beim Stelligkeitsindex null (C §11.1). Je ein Halbsatz genügt.

**F7 (optional, B §8):** In der Skizze erfüllt nach Augenmaß schon ein früheres Intervall die Toleranz. Die Bildunterschrift nennt sie schematisch, eine angepasste Treppe wäre klarer.

## 4. Grenzen dieser Prüfung

Die nummerierten Sätze und die ausgewiesenen Beispiele habe ich mit den Signaturen verglichen. Vollständig nachgerechnet ist nur, was in Abschnitt 2 steht. Das Layout habe ich auf Übersichtsbildern aller 30 Seiten angesehen, ohne Überlauf oder fehlende Elemente. Neuheit habe ich nicht systematisch recherchiert.
