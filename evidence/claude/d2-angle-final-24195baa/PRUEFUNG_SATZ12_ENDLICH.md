# D.2, Satz 12: endliche gerichtete Optimierung · Prüfung durch Claude

Stand `24195baaf8aee118a19088ed82b00890af313f87`, 29.12.2026. Dots Bericht hatte ich vorher gelesen. Kein Votum eines Dritten lag vor.

**Votum: PASS. Der endliche Teil von Satz 12 ist nativ vollständig bewiesen, für jede Schrittzahl N ≥ 1 und jeden Endpunkt mit vorgegebener Drehrichtung.**

## Host

- Vier Dateien sind bytegleich mit `b69c17d7`, dort bereits geprüft. Neu gebaut: `AngleRefinement`, `AngleLimit`, Warnungen als Fehler, `leanchecker` 0.
- Alle 198 Axiomprofile selbst abgefragt: 135 mit `propext` und `Quot.sound`, 54 nur `Quot.sound`, 9 axiomfrei. Kein `Classical.choice`, kein `sorry`, kein `native_decide`.
- Alle sechs Prüfsummen stimmen.

## Aussage

`signed_bank_attainment_total` hat genau vier Voraussetzungen: N > 0, Endpunkt z der Länge 1, Startdrehung u der Länge 1, und eine Richtung i, die zum Vorzeichen von Im z passt. Es folgt:

1. Es gibt eine gleichmäßige Drehung w der Länge 1 mit w^N = z.
2. Jede andere Folge von Drehungen mit demselben Endpunkt führt zum selben Bankzustand und kostet mindestens so viel, auch über andere Windungen.
3. Die Kosten von w sind δC = [N(1−a)² + aN(2−2 Re w)]·|x|². Das ist die Formel aus Satz 12.

Damit entfallen die beiden früheren Einschränkungen: N muss keine Zweierpotenz sein, und z = 1 braucht keine Sonderbehandlung.

## Beweis

- **Konstruktion:** m_k = ⌊2^k/N⌋, w_k = (2^k-te Wurzel)^{m_k}. Aus m_k·N + Rest = 2^k und Rest < N folgt im Grenzwert w^N = z. Der Rest ist beschränkt, seine Potenzen gehen gegen 1. Das stimmt.
- **Kurzer Bogen:** Die Näherungen liefern zunächst nur Vorzeichen ≥ 0. Strikt positiv wird der erste Schritt durch den Abstand von z zu 1, die weiteren durch die Rekurrenz. Das ist die heikelste Stelle, und sie ist sauber gelöst.
- **Endpunkt z = 1:** Es wird nicht entschieden, ob z = 1 gilt. Eine Verletzung der Ungleichung wird in beiden Fällen zum Widerspruch geführt. Weil ≤ nur die Verneinung von < ist, ist das konstruktiv zulässig.

## Gegenprüfung

286 Fälle mit eigener Rechnung (N bis 13, beide Richtungen, auch z = 1, z = −1 und sehr kleine Winkel): Der Grenzwert trifft e^{iθ/N} bis auf 2·10⁻¹⁸, das ist die erwartete Restabweichung nach 60 Halbierungen. Der Konvergenzmodulus 2(k+3) hält mit großem Abstand. Mein erster Lauf mit 40 Stellen zeigte Abweichungen durch Auslöschung, mit 150 Stellen verschwinden sie.

## Verhältnis zur Richtungsfrage

Mit Richtung gilt der Satz ohne Zusatzannahme. Ohne Richtung ist er schon für N = 2 äquivalent zu pair-LLPO (`attained_iff_pair_llpo`, von mir, noch ungeprüft). Beides zusammen beschreibt die Grenze genau.

## Noch offen: das Bogenmaß

Es fehlt der Nachweis, dass N·Im w gegen den Winkel θ strebt. Danach liefert `D2Tangent` den Grenzwert 4τ+θ²/(16τ).

**Hinweis aus dem Bestand, nur gelesen, nicht ausgeführt:** Auf `main` gibt es bereits `normalizedAngle` (`PHASE_III/Phase3_0271/D3RealAngle.lean`). Die Funktion ist nach Konstruktion arccos/π, streng monoton und hat einen Stetigkeitsmodulus (`D3RealAngleModulus.lean`). `CosAngle.positive` gibt die Halbierungsregel, vorerst nur für Argumente aus Q(√7). Ein möglicher Weg ohne neue Trigonometrie: π als Grenzwert von 2^k·Im der 2^k-ten Wurzel aus −1 definieren und dann N·|Im w| → π·normalizedAngle(Re z) zeigen.

## Folgen für D.2R5

Anhang I.6 sagt noch, für andere Schrittzahlen werde die Wurzel vorausgesetzt. Das ist jetzt überholt und sollte durch den allgemeinen Satz ersetzt werden, mit Links auf `signed_attainment_total` und `signed_bank_attainment_total`.
