# CL-277 – Wann steht die Seite schon vor dem Ende fest?

**Native Nachfolgestudie:** [FirstEventTreeN.lean](../src/FirstEventTreeN.lean) überträgt alle 23 ursprünglichen öffentlichen Theoremnamen auf `TreeN`, einschließlich des ersten robusten Zeitpunkts und der Entscheidungssätze. Die diskrete Kontenstruktur und ihre Herleitung aus Ω bleiben offen; unabhängige Prüfung und Integration stehen aus. Die folgenden Abschnitte dokumentieren die ursprüngliche Vergleichsrechnung.

**Vergleichsrechnung, nicht nativ.** Die externe Lean-Studie `FirstEvent.lean` importiert ausschließlich `Init` und formuliert Konten, Zeitstufen, Schwellen und Fortschritt über Leans eingebauten Typ `Nat`. Sie untersucht eine Reduktion mit zwei kumulativen Ausgängen. Vorausgesetzt sind ganzzahlige, nichtnegative Konten \(L_n,R_n\), die nie abnehmen, ein freier Rest \(S_n\) und eine gemeinsame Bilanz \(L_n+R_n+S_n=B\). Damit ist die Unumkehrbarkeit der Buchungen bereits eine Zusatzannahme. Beide Seiten dürfen gleichzeitig wachsen. Die Formeln setzen keine Raumzeit, Strahlungsart oder Detektorposition fest.

## Ein überprüfbares Kriterium

Die Seite steht unter jeder denkbaren vollständigen Verteilung des Rests genau dann fest, wenn

\[
  |L_n-R_n|>S_n.
\]

Für die Notwendigkeit genügt es, den ganzen Rest der schwächeren Seite zu geben. Bei Gleichheit wäre damit ein Gleichstand möglich. Die Bedingung ist äquivalent zu einer strikten Mehrheit am **Gesamtbudget** und bewahrt dieselbe Seite für immer (`locked_iff_robust`, `locked_iff_majority`, `Ledger.stable_iff`). Sind nur spezielle Fortsetzungen erreichbar, kann die wirkliche Dynamik die Seite schon früher festlegen. Bei \((L,R,S)=(4,1,2)\) ist der Ausgang robust, bei \((3,1,3)\) noch offen.

Für positive ganzzahlige Schwellen \(a,b\) ergibt **jede** vollständige Verteilung genau einen Treffer genau für \(B+1=a+b\) (`universal_read_iff`). Unterhalb passen beide Konten unter die Schwellen, oberhalb sind zwei Treffer möglich. Für gleiche Schwellen \(q\) folgt \(B=2q-1\). Dann ist der erste robuste Zeitpunkt auch die erste Schwellenüberschreitung im Sinne von \(\ge q\). Der andere Kanal kann weiter ein positives Gewicht haben.

## Zeit, Symmetrie und Logik

Bei jeder positiven Reserve möge diese binnen \(D\) Schritten strikt sinken. Unter dieser zusätzlichen Fortschrittsbedingung ist \(S_{n+S_nD}=0\). Für \(B=2q-1\) liefert `Ledger.first_event` eine berechenbare erste robuste Stufe \(j\le S_0D\) und dieselbe exklusive Schwellenanzeige für alle späteren Stufen. Die Schranke wird bei \(D=1\) erreicht, wenn zuerst \(q-1\) Einheiten links, dann \(q-1\) rechts und erst die letzte Einheit links gebucht werden. Bleiben die Konten gleich, ist Fortschritt bei ungeradem Budget unmöglich (`Ledger.symmetric_stall`). Eine deterministische, vertauschungssymmetrische Entwicklung aus einem exakt symmetrischen Gesamtzustand müsste diese Gleichheit bewahren. Hier liegt eine eigenständige Beweispflicht für die Dynamik.

Ohne Fortschrittsannahme ist bereits für \(B=1\) die Aussage „für jede solche Bahn tritt irgendwann eine robuste Mehrheit ein oder sie tritt nie ein“ äquivalent zu LPO. Der allgemeine Schluss von der doppelten Negation auf das Eintreten ist äquivalent zum Markov-Prinzip für Binärfolgen. `pulse` bucht genau beim ersten wahren Bit, umgekehrt bildet `signal` jeden endlichen Mehrheitsvergleich auf ein Bit ab. Beide Richtungen sind formalisiert (`event_decision_iff_lpo`, `event_extraction_iff_mp`). Das betrifft unbeschränkt quantifizierte Bahnen. Für einen konkret eingeschränkten Prozess kann ein endlicher Nachweis ausreichen.

## Verfeinerung und kontinuierlicher Grenzfall

Eine positive ganzzahlige Skalierung aller drei Größen bewahrt das strikte Kriterium (`scale_lock`). Wer hingegen bei Verdopplung der Auflösung sämtliche neuen Aufteilungen zulässt, erhält auch \((B,B,0)\), das bei keiner gemeinsamen Schwelle exklusiv ist (`split_twice_obstruction`). Ein physikalischer Schluss aus der Parität verlangt daher einen Beleg für die Unteilbarkeit oder eine Einschränkung der erreichbaren Zustände.

**Analytische Ergänzung außerhalb des Lean-Moduls.** Bei reellen monotonen Konten mit derselben Bilanz und \(S_n\to0\) sei \(d_n=L_n-R_n\). Für die vorausgesetzten Grenzwerte gilt \(|d_\infty-d_n|\le S_n\), weil die beiden ausstehenden Zuwächse zusammen höchstens \(S_n\) ergeben. Eine endliche robuste Stufe liefert somit eine positive untere Schranke für \(|d_\infty|\). Umgekehrt genügt bei zertifiziertem \(|d_\infty|\ge\delta>0\) jede Stufe mit \(2S_n<\delta\). Ein Restmodul liefert dafür eine Frist. Die positive Trennung muss aus der Dynamik begründet werden. Auch bei stetiger Zeit muss die offene Bedingung keinen ersten Zeitpunkt besitzen, etwa für \(L(t)=t,R(t)=0,S(t)=1-t\) auf \([0,1]\), wo sie genau für \(t>1/2\) gilt.

Für **CL-277** ist die Studie nur ein mathematisches Vergleichsmodell; sie genügt nicht als nativer Support-Entwurf. Eine native Fassung muss Konten, Zeitstufen und die nötigen diskreten Ordnungs- und Rechenidentitäten aus der NumberFoundation konstruieren und die einschlägigen Beweise erneut führen. Die Übertragung auf die reellen Ω-Energien verlangt zusätzlich eine Herleitung der diskreten Buchungseinheiten oder eine passende reelle Alternative. Offen bleiben insbesondere die Ableitung der Konten, ihrer Monotonie trotz Rückwirkung aus Ω, der Fortschrittsrate und der physikalischen Bedeutung einer Mehrheitsanzeige. Ein eindeutiger Schwellenwert impliziert weder das Verschwinden der anderen Amplitude noch eine Verteilung einzelner Messergebnisse.
