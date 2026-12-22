# Verstärkung als Test der Kontaktregel

Das Zusammenlegen identischer Bilanzen in [Kontakte.md](Kontakte.md) ist eine hypothetische Operation am Zähler. Die folgende zweite Prüfung arbeitet mit einer Familie von **tatsächlich definierten Eingaben** des Ω-Apparats. Eine Verstärkung bezieht sich hier auf die anfänglichen Portkoordinaten bei unverändertem Marker. Ein aktives Verstärkerbauteil wird nicht vorausgesetzt oder konstruiert.

## 1. Ableitung auf der Eingangsseite

Fixiert seien der Anker $p$, der Arm $i$, der Block $k$ und einer der beiden Schreibkontakte $e$. Mit $C(q)$ bezeichnen wir die kumulierte Eingabe `cash p q i e k` in unnormierten Registereinheiten. Sie enthält die Summe der abgeschlossenen früheren Blöcke und die frischen Beiträge bis einschließlich des betrachteten Kontakts. Die Energien der tatsächlich verwendeten Schreibmoden sind über `binding` und `cash_eq` angebunden.

Für die Familie $q^{(n)}=2^n q$ beweisen [GainLaw.lean](GainLaw.lean) und [GainTest.lean](GainTest.lean)

$$
C(\lambda q)=\lambda^2C(q),\qquad T(\lambda q)=\lambda^2T(q),\qquad
C_n=C(q^{(n)})=4^n C_0 .
$$

Die Gleichungen folgen aus der Linearität der Portentwicklung und den quadratischen Registerwerten. Dazu muss kein ganzzahliger Ausgabestand definiert sein. $n$ zählt verschiedene Präparationen mit größerer Amplitude, keine aufeinanderfolgenden Schritte im selben Lauf.

## 2. Zu prüfende Eigenschaften der Ausgabeseite

Ein Testpreis $P>0$ wird am Ausgangsversuch kalibriert und für die Verstärkungsreihe **festgehalten**. Für $q=q_*=(1,-1)$ lautet er $P=2G$. Eine erneute Wahl $2G\,T(q^{(n)})$ bei jeder Stufe würde ebenfalls mit $4^n$ wachsen. Dann entfiele der folgende Test.

`Envelope P W m` bedeutet, dass es eine Folge kumulierter ganzer Ausgaben $A_n\ge0$ und eine endliche, von $n$ unabhängige Zahl $R$ gibt, mit $A_0=m$ und für jede Stufe

$$
0\le C_n-A_nP\le R,\qquad A_{n+1}+1\le4(A_n+1).
$$

Die erste Bedingung verbietet ungedeckte Ausgaben und unbeschränkt wachsendes Guthaben. Es wird kein Rest $<P$ verlangt. Die zweite besagt, dass die vierfache Eingabe höchstens viermal den vorherigen Stand plus drei Einheiten liefert. Sie ist eine **zusätzliche Forderung an den Zähler**. Die quadratische Verstärkung der Eingabe allein impliziert sie nicht. Ein Gerät mit einer festen Sättigungsgrenze für die Zahl der Marken pro Kontakt kann die erste Bedingung bei positiven Eingaben und unbeschränkter Verstärkung nicht erfüllen.

## 3. Was dadurch erzwungen wird

Aus $A_{n+1}+1\le4(A_n+1)$ folgt $A_n+1\le4^n(m+1)$. Wenn $C_0>(m+1)P$ wäre, müsste die Differenz $4^n(C_0-(m+1)P)$ trotz positiven Anfangswerts durch $R$ beschränkt bleiben. `power_bound` und `envelope_bound` widerlegen dies archimedisch. Damit gilt

$$
mP\le C_0\le(m+1)P .
$$

Die obere Grenze ist zunächst **geschlossen**. Für die Idealbahn liefert `ideal_interior` an jedem **unverstärkten** Früh- oder Spätkontakt strikt $jP<C_0<(j+1)P$, wobei $j$ der bekannte Referenzstand ist. Zusammen erzwingen die beiden Ungleichungen $m=j$.

In der anderen Richtung konstruieren `quad_cells` und `envelope_exists` eine zulässige Folge auf allen Verstärkungsstufen. Nur für diesen Existenzbeweis werden die halboffenen Zellen benutzt. Die Prüfung in $\mathbb Q(\sqrt7)$ behandelt auch exakte Gleichheit konstruktiv. Diese Unterscheidung ist nötig. Am späten Kontakt von Block null liegt $C_0/P=1/2$. Bereits $C_1/P=2$ ist ganzzahlig. Eine Annahme strikter Zwischenlage auf allen Verstärkungsstufen wäre falsch.

Damit beweist `sweep_output` für die Idealbahn, jeden Anker, beide Arme, jeden Block und beide Kontakte

$$
\mathrm{Envelope}(2G,(C_n)_n,m)\quad\Longleftrightarrow\quad m=j .
$$

`local_contact_laws` in [LocalApparatus.lean](LocalApparatus.lean) setzt für den Preis die Skala aus einem eigenen Dreierfenster ein. Die Aussage gilt für jedes solche Fenster. Für eine kausale Anwendung muss die Kalibrierung bereits verfügbar sein. Der Satz vergleicht **kumulierte Stände** jeweils an einem fest gewählten Kontakt. Ein einziger physischer Übergang, der die Fortsetzungen über alle Kontakte gemeinsam realisiert, folgt nicht aus der Existenz einzelner Fortsetzungen.

## 4. Konkrete Unterscheidung am vierten Block

Für den frühen A-Kontakt in Block $k=3$ ist

$$
\frac{C_0}{P}=\frac32-\frac{15\sqrt7}{64}
+\frac{81}{337}\left(\frac12+\frac{45\sqrt7}{256}\right)
\approx1{,}1118633162 .
$$

Das Abwarten bis zum Spätkontakt ist gemäß der einfachen Bilanz zulässig. `sweep_forbids_delay` schließt die Fortsetzung dieses frühen Stands null unter den beiden Zusatzbedingungen aus. Die Rechnung benennt eine prüfbare Unterscheidung. Wer den Stand null wählt, müsste bereits nach zwei Amplitudenverdopplungen bei höchstens 15 ausgegebenen Einheiten mindestens $16C_0/P-15\approx2{,}7898$ Einheiten zurückhalten. Für eine unabhängig bekannte Obergrenze $R/P<2{,}7898$ würden in diesem Beispiel schon diese Stufen genügen. Die Dezimalwerte und diese endliche Illustration sind eine Auswertung der Formeln. Das Lean-Ergebnis verwendet das gesamte unbeschränkte Protokoll.

## 5. Reichweite

Der Hinweg leitet den Referenzstand aus einer anderen Spezifikation ab. Die Abschätzung $A_{n+1}\le4A_n+3$ trägt einen wesentlichen Teil der Selektionsinformation. Eine maximal ausgebende Ablesung besteht diesen Test automatisch. Dass die unveränderte Ω-Registerrunde diese Abschätzung als Gesetz eines separaten physischen Zählers hervorbringt, ist nicht nachgewiesen. Die Bedingung liefert ein konkretes Ziel für den nächsten Dynamikbeweis und einen Test für vorgeschlagene Mechanismen.
