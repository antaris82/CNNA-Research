# CL-397 · Konstruktiver Fundamentalsatz für Polynome über der nativen komplexen Ebene

**Autorenfassung vom 30. Dezember 2026 zur unabhängigen Prüfung in [#111](https://github.com/antaris82/CNNA-Research/issues/111).** Isolierter Lean-Beweis. Der Katalogeintrag ist offen. Der Zweig enthält weder eine Reservierung noch ein Integrationsereignis.

## Statement and scope

Basis ist [a6374033](https://github.com/antaris82/CNNA-Research/tree/a63740334ef141ccc813a6149a1b44d1bad835fb) mit Lean 4.35.0. Es gilt der Namensraum `CNNA.WordPolar.Track.FTA`. Ein Name `Z` besteht aus zwei rationalen Cauchyfolgen mit Modul. Sein Wert ist ein Punkt der Ebene `r173RotationCoord` über `TreeR QStar`. Der Leitkoeffizient steht separat, die restliche Liste beginnt beim konstanten Glied.

Für Namen `a,b` mit `value a * value b = 𝟙` und jede Liste `cs` liefert [solve](lean/FNative.lean) eine Liste von Wurzelnamen derselben Länge. Für jedes Argument gilt die Produktidentität. Zusätzlich ergibt das Ausmultiplizieren über `expand` genau die Liste der ursprünglichen Koeffizientenwerte. Jedes Listenelement ist eine Nullstelle. Bei Grad null ist die Liste leer. Bei positivem Grad liefert [unitRoot](lean/FFactors.lean) separat einen Wurzelnamen.

Die Daten enthalten für jede Stufe j eine gaußrationale Liste vom richtigen Grad und eine gemeinsame rationale Radiusschranke. Auf der ganzen zugehörigen Scheibe gilt an allen gaußrationalen Argumenten u

$$
\left|p(u)-a\prod_{v\in L_j}(u-v)\right|\le 2^{-j}.
$$

Jeder Listenpunkt liegt in dieser Scheibe und hat damit Rest höchstens $2^{-j}$. Für den monischen Fall implementiert [producer](lean/FLists.lean) direkt den unveränderten Typ [Track.Approximation](lean/ApproximateSplit.lean). `approximateMonic` schließt dessen bisher fehlende Voraussetzung. `viaLists` setzt den alten Satz `from_approximate` ein.

## Reuse and dependencies

Sieben Dateien sind bytegleich mit den früheren ChatGPT-Entwürfen. `Quadratic`, `Boundaries` und `Deflation` stammen aus [17dbb7f4](https://github.com/antaris82/CNNA-Research/tree/17dbb7f4d08fef28a6c0d467fe7c52b58c2f2c2c/candidates/staging/chatgpt/omega-wold-quadratic-1f91a212/lean). `RootChain`, `RootLimit`, `LeadingCoefficient` und `ApproximateSplit` stammen aus [4ce8e38a](https://github.com/antaris82/CNNA-Research/tree/4ce8e38a9bec3a34c797a82a12cbd3ae9ecfedd6/candidates/staging/chatgpt/omega-polar-followup-1f91a212/lean). Die früheren Reduktionen liefern weder die rationale Suche noch deren Erfolgsbeweis für jedes Polynom. CL-395 bleibt ein eigener Vorgang.

Das native Inventar auf der Basis umfasst 3.427 Module. Der neu aufgebaute Katalog enthält 1.675 Einträge, 20.424 Anker und 382 Beweispflichten. CL-397 ist das vorhandene Ziel. Die Namenssuche in `inventory.py` dient der Orientierung. Verwendet werden insbesondere folgende Bausteine.

| Datei oder Modul | Verwendeter Inhalt |
|---|---|
| ConsolidatedR87.MetricComplexRoot | Quadrat des Betrags und `r87C_upper_root` für die obere Halbebene |
| Phase3_0263.NativePhaseMetric | Multiplikativität, Dreiecksungleichung und Differenznorm |
| LocalStar.FiveNonSquare | `FiveSq.tn_parity` für die Halbierung gerader Exponenten |
| Rootless_Global.G510CertifiedBooleanSearch | `omegaBooleanSearch_first` bei bewiesener Existenz eines Treffers |
| TreeAnalysis.CompletenessScope, CompletenessStrength | Grenzwerte der Namen, Eindeutigkeit und `approxAt_close` |
| Deflation, RootChain, RootLimit | `divide_step`, `divided_depth`, `regular`, `Approaches.eval`, `zero_limit` |
| LeadingCoefficient, ApproximateSplit | Normalisierung, logische Umkehrung, `precision`, `slack` und der alte Listenvertrag |

## Derivation and countercheck

Die Beweisdateien dieses Entwurfs und die sieben wiederverwendeten Entwürfe wurden von ChatGPT verfasst. Die Diskussion in [#111](https://github.com/antaris82/CNNA-Research/issues/111#issuecomment-8216914542) verwies auf die obere Wurzel und dyadische Drehungen. Der vorliegende Beweis kommt ohne die vorgeschlagene Mittelung über eine Gruppe von Einheitswurzeln aus. Es wurde kein fremder Lean-Entwurf in die neuen Dateien kopiert.

1. [FMod](lean/FMod.lean) und [FDirection](lean/FDirection.lean) liefern zu jedem positiven Exponenten k eine Einheitsrichtung g mit $g^k=i$. Für ungerade Exponenten genügt zunächst eine der Richtungen mit Potenz $\pm i$. Bei geradem Exponenten wird halbiert und die obere Quadratwurzel genommen. Die dritte Potenz korrigiert das negative Vorzeichen. Eine der vier Achsenrichtungen erzwingt einen strikt negativen gemischten Term.
2. [FLeading](lean/FLeading.lean) und [FBound](lean/FBound.lean) liefern bei positivem Mindestrest und beschränkten Daten einen gemeinsamen positiven Abstieg. Die Rekursion trennt einen hinreichend großen und einen hinreichend kleinen Koeffizienten mit überlappenden Schwellen. Im zweiten Fall wird der kleine Term in die Fehlerreserve aufgenommen. Eine Entscheidung über seine Gleichheit mit null entfällt.
3. [FResidual](lean/FResidual.lean) verwendet für ein Polynom p vom Grad n+1 und beliebiges v die Identität $p(X)-p(v)=(X-v)q_v(X)$. Nur $q_v$ vom Grad n wird nach Induktionsannahme zerlegt. Bei v=0 begrenzt das Produkt die Niveaumenge $|p(z)|\le |p(0)|$. Auf ihr kann der positive Abstieg nur endlich oft stattfinden. Das ergibt beliebig kleine Reste.
4. [FNear](lean/FNear.lean) wendet dieselbe Identität bei einem v mit kleinerem Restbudget an. Ist das Produkt der Abstände kleiner als $t^{n+1}$, so ist ein Faktor kleiner als t. `nearFactor` zeigt dies konstruktiv über strikte Zwischenvergleiche. Es folgt ein nahes u mit $p(u)=p(v)$. Diese Folgerung verlangt weder eine einfache Wurzel noch einen Abstand verschiedener Wurzeln.
5. [FNames](lean/FNames.lean) überträgt beide strikten Schranken durch Stetigkeit auf gaußrationale Punkte. [Scan](lean/Scan.lean) und [FSearch](lean/FSearch.lean) zählen Punkt und Zertifikatsgenauigkeit gemeinsam auf. Die Abbruchbegründung liefert einen existenziellen Treffer. Die ausführbare Suche benutzt ausschließlich rationale Vergleiche. Der kurze Vortest für den bisherigen Punkt und die fünf kleinen gaußganzen Punkte hat eine eigene Fehlerschranke und eine vollständige Rückfallstrategie.
6. [FRoot](lean/FRoot.lean) konstruiert eine reguläre Folge. Der Abstand aufeinanderfolgender Punkte ist in jeder Koordinate höchstens $2^{-(k+1)}$. Die Reste konvergieren gegen null. Damit schließt sich die Gradinduktion. `fundamental` benutzt weder die neuen Listen noch `viaLists`. Für Namensdaten ist keine Auswahl von Vertretern aus einem Quotienten nötig. Die Existenz von Vertretern wird ausschließlich innerhalb von Propositionen benutzt.
7. [FFactors](lean/FFactors.lean) führt synthetische Division auf Namen aus. Der Grad fällt um eins. [FCoeffs](lean/FCoeffs.lean) kehrt jeden Divisionsschritt auf Koeffizientenebene um. Dies prüft Vielfachheiten ohne Sortieren oder Gleichheitsentscheidung.
8. [FDisc](lean/FDisc.lean) und [FLists](lean/FLists.lean) erzeugen aus den so konstruierten Namen die verlangten endlichen Listen. Bei Grad N, gemeinsamer Radiusschranke B und Einzelabweichung bis $2^{-k}$ ist der Produktfehler höchstens $2^{-k}(1+2B)^N$. Man wählt m mit $1+2B\le 2^m$ und $k=j+mN$. Beim ursprünglichen Leitkoeffizienten berücksichtigt [FNative](lean/FNative.lean) zusätzlich dessen Betrag. Der monische Adapter setzt $j=2+(i+1)N$ wie im alten Vertrag. Die exakten Wurzeln sind intern hergeleitet und werden von keiner Eingabefunktion verlangt.

**Randfälle.** [FRegression](lean/FRegression.lean) zeigt für die echte Ausgabe zu $(X^2+1)^2$ den Grad vier, die Koeffizienten und dieselbe Produktfunktion wie bei $[i,-i,i,-i]$. Ferner werden $X^3$, ein invertierbarer Leitkoeffizient $-1$ und die Listengröße für jede Quartikstufe geprüft. Die Gleichheit der Produktfunktionen verlangt keine festgelegte Reihenfolge. Eine konstante Einheit hat keine Nullstelle. Für die Aussage über eine Nullstelle ist der positive Grad daher wesentlich.

## Primary sources

W. Ruitenburg, [Constructing Roots of Polynomials over the Complex Numbers](https://ncatlab.org/nlab/files/Ruitenburg-Roots.pdf#page=18), CWI Tract 84 (1991), 107–128, Theorem 3.13 und Folgebemerkung im abgerufenen Manuskript auf S. 18–19, geprüft am 30. Dezember 2026. Der dortige Existenzsatz für modulierte Cauchy-Namen erlaubt einen invertierbaren Koeffizienten bei irgendeiner positiven Potenz. Hier ist für die gradgenaue vollständige Zerlegung die Inverse des angegebenen Leitkoeffizienten bezeugt. Die Konstruktion über Polynome kleineren Grades und rationale Resttests ist im Code nachprüfbar. Die Literatur dient dem Vergleich. Ein mathematischer Neuheitsanspruch wird nicht erhoben.

## Implementation and build evidence

Das [Prüfpaket](../../../../evidence/chatgpt/cl397-fta-a6374033/replay-25.zip) enthält Skripte und Protokolle. [Alle Namen und Zeilen](../../../../evidence/chatgpt/cl397-fta-a6374033/surface.tsv) und [Zusammenfassung](../../../../evidence/chatgpt/cl397-fta-a6374033/summary.json) sind auch direkt einsehbar. Die Pfade in der ZIP sind im dortigen README erläutert.

- `python3 -B fresh.py "$CODE" "$OUT" 5` prüft 1.114 SHA-256-Werte und baut diese nativen Importe frisch. Rückgabewert 0.
- `python3 -B replay.py "$CODE" "$OUT/lib" "$OUT/replay"` führt einen isolierten Lake-Build mit Warnungen als Fehler aus. `leanchecker -v` spielt jedes der 25 Module einzeln nach. Die Axiomprüfung umfasst 879 Deklarationen einschließlich generierter Hilfsdeklarationen. 343 Quellendeklarationen, darunter 231 Theoreme, werden zusätzlich per `#print axioms` geprüft. Es erscheinen nur `propext` und `Quot.sound`. 18 der 25 Module sind neu. Den sieben früheren Dateien wurde kein neuer Beweis zugerechnet. Der gesamte Replay einschließlich der Ausführungstests endete mit Rückgabewert 0. Kein Mathlib-Import. Der installierte Lean-Kernel hat die Version 4.35.0, Commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc.
- Neun ausgeführte Datenprüfungen in `Execute.lean` liefern jeweils `true`. Dazu gehören zwei verschiedene Punkte für $X^2+1$, zweimal null für $X^2$, eine nichtmonische lineare Gleichung, ein Suchziel außerhalb der fünf Startpunkte und zwei Näherungen eines Wurzelnamens für die Quartik. Das vollständige Quartikprodukt wurde formal überprüft. Eine vollständige numerische Ausgabe aller vier Quartiknamen wurde nicht gemessen.
- `python3 -B crosscheck.py` prüft mit Brüchen 7.810 geordnete Faktorisierungen und Rückwärtsdivisionen sowie 14.058 Produktfehler. Der Austausch eines Vorzeichens bei unveränderter Wurzelmenge fällt auf. Dies ist eine eigene Kontrollrechnung des Autors und keine unabhängige Abnahme.
- Frühere Laufzeitversuche mit der allgemeinen Suche und der ursprünglichen Genauigkeitswahl überschritten lokale Zeitlimits von bis zu 90 Sekunden. Die Endfassung vermeidet die große Potenz im ausführbaren Genauigkeitstest. Die allgemeine Suche bleibt aufwendig. Es gibt keinen Anspruch auf eine praktikable Laufzeit für hohe Grade oder beliebige Namensdarstellungen.

## Result and remaining obligations

Das mathematische Ziel von CL-397 liegt als isoliert geprüfte Konstruktion vor. `nonzero_iff_markov` beweist zusätzlich die Äquivalenz der universellen Zerlegung aus bloßem Nichtnullsein des Leitkoeffizienten mit `TreeR.MarkovPrinciple`. Es wird weder ein globaler, auf Äquivalenzklassen wohldefinierter nummerierter Wurzelselektor noch eine Entscheidung über die Gleichheit zweier Namen bewiesen.

Der kanonische Katalog auf a6374033 führt CL-397 ohne Claim und ohne zugeordnete blockierende Teilaufgabe. ChatGPT hält eine andere aktive Reservierung. Ein berechtigter Bearbeiter muss die vorhandene Aufgabe regulär übernehmen, die Autorenschaft dieses Entwurfs beim Versiegeln erhalten und alle inhaltlichen Beiträge offenlegen. Unabhängige Prüfung, Host-Belege, Integration und Verifikation der Integration bleiben eigene Schritte.

## Integration and paper placement

Eine spätere Integration muss die sieben gemeinsamen Dateien mit CL-395 und dem 29-Modul-Entwurf abgleichen. Je gemeinsamer Datei genügt eine kanonische Quelle. Die neuen Deklarationen liegen unter `CNNA.WordPolar.Track` und `CNNA.WordPolar.Track.FTA`. Für B.1 §5.3 und die Querverweise in A.2 und Z.1 ist der Unterschied zwischen der analytischen Konstruktion und der hier formalisierten Gradinduktion wesentlich. Das Ergebnis ist mathematisch. Es trägt keine zusätzliche physikalische Aussage und ändert keinen S1-Stand.
