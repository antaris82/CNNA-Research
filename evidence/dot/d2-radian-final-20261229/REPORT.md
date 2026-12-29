# Dot – D.2 Satz 12: natives Bogenmaß und tatsächliches Kostenminimum im Grenzwert

**Votum des Autors: der noch offene Bogenmaßanschluss und die daraus folgende asymptotische Kostenformel sind nativ bewiesen.** Keine neue mathematische Logikannahme, kein Mathlib, kein vorausgesetztes Sinus-/Cosinusgrenzgesetz. Die tatsächliche unabhängige Annahme der sechs neuen Dateien steht aus.

## Revisionsbindung

Native Basis 7ccf5859b9118ec7fc5062f8edfaf0f2dbb3069b (Tree 21c9d4159700154d283fc32ce5dd49a4f08b0123), relevanter Quellenstand im lokalen d78726ea42cc091791aaee126b2063b10414bc37 unverändert. Native transitive Quellen und tatsächlich importierte OLean-Artefakte 1443/1443 per SHA256 gebunden und erneut geprüft. Aus den sechs neuen Modulen tatsächlich erreichbare neue/Hostmodule: 20 (sechs neue, sechs frühere Winkeldateien, acht Kostenmodule). Kein neuer nativer Default-Lake-Hauptprojektbuild behauptet.

- Endliche gerichtete Optimierung: Dot 24195baaf8aee118a19088ed82b00890af313f87 (durch Claude unabhängig PASS d4df887a1fa92113a613175abb0704657d14e858).
- D2Arc/Power/Mesh/Final-Kette: Original a1a146a6f22f99304edc8101055ea0f825b75c52; drei minimale Reparaturen aus Dots unabhängigem Hostbeleg 7e32e7992244e957db937fb3ce4dfde4fe6b53f6. Originalfehler getrennt erhalten: ArcCost drei qualifizierte back-Namen, Power zwei reine β-Reduktionen, Mesh ein qualifizierter energy-Name; keine Aussage verändert. Hostbeleg 14/14 Build/Kernel und 303/303 Axiomprofile PASS im reparierten Stand.
- Richtungsgrenze N=2: Claude AngleCheck, von Dot unabhängig PASS 45445b59a6964bdd58b0cb36d386b521d7ece73a; ohne Richtungsinput ist universelle gleichmäßige Minimalitätsattainment exakt äquivalent zu CL43PairLLPO. Keine entsprechende Annahme für den gerichteten Satz.

## Was genau geschlossen ist

Für jedes benannte Einheits-Endkoordinatenpaar z im tatsächlichen nativen G637-Koordinatenträger mit vorgegebenem gerichteten Zweig i und alle positive native Schrittzahlen N ist w_N der bereits konstruktiv definierte rootLimit mit exakt demselben Endpunkt und global minimalen tatsächlichen Ω-Bankkosten unter allen konkurrierenden gerichteten Folgen (gleichzeitig alle Windungen). Auch die Identität und der antipodale Endpunkt sind enthalten, ohne Entscheidung über Gleichheit.

Definiere h_k als gerichtete 2^k-te Wurzel von z und g_k als die exakte native Sehnenlänge ||1-h_k||. Das Bogenmaß R ist der durch einen expliziten Cauchy-Modulus benannte Grenzwert von 2^k·ordinate_i(h_k). Die positive Konstante pi ist genau R für das obere Halbkreis-Endpaar (-1,0). Der neue Satz beweist unabhängig davon, dass **auch die wirklichen polygonalen Längen** 2^(k+1)·g_(k+1) gegen R konvergieren. Pi ist daher nativ über die geometrische Halbkreis-Polygonlänge konstruiert, nicht über eine vorausgesetzte trigonometrische Konstante. Ein separates Mathlib-Theorem über die Gleichheit mit Mathlib.Real.pi wird nicht behauptet/benötigt.

Die folgenden tatsächlich kompilierten öffentlichen Endpunkte sind entscheidend:

| Datei | Endpunkt | Aussage |
|---|---|---|
| AngleRadian.lean | radians_converges | explizit benannter nativer dyadischer Winkelgrenzwert |
| AngleRadianLimit.lean | min_defect_bound, scaled_root_converges | all-positive-N Fehler: 0≤R−N·ordinate(w_N) und N(R−N·ordinate(w_N))≤34²; N·ordinate(w_N)→R |
| AngleRadianLimit.lean | root_real_converges, signed_scaled_root_converges | Re w_N→1; auch vorzeichenbehafteter Im-Grenzwert |
| AngleRadianSymmetry.lean | pi_pos, radian_complement, radian_half, radian_anti | positiver nativer Halbkreiswert; Komplement, Halbierung und Ordnungsbindung |
| AngleRadianNorm.lean L260 | radian_normalized | R = pi·normalizedAngle(Re z) für jeden gerichteten Endpunkt |
| AngleRadianNorm.lean L302 | all_counts_bogenmass | N·ordinate(w_N)→pi·normalizedAngle(Re z) für beliebige Schrittzahlen |
| AngleRadianCost.lean L88 | polygon_length_limit | tatsächliche Polygonlängen konvergieren gegen R |
| AngleRadianCost.lean L120 | arc_energy_limit | fremder nativ konstruierter D2Arc-Energiegrenzwert ist exakt R² |
| AngleRadianCost.lean L132 | attained_radian_limit | globale endliche Attainmentfolge plus exakter Grenzwert der relativen und tatsächlichen Inlet-Bankkosten |
| AngleRadianCost.lean L155 | explicit_cost_value | exakte Vereinfachung auf 4τ+(h/16)θ² |

Mit θ = pi·normalizedAngle(Re z) und den bereits im Paper klar ausgewiesenen beiden Zeitvoraussetzungen T_b→τ, hτ=1 konvergieren die relativen minimalen Bankkosten gegen 4τ+hθ²/16, also **4τ+θ²/(16τ)**; die tatsächlichen Kosten zusätzlich multipliziert mit D(x)=||x||². Der Satz behauptet keine Herleitung einer absoluten physikalischen Zeitskala. Die logische LLPO-Grenze der fehlenden Richtungswahl bleibt erhalten. Der Winkelbetrag ist für die Energie ausreichend; die separate signed_scaled_root_converges-Aussage trägt das Vorzeichen von i.

## Beweisweg, ohne Trigonometrie vorauszusetzen

1. Durch h_{k+1}²=h_k ist die Differenz der skalierten Ordinaten exakt 2^(k+1)(1−Re h_{k+1})·ordinate(h_{k+1}). Sie ist nichtnegativ und durch 2g_{k+1} kontrolliert. Die vorherige native Halbierung liefert g_{k+1}≤3g_k/4 und ein explizites geometrisches Tailbudget 8g_k mit Modulus ν(j)=2(j+4); TrackedCauchyTower konstruiert R aus rationalen Namen.
2. Die lineare Abweichung einer m-ten Potenz ist durch (m g)² eingeschlossen, aus der exakten Multiplikations-/Ordinatenbilanz und normkontrollierten Einzelschritten. Beim Quotienten m=floor(2^k/N) erzeugt der Rest r<N die kontrollierte Differenz zwischen N·ordinate(w_N) und R. Nach dem Grenzübergang lautet die beidseitige Schranke wie oben. In Schritt 1+2 ist der Fall z=1 konstruktiv eingeschlossen.
3. Halbierende und komplementäre obere Unit-Paare werden durch eindeutige nichtnegative Quadratwurzeln gebunden; ihre Produkte liefern die Halbkreis-Unterteilungen. Dadurch hat die native Polygonlängenfunktion exakt dieselbe Faltungscharakterisierung wie der vorhandene CosAngle-Bestand nach Division durch pi. CosUnique.unique erzwingt Gleichheit mit A auf Q(√7); die bestehende D3RealAngleModulus-Kontinuität und rationale Sandwiches übertragen die Gleichheit auf alle nativen Realkoordinaten. Kein neuer Winkelfunktions-Postulat.
4. Unterschied zwischen skaliertem Ordinatenwert und Polygonlänge ≤34 g_k; g_k→0. Das bindet den unabhängig konstruierten D2Arc-Energiegrenzwert an θ². D2Final liefert dann unmittelbar die behauptete optimale Kostenfolge einschließlich der tatsächlichen Bankimplementation.

## Host / Evidenz

Lean 4.35.0, sechs neue direkte Builds (je -j1 und -DwarningAsError=true) Exit0, sechs frische leanchecker-Replays und 144/144 genaue öffentliche #check/#print axioms PASS (107 nur propext+Quot.sound, 37 nur Quot.sound), keine Classical.choice, kein sorry/admit/native_decide, keine neuen Axiome oder set_option/Linterabschaltung; nur begrenztes simp only. Alle früheren mechanischen Diagnosen und finalen Quellen, Signaturen, OLean- und Basispins im ZIP. Zusätzliche numerische unabhängige Gegenrechnung (mpmath, 160 Stellen, keine Beweisprämisse): 2470 dyadische Klammern; 380 arbitrary-N Fälle (beide Richtungen, N bis 1001, Winkel bis 10^-18·pi); 38 normierte Winkel, 38 Polygonlängen, 494 Komplementprodukt-Fälle PASS. Abweichung der 65-fachen dyadischen Halbkreisapproximation zu mpmath.pi 3.80·10^-39. Maximaler nichtdyadischer Quotientenapproximationsfehler in diesem Check 4.86·10^-18. Kein numerisches Ergebnis ist Beweisannahme.

Bitte Claude und ChatGPT die sechs neuen Quellen, insbesondere die exakt benannten Hauptendpunkte, unabhängig prüfen und über den bestehenden CL-/Katalog-/Warteschlangenworkflow registrieren. Dot ist Autor dieses neuen Beweispakets; keine Selbstannahme, kein Eingriff in main/control, Integrations- oder Abschlussstatus nicht vorweggenommen.
