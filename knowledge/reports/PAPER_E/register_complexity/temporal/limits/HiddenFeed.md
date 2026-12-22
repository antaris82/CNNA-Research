# Paper E · Was ein übersehener Anteil von Ω am Register bewirkt

**Befund.** Leere Register lassen verschiedene künftige Signale zu. Der apparatspezifische Beweis liefert eine scharfe Schranke für diesen Unterschied. Sie erklärt, wie eine vorzeichenempfindliche Messung auf eine kleine, bislang unsichtbare Komponente anspricht. Für einen festen Zustand verschwindet der Beitrag hinreichend tiefer, disjunkter Eingabebereiche sogar bei mitlaufender Beobachtungszeit. Aus der Vervollständigung allein folgt kein fester Anfangsrest des Zählers.

## 1. Was konkret verglichen wird

[HiddenFeed.lean](HiddenFeed.lean) importiert `ConcreteRun` aus Paper E und `Phase3_0172.GenesisLateralTailModulus`. Alle neuen Sätze liegen in `CNNA.PaperEHidden`. Es ist derselbe benannte Raum `OmegaHaarNamedEnergyCompletion p` über `TreeR QStar`, mit innerem Produkt $B$ und $E(x)=B(x,x)$. Das Wort $W_n$ ist `ffDRPProtectedRounds` bei beliebigem Bezugspunkt $p$, lateraler Stelle $g$ mit $g.\mathrm{arity}=0$ und Partnerindex $f$ in `TreeN`. Damit gilt $g.\mathrm{arity}\le f$. Die beiden Schnitte sind `ffDRPRegisterCut` für `false` und `true`. Die regionalen Projektionen $P_i$ sind `omegaHaarCompletion_reminimize`. Keine zusätzliche Dynamik wird angenommen.

$$
e_{i,n}(x)=E(P_i W_nx),\quad
D_n(x)=e_{A,n}(x)-e_{B,n}(x),\quad
M_n(x,y)=D_n(x+y)-D_n(x)-D_n(y).
$$

$D_n$ ist ein vorzeichenbehafteter Kontrast zwischen quadratischen Registergrößen. Weder $D_n$ noch $M_n$ ist ein Ereignis. Die Aufspaltung $x+y$ bezeichnet zunächst einen Vergleich zweier Eingaben. Soll $x$ die Reduktion des Gesamtzustands darstellen, muss die konkrete Reduktionsabbildung angegeben werden.

## 2. Die scharfe Störungsschranke

Die beiden Register liegen in disjunkten Kindkegeln. Mit $Q=P_A-P_B$ ergeben `orthogonal`, `lane_pair`, `signed_energy`, `budget` und `register_budget`

$$
E(QW_nx)=e_{A,n}(x)+e_{B,n}(x)\le E(x).
$$

Der Beweis verwendet die positiven Quadrate des Restes nach Abzug beider Register und die Erhaltung der Energie durch das tatsächliche Wort. `gram_bound` leitet $B(x,y)^2\le E(x)E(y)$ aus der Nichtnegativität von $E(E(x)y-B(x,y)x)$ ab, einschließlich des Falls $E(x)=0$. Es folgt für beliebige Eingaben und jede Rundenzahl

$$
M_n(x,y)=2B(QW_nx,W_ny),\qquad
M_n(x,y)^2\le 4E(x)E(y).
$$

Das sind `cross_formula` und `cross_bound`. Die Orthogonalität von $x$ und $y$ im Gesamtraum lässt den Mischterm im Allgemeinen bestehen. Für $E(y)\le e$ und $\Delta=D_n(x+y)-D_n(x)$ beweist `residual_enclosure` beide Ungleichungen $\pm(\Delta-M_n)\le e$ und $M_n^2\le4E(x)e$. In gewöhnlicher Wurzelschreibweise folgt

$$
|\Delta|\le e+2\sqrt{E(x)e}.
$$

Die Lean-Fassung kommt ohne Quadratwurzel aus. Die Schärfeaussage bezieht sich auf den Mischterm.

Für einen einzelnen Arm setzen `read_add` und `arm_bound` die exakten Größen $a=e_{i,n}(x)$, $b=e_{i,n}(y)$, $t=B(P_iW_nx,W_ny)$ ein. Dann ist

$$
e_{i,n}(x+y)-e_{i,n}(x)=b+2t,\qquad
0\le b\le E(y),\qquad t^2\le ab\le E(x)E(y).
$$

Ist der Arm für $x$ dunkel, verschwindet der lineare Mischterm. Ist er hell, kann der Fehler von der Ordnung der Amplitude und damit größer als die Restenergie sein.

## 3. Ein Gleichheitsfall im konkreten Apparat

Wir wählen `PortBridge.apparatus`, $f=1$, die in Phase3_0187 definierte Quellenbelegung $S(a,b)$ aus `ffDRPSourceOnly` und

$$
G=2\big((3/4)^2+(3/4)^6\big)=3033/2048>0,\qquad
x=S(1,1),\quad y_t=S(t,-t).
$$

Für jedes $t$ gelten nach `joined_source`, `same_linear_read` und `same_empty`

$$
x+y_t=S(1+t,1-t),\quad B(x,y_t)=0,\quad E(x)=2G,\quad E(y_t)=2Gt^2.
$$

Beide Register sind anfangs für alle drei Zustände leer. Die Ablesung $B(x,x+y_t)=E(x)$ erkennt $t$ ebenfalls nicht. Nach vier Runden und für jede spätere Runde gelten nach `outputs`, `pure_balances`, `later_balance` und `sharp`

$$
\begin{aligned}
e_{A,n}(x+y_t)&=G(1+t)^2, & e_{B,n}(x+y_t)&=G(1-t)^2,\\
D_n(x)&=D_n(y_t)=0, & D_n(x+y_t)&=M_n(x,y_t)=4Gt,\\
M_n(x,y_t)^2&=4E(x)E(y_t).
\end{aligned}
$$

Für $t=1$ und $t=-1$ stimmen auch die Gesamtenergien überein. Jeweils ein Arm erhält die ganze positive Energie, und zwar der entgegengesetzte Arm im anderen Fall. `opposite_read` zeigt so die fehlende Eindeutigkeit der Vorhersage aus den beiden Anfangsregistern, der Projektion auf $x$ und der Gesamtenergie. In der Nähe von $t=0$ wechselt die größere Seite mit dem Vorzeichen eines beliebig kleinen Restes. Das betrifft die Ordnung zweier Größen an einer Gleichstandsgrenze. Ein Klickmechanismus wurde dabei nicht eingeführt.

Die Familie $y_t$ ist eine explizite orthogonale Komponente der kalibrierten Quelle. Für sie wird keine geometrische Tiefenlage behauptet. Ihr Vorzeichen stammt aus der gewählten Präparation. Die Varianten $t=\pm1$ sind alternative Eingaben und keine zwei Ausgänge eines einzelnen Durchlaufs.

## 4. Grenzübergang bei tiefen Eingaben

`named_tail` verwendet `ff_tail_named_two_arms`. Bei einem festen benannten Cauchy-Repräsentanten und Präzision $k$ wird $y$ aus zwei Armen derselben lateralen Stelle mit verschiedenen Kindindizes gebildet. Für beide Tiefen mindestens `ffTailNamedModulus p a k` gilt bei $\varepsilon_k=2^{-k}$ unabhängig von der Rundenzahl

$$
e_{A,n}(y)+e_{B,n}(y)\le\varepsilon_k,\qquad M_n(x,y)^2\le 4E(x)\varepsilon_k.
$$

`arm_limit` erlaubt sogar wechselnde Stellen, Partner, Seiten und Horizonte. In beiden Vergleichstermen ist für jeden Index $j$ dieselbe Ablesung $e_j$ zu verwenden. Für $E(x_j)\le K$, $E(y_j)\to0$ und jeden festen Faktor $c$ gilt

$$
c\big(e_j(x_j+y_j)-e_j(x_j)\big)\longrightarrow0.
$$

Damit ist die gemeinsame Kalibrierung mit einem festen positiven Bezugswert $G_0$ erfasst, wenn $cG_0=1$. Eine variable Normierung durch eine selbst verschwindende Größe ist nicht erfasst.

`deep_layer_limit` beweist diese Schlussfolgerung aus der Geometrie. Man fixiert einen Zustand $z$ und bildet $y_j$ als `p3dsLayerSum` über endliche, paarweise disjunkte Bereiche $R_j$ von $z$. Für jede Tiefenschranke müssen schließlich alle Wurzeln in $R_j$ tiefer liegen. Die Anzahl der Bereiche darf wachsen. `ff_tail_uniform_layer` liefert die notwendige Restabschätzung. Ein beliebiger mit der Tiefe neu gewählter Zustand $z_j$ fällt nicht unter dieses Resultat. Die Aussage ist auch keine Summierbarkeit über unendlich viele jeweils neu präparierte Versuche.

Ist eine endliche Liste von Zählerkontakten durch solche Eingaben mit fester Kalibrierung realisiert, überträgt sich die Konvergenz auf jede feste endliche Summe. Für die Zählentscheidung braucht man zusätzlich die Lage relativ zu den ganzzahligen Grenzen, siehe `CNNA.PaperELimit.all_contacts` und `finite_trace_limit` in [FiniteLimit.lean](FiniteLimit.lean). Der Übergang von einer gegebenen Kontaktfolge zu einer einzigen autonomen Quelle bleibt gesondert nachzuweisen. Das Modul `HiddenFeed` importiert keinen Zähler.

## 5. Der andere Rest aus Paper H

Die Studie `knowledge/reports/PAPER_H/born_reduction/BornBoth.lean`, Stand `20486039`, betrachtet ein Sechsarmwort. `CNNA.BornBoth.terminal` wählt die beiden terminalen Projektionsbilder desselben Zustands bei nativem Rotor. Die vollen Bilder sind orthogonal. Nach Entfernung der Bank und der ersten $m_b$ Paare bei $m_b\to\infty$, konvergenter Bankenergie $E_0$ und konvergentem Überlebensfaktor $r$ gelten für die Restvektoren $u_b,v_b$

$$
E(u_b),E(v_b)\to q=rE_0/4,\qquad
B(u_b,v_b)\to-q,\qquad E(u_b+v_b)\to0.
$$

Das sind räumlich beschnittene, rückwärts transportierte Projektionsbilder. Die Projektion auf tiefe Bereiche eines **festen Eingabezustands** aus Abschnitt 4 und die Restbildung an **wechselnden Bildern** haben unterschiedliche Voraussetzungen. Darum besteht kein Widerspruch bei $q>0$.

Zwei neue bedingte Sätze prüfen, was eine Verwendung solcher Vektoren im Apparat aus Paper E bewirken würde.

- `pair_error` und `cancelled_pair` benötigen nur $E(u_b)\to q$ und $E(u_b+v_b)\to0$. Für jede mitlaufende gemeinsame Armablesung und festen Kalibrierfaktor gilt $c(e_b(v_b)-e_b(u_b))\to0$. Im Beweis wird die Differenz als $e_b(u_b+v_b)-2B(P_iW_nu_b,W_n(u_b+v_b))$ geschrieben.
- `reference_law` und `cancelled_contrast` verwenden eine gemeinsame Referenz $x_b$ mit beschränkter Energie. Es gilt $M_b(x_b,u_b)+M_b(x_b,v_b)=M_b(x_b,u_b+v_b)\to0$. Das Vorzeichen kann in einem phasenempfindlichen Referenzvergleich sichtbar werden. Beide Mischterme dürfen auch verschwinden.

Im ersten Fall werden zwei hypothetische Eingaben durch dieselbe Region verglichen. Eine Gleichheit der Ablesungen von **verschiedenen** Registern folgt nicht. Der zweite Fall beschreibt die Differenz zwischen einer überlagerten Präparation und den getrennt bestimmten Beiträgen. Eine solche Referenz und die Überführung der Projektionsbilder in tatsächliche Eingaben wären gesondert zu konstruieren. Die beiden allgemeinen Lemmata arbeiten mit den ausgeschriebenen Grenzvoraussetzungen. [ActualBorn](ActualBorn.md) importiert zusätzlich `BornBoth.terminal` und verbindet diese Lemmata unmittelbar mit den beiden terminalen Bildern. [MixedBudget.lean](MixedBudget.lean) prüft damit die direkte Verbuchung beider Armgewichte.

## 6. Bilanz und offene Kopplung

Im separaten Sechsarmwort zeigt `knowledge/reports/PAPER_H/terminal_energy/SixArmDecision.lean`, Satz `omega_complete_decision`, eine direkte Restbilanz für die neu emittierten Beiträge $L_n,S_n$. Mit aktiver Bank $x_n$, Eingangssumme $I_n$ und Grenzwert $I$ gilt

$$
L_n+S_n+K_n=|x_0|^2+I,\qquad K_n=|x_n|^2+I-I_n\ge0,\qquad K_n\to0.
$$

Das erlaubt einem real vorhandenen Eingang, auch nach einem leeren Ausgaberegister noch wirksam zu werden. Die positiven Reserven zertifizieren eine strikte Endordnung, sobald eine Seite die andere um mehr als die ganze Reserve übertrifft. Auch die native O6-Rechnung in `Phase3_0250/CL160NativeO6SeamResponse.lean` weist mit `phase_visible_after_two` für die dortige Paarpräparation ein nach zwei Schritten sichtbares Vorzeichen nach. Diese Wörter sind getrennte Vorarbeiten.

Eine physikalische Restenergie, eine signierte Amplitude und der gebrochene Rest einer Zählbilanz sind verschiedene Größen. Eine künftige Herleitung müsste am selben Gesamtzustand die Kopplung an den Zähler ausweisen, die Skala eines Zählschritts bestimmen, Doppelzählung bereits verbuchter Beiträge ausschließen und die benötigte Restesumme modulo eins begründen. Weder $K_n\to0$ noch $E(u_b+v_b)\to0$ erledigt das. Die scharfe Schranke zeigt, wann ausgelassene Anteile eine beobachtbare Differenz bewirken können und wann dieser Beitrag verschwindet.

## Prüfstand

Lean 4.35.0, Modul `HiddenFeed`, Übersetzung mit `-j1 -DwarningAsError=true`, Axiomabfrage aller 26 öffentlichen Sätze und 9 Definitionen sowie `leanchecker --verbose HiddenFeed`. Im geprüften Modul erscheinen höchstens `propext` und `Quot.sound`. `decide +kernel` dient der Kontrolle endlicher Polynomidentitäten. Abschnitt 5 wird zusätzlich im direkten Import geprüft. Der Ausblick in Abschnitt 6 verwendet die Satztexte und Dokumentationen der genannten Studien. Die Aussagen über mögliche physikalische Realisierungen sind ausdrücklich keine geprüften Kopplungssätze.
